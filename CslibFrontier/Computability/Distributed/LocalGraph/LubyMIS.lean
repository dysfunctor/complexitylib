/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.LubyMIS
public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import CslibFrontier.Languages.Probabilistic.Rational
import CslibFrontier.Languages.Probabilistic.Expect
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.SampleEach
import CslibFrontier.Probability.IID.Distinct
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.SuppCases

/-!
# Luby's Randomized Maximal Independent Set Protocols in the `LOCAL` Model

Synchronous broadcast `LOCAL` realizations of Luby's maximal independent set (`MIS`) protocols on
finite simple graphs `G : SimpleGraph V` (steps towards `#7505` and `#3270`, after [Luby][Luby1986],
[Alon, Babai and Itai][AlonBabaiItai1986], and [Wattenhofer][Wattenhofer2016] Chapter 7).

Both protocols reuse `Cslib.Algorithms.Lean.LubyMIS.State`, `liveGraph`, `liveEdges`, `init`, and
`Invariant` directly instead of duplicating the MIS state representation, and draw all randomness
via independent per-vertex `LOCAL` coins (`ProbComp.sampleEach`) with zero global coordination:

1. **Variant A — Independent-coin two-round `LOCAL` random-priority Luby with UID tie-breaking
   (`uidPriorityProtocol`, `localPriorityRange`, `localUidPriorityPhase`, `localUidPriorityRun`,
   `localUidPriorityMIS`):** genuine independent-per-vertex `LOCAL` realization of two-round
   random-priority Luby. In each phase, every vertex independently draws a finite-domain uniform
   priority in `Fin (4 |V| ^ 2 + 1)` via `ProbComp.sampleEach`, given the graph size. Priorities
   fit in `O(log |V|)` bits. The model uses exact uniform draws and leaves their implementation
   with fair bits open. Each vertex then executes two broadcast rounds of
   `uidPriorityProtocol` comparing `(rank, uid)` lexicographically. We prove:
   * exact `2 * k`-round deterministic state simulation (`uidPriorityProtocol_state_two_mul`) and
     exact `PMF` phase iteration (`eval_localUidPriorityRun`, `eval_localUidPriorityMIS`);
   * unconditional `Invariant` preservation (`invariant_lexPriorityStep`) and independence on every
     support outcome (`isIndepSet_of_mem_support_localUidPriorityMIS`);
   * genuine deterministic `2 |V|`-round Las Vegas `MIS` termination for injective `uid` under
     independent finite-domain `LOCAL` coins (`maximal_of_mem_support_localUidPriorityMIS`);
   * single-phase expected edge contraction `≤ (3 / 4) |E(H)|`
     (`four_mul_expect_liveEdges_localUidPriorityPhase_le`, coupling injective priority draws via
     `Equiv.Perm` orbit averaging to `LubyMIS.two_mul_sum_liveEdges_step_le` and bounding collisions
     via `Cslib.Probability.PMF.expect_le_expect_embedding_add`), multi-phase contraction
     (`four_pow_mul_expect_liveEdges_localUidPriorityRun_le`), and
     `3 (c + 2) ⌈log₂ |V|⌉ + 1`-phase (`2 (3 (c + 2) ⌈log₂ |V|⌉ + 1)`-round) `1 - |V| ^ (-c)`
     high-probability `MIS` convergence on nonempty graphs
     (`toOuterMeasure_not_maximal_localUidPriorityMIS_le_inv_pow`).
2. **Variant B — Independent-coin degree-weighted Luby in `LOCAL` (`liveDegreeProtocol`,
   `coinResolveProtocol`, `localCoinPhase`, `localCoinRun`, `localCoinLubyMIS`):** following
   Algorithm 7.6 ("Fast MIS") of [Wattenhofer][Wattenhofer2016], §7.2, pp. 73–76 (presenting the
   Monte Carlo algorithm of [Luby][Luby1986], with the good-edge orientation argument also in
   [Alon, Babai and Itai][AlonBabaiItai1986], Lemma 4.4, p. 572), each live vertex `v` learns its
   live degree `d_H(v)` in `1` `LOCAL` round (`liveDegreeProtocol`), independently flips `true` with
   probability `1 / (2 d_H(v))` when `d_H(v) ≥ 1` and `1` when `d_H(v) = 0` via
   `ProbComp.sampleEach` (`localMarkProb`), and resolves conflicts and neighbor deletion in `2`
   `LOCAL` rounds (`coinResolveProtocol`), breaking degree ties by injective node identifiers `uid`.
   (By contrast, Procedure `IN(H)` of `[AlonBabaiItai1986]`, §3, p. 570, marks vertices with
   probability `1 / d_H(v)` and resolves marked edges via randomized `d_H(u) / (d_H(u) + d_H(v))`
   erasure.) We prove program equality for phases and runs (`localCoinPhase_eq_coinPhase`,
   `localCoinRun_eq_coinRun`) and equality of output laws (`eval_localCoinLubyMIS`). We also prove:
   * for injective `uid`, `Invariant` preservation (`invariant_coinStep`) and independence on every
     support trajectory (`isIndepSet_of_mem_support_localCoinLubyMIS`);
   * single-phase positive progress probability `≥ 1 / (2 |V|)` strictly shrinking `s.live` on any
     nonempty live set for arbitrary `uid` (`inv_two_mul_card_le_prob_live_lt`);
   * joining probability `≥ 1 / (4 d_H(v))` (after Lemma 7.7 of `[Wattenhofer2016]`), good-vertex
     removal probability `≥ 1 / 36` (after Lemma 7.8), good-edge density `≥ |E(H)| / 2` (after
     Lemmas 7.9–7.10 and `[AlonBabaiItai1986]` Lemma 4.4), single-phase expected edge contraction
     `≤ (71 / 72) |E(H)|` (after Theorem 7.11, `seventyTwo_mul_expect_liveEdges_coinPhase_le`), and
     `50 (c + 2) ⌈log₂ n⌉ + 1`-phase (`3 (50 (c + 2) ⌈log₂ n⌉ + 1)`-round) `1 - n ^ (-c)`
     high-probability `MIS` convergence on nonempty graphs with injective `uid`
     (`toOuterMeasure_not_maximal_localCoinLubyMIS_le_inv_pow`).

Pairwise-independent PRAM derandomization (`[Luby1986]`), Alon–Babai–Itai's `1 / d_H(v)` +
randomized edge-erasure variant (`[AlonBabaiItai1986]`), and expected stopping time (`O(log n)`
expected phases via stopping times) remain open under `#7505` and `#3270`.

## Main definitions

* `Cslib.Distributed.LocalGraph.uidPriorityProtocol`, `localPriorityRange`, `lexPriorityJoiners`,
  `lexPriorityStep`, `foldLexPriorityStep`, `localUidPriorityPhase`, `localUidPriorityRun`,
  `localUidPriorityMIS`: genuine independent-coin (`ProbComp.sampleEach` over
  `Fin (4 |V| ^ 2 + 1)`) two-round-per-phase synchronous `LOCAL` random-priority Luby protocol with
  lexicographic `(rank, uid)` tie-breaking.
* `Cslib.Distributed.LocalGraph.higherPriority`, `markProb`, `sampleMarks`, `coinJoiners`,
  `coinStep`, `coinPhase`, `coinRun`, `coinLubyMIS`: degree-weighted coin-flip Luby phase and
  multi-phase `ProbComp` specification.
* `Cslib.Distributed.LocalGraph.liveDegreeProtocol`, `coinResolveProtocol`, `localMarkProb`,
  `localCoinPhase`, `localCoinRun`, `localCoinLubyMIS`: `1 + 2 = 3`-round synchronous `LOCAL`
  broadcast protocols and multi-phase independent-coin (`ProbComp.sampleEach`) `LOCAL` `ProbComp`
  runners executing degree-weighted Luby with injective `uid` tie-breaking.

## Main results

* `Cslib.Distributed.LocalGraph.uidPriorityProtocol_state_two_mul`,
  `eval_localUidPriorityPhase`, `eval_localUidPriorityRun`, `eval_localUidPriorityMIS`,
  `invariant_lexPriorityStep`, `isIndepSet_of_mem_support_localUidPriorityMIS`,
  `maximal_of_mem_support_localUidPriorityMIS`,
  `four_mul_expect_liveEdges_localUidPriorityPhase_le`,
  `four_pow_mul_expect_liveEdges_localUidPriorityRun_le`,
  `four_pow_mul_toOuterMeasure_live_nonempty_localUidPriorityRun_le`,
  `toOuterMeasure_not_maximal_localUidPriorityMIS_le_inv_pow`: genuine independent-coin `LOCAL`
  two-round random-priority simulation, deterministic `2 |V|`-round Las Vegas termination (with
  injective `uid`), `(3 / 4) |E|` edge contraction, and `O(log n)`-round w.h.p. `MIS` convergence
  for Variant A.
* `Cslib.Distributed.LocalGraph.liveDegreeProtocol_run`, `coinResolveProtocol_run`,
  `localCoinPhase_eq_coinPhase`, `eval_localCoinRun`, `eval_localCoinLubyMIS`: end-to-end
  `3`-round-per-phase independent-coin `LOCAL` simulation of degree-weighted Luby.
* `Cslib.Distributed.LocalGraph.invariant_coinStep`, `isIndepSet_of_mem_support_coinLubyMIS`,
  `isIndepSet_of_mem_support_localCoinLubyMIS`: independence for injective `uid` in Variant B.
* `Cslib.Distributed.LocalGraph.inv_two_mul_card_le_prob_live_lt`: positive single-phase progress
  on a nonempty live set for arbitrary `uid`.
* `Cslib.Distributed.LocalGraph.one_div_four_deg_le_prob_coinJoiners`,
  `one_div_36_le_prob_removed_of_isGoodVertex`,
  `seventyTwo_mul_expect_liveEdges_coinPhase_le`,
  `toOuterMeasure_not_maximal_coinLubyMIS_le_inv_pow`,
  `toOuterMeasure_not_maximal_localCoinLubyMIS_le_inv_pow`: expected `(1 / 72) |E|` edge removal and
  `O(log n)`-round high-probability `MIS` convergence on nonempty graphs for independent-coin
  `LOCAL` Variant B with injective `uid`.

## References

* [M. Luby, *A simple parallel algorithm for the maximal independent set problem*][Luby1986]
* [N. Alon, L. Babai and A. Itai, *A fast and simple randomized parallel algorithm for the maximal
  independent set problem*][AlonBabaiItai1986], §§3–4, pp. 569–572
* [R. Wattenhofer, *Principles of Distributed Computing*][Wattenhofer2016], §7.2–7.3, pp. 73–79
-/

public section

namespace Cslib.Distributed.LocalGraph

open Cslib.Algorithms.Lean Cslib.Probability Finset
open scoped BigOperators ENNReal

/-- Convert pointwise `(chosen, live)` iff characterizations into `LubyMIS.State V` equality. -/
private theorem state_eq_of_iff {V : Type} [Fintype V] {chosen live : V → Bool}
    {s : LubyMIS.State V} (hc : ∀ u, chosen u = true ↔ u ∈ s.chosen)
    (hl : ∀ u, live u = true ↔ u ∈ s.live) :
    ({ chosen := univ.filter fun u => chosen u = true
       live := univ.filter fun u => live u = true } : LubyMIS.State V) = s := by
  cases s with
  | mk ch lv =>
    congr 1 <;> ext u <;> simp only [mem_filter, mem_univ, true_and]
    · exact hc u
    · exact hl u

/-- Sample `k` independent draws from `d : ProbComp α` and pack them into `ℕ → α` (defaulting to
`d₀` at indices `≥ k`). -/
private noncomputable def sampleSeq {α : Type} (d₀ : α) (d : ProbComp α) : ℕ → ProbComp (ℕ → α)
  | 0 => pure fun _ => d₀
  | k + 1 => do
    let xs ← sampleSeq d₀ d k
    let x ← d
    return Function.update xs k x

/-- Iterating a deterministic transition `step` along `sampleSeq d₀ d k` has the same `PMF` as any
program `run` iterating a randomized phase `phase` whose law is `(ProbComp.eval d).map (step s)`. -/
private theorem eval_map_fold_sampleSeq {α β : Type}
    (d₀ : α) (d : ProbComp α) (init : β) (step : β → α → β)
    (fold : (ℕ → α) → ℕ → β) (phase : β → ProbComp β) (run : ℕ → ProbComp β)
    (hfold_zero : ∀ xs, fold xs 0 = init)
    (hfold_succ : ∀ xs k, fold xs (k + 1) = step (fold xs k) (xs k))
    (hfold_congr : ∀ {xs₁ xs₂ : ℕ → α} {k : ℕ}, (∀ p < k, xs₁ p = xs₂ p) → fold xs₁ k = fold xs₂ k)
    (hphase : ∀ s, ProbComp.eval (phase s) = (ProbComp.eval d).map (step s))
    (hrun_zero : run 0 = pure init)
    (hrun_succ : ∀ k, run (k + 1) = run k >>= phase)
    (k : ℕ) :
    ProbComp.eval ((fun xs => fold xs k) <$> sampleSeq d₀ d k) = ProbComp.eval (run k) := by
  induction k with
  | zero =>
    rw [sampleSeq, hrun_zero, map_pure, hfold_zero]
  | succ k ih =>
    rw [hrun_succ, ProbComp.eval_bind, ← ih]
    simp only [sampleSeq, hphase, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
      pmf_norm]
    congr 1 with xs : 1
    congr 1 with x : 1
    congr 1
    rw [hfold_succ, hfold_congr fun p hp => Function.update_of_ne (Nat.ne_of_lt hp) _ _,
      Function.update_self]

/-- Shared Markov + geometric-contraction tail bound: if `run` maintains `LubyMIS.Invariant G` and
`q ^ k · Pr[live.Nonempty after k + 1] ≤ p ^ k · |E|` with `0 < p` and `2 · p ^ stride ≤
q ^ stride`, then after `stride * (c + 2) * ⌈log₂ |V|⌉ + 1` phases the chosen set fails to be a
maximal independent set with probability at most `|V| ^ (-c)`. -/
private theorem toOuterMeasure_not_maximal_le_inv_pow_of_geometric {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q stride : ℕ} (hp : 0 < p) (hhalve : 2 * p ^ stride ≤ q ^ stride)
    {run : ℕ → ProbComp (LubyMIS.State V)}
    (hinv : ∀ {k s}, s ∈ (ProbComp.eval (run k)).support → LubyMIS.Invariant G s)
    (hgeo : ∀ k, (q : ℝ≥0∞) ^ k *
        (ProbComp.eval (run (k + 1))).toOuterMeasure {s | s.live.Nonempty} ≤
      (p : ℝ≥0∞) ^ k * G.edgeFinset.card)
    (c : ℕ) :
    (ProbComp.eval
        (LubyMIS.State.chosen <$>
          run (stride * (c + 2) * Nat.clog 2 (Fintype.card V) + 1))).toOuterMeasure
        {S | ¬ Maximal G.IsIndepSet (S : Set V)} ≤ ((Fintype.card V : ℝ≥0∞) ^ c)⁻¹ := by
  classical
  set M := (c + 2) * Nat.clog 2 (Fintype.card V)
  have hk_eq : stride * (c + 2) * Nat.clog 2 (Fintype.card V) = stride * M := by ring
  rw [hk_eq, ProbComp.eval_map, _root_.PMF.toOuterMeasure_map_apply]
  have hsub :
      (LubyMIS.State.chosen ⁻¹' {S : Finset V | ¬ Maximal G.IsIndepSet (S : Set V)}) ∩
        (ProbComp.eval (run (stride * M + 1))).support ⊆ {s | s.live.Nonempty} := by
    rintro s ⟨hs, hsupp⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, (hinv hsupp).maximal_iff] at hs ⊢
    exact ne_empty_iff_nonempty.1 hs
  refine (_root_.PMF.toOuterMeasure_mono _ hsub).trans ?_
  have hP_le_2 :
      (ProbComp.eval (run (stride * M + 1))).toOuterMeasure {s | s.live.Nonempty} ≤
        ((2 : ℝ≥0∞) ^ (c * Nat.clog 2 (Fintype.card V)))⁻¹ := by
    have hmarkov := hgeo (stride * M)
    ennreal_to_real at hmarkov ⊢
    have hpow : (2 : ℝ) ^ M * (p : ℝ) ^ (stride * M) ≤ (q : ℝ) ^ (stride * M) := by
      have hnat : 2 ^ M * p ^ (stride * M) ≤ q ^ (stride * M) := by
        calc 2 ^ M * p ^ (stride * M)
            = (2 * p ^ stride) ^ M := by rw [mul_pow, ← pow_mul]
          _ ≤ (q ^ stride) ^ M := Nat.pow_le_pow_left hhalve M
          _ = q ^ (stride * M) := (pow_mul q stride M).symm
      exact_mod_cast hnat
    have hedges : (G.edgeFinset.card : ℝ) ≤ 2 ^ (2 * Nat.clog 2 (Fintype.card V)) := by
      exact_mod_cast LubyMIS.card_edgeFinset_le_two_pow_two_mul_clog G
    have hM : (2 : ℝ) ^ M =
        2 ^ (2 * Nat.clog 2 (Fintype.card V)) * 2 ^ (c * Nat.clog 2 (Fintype.card V)) := by
      rw [← pow_add, show 2 * Nat.clog 2 (Fintype.card V) + c * Nat.clog 2 (Fintype.card V) = M
        by dsimp only [M]; ring]
    rw [hM] at hpow
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    set K : ℝ := (p : ℝ) ^ (stride * M) * 2 ^ (2 * Nat.clog 2 (Fintype.card V))
    set P : ℝ := ((ProbComp.eval (run (stride * M + 1))).toOuterMeasure
      {s | s.live.Nonempty}).toReal
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have hBK : 2 ^ (c * Nat.clog 2 (Fintype.card V)) * K ≤ (q : ℝ) ^ (stride * M) :=
      le_of_eq_of_le (by dsimp only [K]; ring) hpow
    refine le_of_mul_le_mul_left ?_ hK_pos
    calc K * (P * 2 ^ (c * Nat.clog 2 (Fintype.card V)))
        = (2 ^ (c * Nat.clog 2 (Fintype.card V)) * K) * P := by ring
      _ ≤ (q : ℝ) ^ (stride * M) * P := mul_le_mul_of_nonneg_right hBK ENNReal.toReal_nonneg
      _ ≤ K * 1 := by
          rw [mul_one]
          exact hmarkov.trans (mul_le_mul_of_nonneg_left hedges (by positivity))
  refine hP_le_2.trans (ENNReal.inv_le_inv.2 ?_)
  rw [mul_comm, pow_mul]
  gcongr
  exact_mod_cast Nat.le_pow_clog one_lt_two _

/-- The second-round `live` update of our `LOCAL` realizations: no neighbour of `u` joined. -/
private theorem forall_adj_notMem_iff {V : Type} {G : SimpleGraph V} {J : Finset V} {u : V} :
    (∀ z, G.Adj u z → z ∉ J) ↔ ∀ z ∈ J, ¬ G.Adj z u :=
  ⟨fun h z hz hadj => h z hadj.symm hz, fun h z hadj hz => h z hz hadj.symm⟩

/-! ### Variant A: Independent-coin two-round `LOCAL` random-priority Luby with UID tie-breaking -/

/-- Per-node input to `uidPriorityProtocol`: a node identifier `uid` for tie-breaking and a locally
sampled sequence of per-phase priorities `ranks : ℕ → ℕ`. -/
structure UidPriorityInput where
  /-- Node identifier used to break priority ties. -/
  uid : ℕ
  /-- Per-phase priority values sampled independently at this node. -/
  ranks : ℕ → ℕ

/-- Per-node state for `uidPriorityProtocol`. -/
structure UidPriorityNodeState where
  /-- Node identifier used to break priority ties. -/
  uid : ℕ
  /-- Per-phase priority values held locally by this node. -/
  ranks : ℕ → ℕ
  /-- Whether this node has joined the independent set. -/
  chosen : Bool
  /-- Whether this node remains live (neither chosen nor adjacent to a chosen node). -/
  live : Bool
  /-- Whether this node won the `(rank, uid)` comparison in the even round of the current phase. -/
  joining : Bool

/-- One-hop broadcast message for `uidPriorityProtocol`. -/
structure UidPriorityMsg where
  /-- Sender's `live` flag at the start of the round. -/
  live : Bool
  /-- Sender's priority for the current phase (`r / 2`). -/
  rank : ℕ
  /-- Sender's node identifier for tie-breaking. -/
  uid : ℕ
  /-- Sender's `joining` flag computed in the even round of the current phase. -/
  joining : Bool
  deriving @[expose] DecidableEq

/-- Deterministic two-round-per-phase `BroadcastProtocol` executing random-priority Luby with
lexicographic `(rank, uid)` tie-breaking from locally supplied `(uid, ranks)`:

* In round `2 p`, every node broadcasts `(live, ranks p, uid, false)` and sets `joining = true` iff
  it is live and precedes every live neighbor in lexicographic `(rank, uid)` order.
* In round `2 p + 1`, every node broadcasts `joining`, adds itself to `chosen` if `joining = true`,
  and deactivates itself (`live := false`) if it or any neighbor joined. -/
@[expose] def uidPriorityProtocol :
    BroadcastProtocol UidPriorityInput UidPriorityNodeState UidPriorityMsg Bool where
  init inp :=
    { uid := inp.uid, ranks := inp.ranks, chosen := false, live := true, joining := false }
  send r s := { live := s.live, rank := s.ranks (r / 2), uid := s.uid, joining := s.joining }
  recv r s msgs :=
    if r % 2 = 0 then
      let won := s.live && decide (∀ m ∈ msgs, m.live = true →
        s.ranks (r / 2) < m.rank ∨ (s.ranks (r / 2) = m.rank ∧ s.uid < m.uid))
      { s with joining := won }
    else
      let noNbrJoined := decide (∀ m ∈ msgs, m.joining = false)
      { s with
        chosen := s.chosen || s.joining
        live := s.live && !s.joining && noNbrJoined
        joining := false }
  output s := s.chosen

section LocalUidPriority

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Finite priority domain size `4 * |V| ^ 2 + 1` (`O(log |V|)` bits to store each rank),
chosen so independent per-vertex uniform draws are collision-free with probability at least `3 / 4`.
-/
@[expose] def localPriorityRange (V : Type) [Fintype V] : ℕ :=
  4 * (Fintype.card V) ^ 2 + 1

instance (V : Type) [Fintype V] : NeZero (localPriorityRange V) :=
  ⟨Nat.succ_ne_zero _⟩

/-- Live vertices whose `(r v, uid v)` priority strictly precedes every live neighbor's
`(r w, uid w)` priority. -/
@[expose] def lexPriorityJoiners (s : LubyMIS.State V) (uid r : V → ℕ) : Finset V :=
  {v ∈ s.live | ∀ w ∈ s.live, G.Adj v w → r v < r w ∨ (r v = r w ∧ uid v < uid w)}

/-- Deterministic state update of one `(rank, uid)`-priority Luby phase. -/
@[expose] def lexPriorityStep (s : LubyMIS.State V) (uid r : V → ℕ) : LubyMIS.State V where
  chosen := s.chosen ∪ lexPriorityJoiners G s uid r
  live := {v ∈ s.live |
    v ∉ lexPriorityJoiners G s uid r ∧ ∀ u ∈ lexPriorityJoiners G s uid r, ¬ G.Adj u v}

/-- Iterated `lexPriorityStep` along a sequence of per-phase priority vectors `rs`. -/
@[expose] def foldLexPriorityStep (uid : V → ℕ) (rs : ℕ → V → ℕ) : ℕ → LubyMIS.State V
  | 0 => LubyMIS.init
  | p + 1 => lexPriorityStep G (foldLexPriorityStep uid rs p) uid (rs p)

private theorem mem_lexPriorityJoiners {s : LubyMIS.State V} {uid r : V → ℕ} {v : V} :
    v ∈ lexPriorityJoiners G s uid r ↔
      v ∈ s.live ∧ ∀ w ∈ s.live, G.Adj v w → r v < r w ∨ (r v = r w ∧ uid v < uid w) := by
  simp only [lexPriorityJoiners, mem_filter]

private theorem mem_lexPriorityStep_live {s : LubyMIS.State V} {uid r : V → ℕ} {v : V} :
    v ∈ (lexPriorityStep G s uid r).live ↔
      v ∈ s.live ∧ v ∉ lexPriorityJoiners G s uid r ∧
        ∀ u ∈ lexPriorityJoiners G s uid r, ¬ G.Adj u v := by
  simp only [lexPriorityStep, mem_filter]

private theorem lexPriorityStep_live_subset (s : LubyMIS.State V) (uid r : V → ℕ) :
    (lexPriorityStep G s uid r).live ⊆ s.live :=
  fun _ hv => ((mem_lexPriorityStep_live G).1 hv).1

private theorem liveEdges_lexPriorityStep_le (s : LubyMIS.State V) (uid r : V → ℕ) :
    LubyMIS.liveEdges G (lexPriorityStep G s uid r) ≤ LubyMIS.liveEdges G s :=
  Finset.card_le_card fun e he => by
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, LubyMIS.liveGraph_adj] at he ⊢
      exact ⟨he.1, lexPriorityStep_live_subset G s uid r he.2.1,
        lexPriorityStep_live_subset G s uid r he.2.2⟩

private theorem foldLexPriorityStep_congr (uid : V → ℕ) {rs₁ rs₂ : ℕ → V → ℕ} :
    ∀ {k : ℕ}, (∀ p < k, rs₁ p = rs₂ p) →
      foldLexPriorityStep G uid rs₁ k = foldLexPriorityStep G uid rs₂ k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [foldLexPriorityStep]
    rw [foldLexPriorityStep_congr uid fun p hp => h p (Nat.lt_succ_of_lt hp),
      h k (Nat.lt_succ_self k)]

omit [DecidableEq V] in
private theorem uidPriorityProtocol_state_succ (inp : V → UidPriorityInput) (r : ℕ) (u : V) :
    uidPriorityProtocol.state G inp (r + 1) u =
      let s := uidPriorityProtocol.state G inp r u
      let msgs := (G.neighborFinset u).val.map fun w =>
        let sw := uidPriorityProtocol.state G inp r w
        ({ live := sw.live, rank := sw.ranks (r / 2), uid := sw.uid,
           joining := sw.joining } : UidPriorityMsg)
      if r % 2 = 0 then
        let won := s.live && decide (∀ m ∈ msgs, m.live = true →
          s.ranks (r / 2) < m.rank ∨ (s.ranks (r / 2) = m.rank ∧ s.uid < m.uid))
        { s with joining := won }
      else
        { s with
          chosen := s.chosen || s.joining
          live := s.live && !s.joining && decide (∀ m ∈ msgs, m.joining = false)
          joining := false } := rfl

omit [DecidableEq V] in
private theorem uidPriorityProtocol_static (inp : V → UidPriorityInput) (r : ℕ) (u : V) :
    (uidPriorityProtocol.state G inp r u).ranks = (inp u).ranks ∧
    (uidPriorityProtocol.state G inp r u).uid = (inp u).uid := by
  induction r generalizing u with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [uidPriorityProtocol_state_succ]
    dsimp only
    split_ifs <;> exact ih u

/-- After `2 * p` synchronous `LOCAL` rounds of `uidPriorityProtocol` on per-node inputs
`(uid v, fun q => rs q v)`, the distributed `(chosen, live)` flags match
`foldLexPriorityStep G uid rs p` at every vertex. -/
theorem uidPriorityProtocol_state_two_mul (uid : V → ℕ) (rs : ℕ → V → ℕ) (p : ℕ) (u : V) :
    let inp : V → UidPriorityInput := fun v => { uid := uid v, ranks := fun q => rs q v }
    ((uidPriorityProtocol.state G inp (2 * p) u).chosen = true ↔
      u ∈ (foldLexPriorityStep G uid rs p).chosen) ∧
    ((uidPriorityProtocol.state G inp (2 * p) u).live = true ↔
      u ∈ (foldLexPriorityStep G uid rs p).live) := by
  intro inp
  induction p generalizing u with
  | zero =>
    simp [foldLexPriorityStep, LubyMIS.init, uidPriorityProtocol]
  | succ p ih =>
    have heven_mod : (2 * p) % 2 = 0 := Nat.mul_mod_right 2 p
    have heven_div : (2 * p) / 2 = p := Nat.mul_div_right p two_pos
    have hodd_mod : (2 * p + 1) % 2 ≠ 0 := by omega
    have hjoin : ∀ w,
        (uidPriorityProtocol.state G inp (2 * p + 1) w).joining = true ↔
          w ∈ lexPriorityJoiners G (foldLexPriorityStep G uid rs p) uid (rs p) := fun w => by
      rw [uidPriorityProtocol_state_succ]
      simp only [heven_mod, ↓reduceIte, heven_div, Bool.and_eq_true, decide_eq_true_eq,
        Multiset.mem_map, Finset.mem_val, SimpleGraph.mem_neighborFinset, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, (uidPriorityProtocol_static G inp _ _).1,
        (uidPriorityProtocol_static G inp _ _).2, fun z => (ih z).2, mem_lexPriorityJoiners, inp]
      exact and_congr_right fun _ =>
        ⟨fun h z hz hadj => h z hadj hz, fun h z hadj hz => h z hz hadj⟩
    have hmid : ∀ w,
        (uidPriorityProtocol.state G inp (2 * p + 1) w).chosen =
          (uidPriorityProtocol.state G inp (2 * p) w).chosen ∧
        (uidPriorityProtocol.state G inp (2 * p + 1) w).live =
          (uidPriorityProtocol.state G inp (2 * p) w).live := fun w => by
      rw [uidPriorityProtocol_state_succ]
      simp only [heven_mod, ↓reduceIte, and_self]
    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, uidPriorityProtocol_state_succ,
      foldLexPriorityStep]
    simp only [hodd_mod, ↓reduceIte, (hmid u).1, (hmid u).2, Bool.or_eq_true, (ih u).1, hjoin,
      lexPriorityStep, mem_union, Bool.and_eq_true, decide_eq_true_eq, Multiset.mem_map,
      Finset.mem_val, SimpleGraph.mem_neighborFinset, (ih u).2, mem_filter, Bool.not_eq_true',
      ← Bool.not_eq_true, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      forall_adj_notMem_iff, and_assoc, iff_self, true_and]

/-- `lexPriorityStep` preserves `LubyMIS.Invariant G` for every priority vector `r` and every
identifier map `uid`. -/
theorem invariant_lexPriorityStep {s : LubyMIS.State V} (hs : LubyMIS.Invariant G s)
    (uid r : V → ℕ) : LubyMIS.Invariant G (lexPriorityStep G s uid r) :=
  hs.of_joiners G (fun _ hv => ((mem_lexPriorityJoiners G).1 hv).1) fun u hu v hv _ hadj => by
    have h1 := ((mem_lexPriorityJoiners G).1 hu).2 v ((mem_lexPriorityJoiners G).1 hv).1 hadj
    have h2 := ((mem_lexPriorityJoiners G).1 hv).2 u ((mem_lexPriorityJoiners G).1 hu).1 hadj.symm
    omega

/-- With injective `uid`, every phase of `lexPriorityStep` on a nonempty live set strictly shrinks
`s.live.card` (the live vertex minimizing `(r v, uid v)` always joins, even when `r` collides). -/
private theorem card_live_lexPriorityStep_lt {s : LubyMIS.State V} (hs : s.live.Nonempty)
    {uid : V → ℕ} (huid : Function.Injective uid) (r : V → ℕ) :
    (lexPriorityStep G s uid r).live.card < s.live.card := by
  let B := s.live.sup uid + 1
  obtain ⟨v, hv_live, hv_min⟩ := s.live.exists_min_image (fun w => r w * B + uid w) hs
  have hvJ : v ∈ lexPriorityJoiners G s uid r := by
    refine (mem_lexPriorityJoiners G).2 ⟨hv_live, fun w hw hadj => ?_⟩
    have hle : r v * B + uid v ≤ r w * B + uid w := hv_min w hw
    have hne : uid v ≠ uid w := fun h => G.ne_of_adj hadj (huid h)
    have huv_lt : uid v < B := Nat.lt_succ_of_le (Finset.le_sup hv_live)
    have huw_lt : uid w < B := Nat.lt_succ_of_le (Finset.le_sup hw)
    by_cases hlt : r v < r w
    · exact Or.inl hlt
    · by_cases heq : r v = r w
      · exact Or.inr ⟨heq, by rw [heq] at hle; omega⟩
      · have hmul : (r w + 1) * B ≤ r v * B := Nat.mul_le_mul_right B (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
  refine Finset.card_lt_card ⟨lexPriorityStep_live_subset G s uid r, fun hsub => ?_⟩
  exact ((mem_lexPriorityStep_live G).1 (hsub hv_live)).2.1 hvJ

private theorem eval_sampleLocalPriority_eq_uniform {M : ℕ} [NeZero M] :
    ProbComp.eval (ProbComp.sampleEach fun _ : V => ProbComp.uniform (Fin M)) =
      PMF.uniformOfFintype (V → Fin M) := by
  rw [ProbComp.eval_sampleEach]
  simp only [ProbComp.eval_uniform]
  exact PMF.pi_uniformOfFintype

/-- One genuine independent-coin `LOCAL` random-priority phase over `Fin (localPriorityRange V)`
with lexicographic `(rank, uid)` tie-breaking: every vertex independently samples a uniform
priority in `Fin (4 |V| ^ 2 + 1)` via `ProbComp.sampleEach`. -/
noncomputable def localUidPriorityPhase (uid : V → ℕ) (s : LubyMIS.State V) :
    ProbComp (LubyMIS.State V) := do
  let r ← ProbComp.sampleEach fun _ : V => ProbComp.uniform (Fin (localPriorityRange V))
  return lexPriorityStep G s uid fun v => (r v).val

/-- Exact `PMF` law of one independent-coin random-priority phase. -/
theorem eval_localUidPriorityPhase (uid : V → ℕ) (s : LubyMIS.State V) :
    ProbComp.eval (localUidPriorityPhase G uid s) =
      (PMF.uniformOfFintype (V → Fin (localPriorityRange V))).map
        fun r => lexPriorityStep G s uid fun v => (r v).val := by
  rw [localUidPriorityPhase, ProbComp.eval_bind, eval_sampleLocalPriority_eq_uniform]
  rfl

/-- Genuine `2 * k`-round independent-coin synchronous `LOCAL` execution of random-priority Luby
with lexicographic `(rank, uid)` tie-breaking: in each of `k` phases, every vertex independently
draws a uniform priority in `Fin (4 |V| ^ 2 + 1)` via `ProbComp.sampleEach`. The protocol uses
two synchronous broadcast rounds per phase, for a total of `2 * k` rounds.
-/
noncomputable def localUidPriorityRun (uid : V → ℕ) (k : ℕ) : ProbComp (LubyMIS.State V) := do
  let rs ← sampleSeq (fun _ : V => (0 : Fin (localPriorityRange V)))
    (ProbComp.sampleEach fun _ : V => ProbComp.uniform (Fin (localPriorityRange V))) k
  let st := uidPriorityProtocol.state G
    (fun v => { uid := uid v, ranks := fun q => (rs q v).val }) (2 * k)
  return { chosen := univ.filter fun u => (st u).chosen = true
           live := univ.filter fun u => (st u).live = true }

/-- Genuine `2 * k`-round independent-coin synchronous `LOCAL` random-priority Luby `MIS` output
with lexicographic `(rank, uid)` tie-breaking. -/
noncomputable def localUidPriorityMIS (uid : V → ℕ) (k : ℕ) : ProbComp (Finset V) :=
  LubyMIS.State.chosen <$> localUidPriorityRun G uid k

/-- Running `uidPriorityProtocol` for `2 * k` synchronous `LOCAL` rounds under independent
per-vertex priorities (`ProbComp.sampleEach`) has the exact same state `PMF` as iterating
`localUidPriorityPhase` `k` times from `LubyMIS.init`. -/
theorem eval_localUidPriorityRun (uid : V → ℕ) (k : ℕ) :
    ProbComp.eval (localUidPriorityRun G uid k) =
      ProbComp.eval (OracleComp.iterate k (localUidPriorityPhase G uid) LubyMIS.init) := by
  have hdef : localUidPriorityRun G uid k =
      (fun rs => foldLexPriorityStep G uid (fun q v => (rs q v).val) k) <$>
        sampleSeq (fun _ : V => (0 : Fin (localPriorityRange V)))
          (ProbComp.sampleEach fun _ : V => ProbComp.uniform (Fin (localPriorityRange V))) k := by
    simp only [localUidPriorityRun, bind_pure_comp]
    congr 1 with rs : 1
    exact state_eq_of_iff
      (fun u => (uidPriorityProtocol_state_two_mul G uid (fun q v => (rs q v).val) k u).1)
      (fun u => (uidPriorityProtocol_state_two_mul G uid (fun q v => (rs q v).val) k u).2)
  rw [hdef]
  exact eval_map_fold_sampleSeq (fun _ : V => (0 : Fin (localPriorityRange V)))
    (ProbComp.sampleEach fun _ : V => ProbComp.uniform (Fin (localPriorityRange V)))
    LubyMIS.init (fun s r => lexPriorityStep G s uid fun v => (r v).val)
    (fun rs p => foldLexPriorityStep G uid (fun q v => (rs q v).val) p)
    (localUidPriorityPhase G uid)
    (fun m => OracleComp.iterate m (localUidPriorityPhase G uid) LubyMIS.init)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun h => foldLexPriorityStep_congr G uid fun p hp => by rw [h p hp])
    (fun s => by rw [eval_localUidPriorityPhase, eval_sampleLocalPriority_eq_uniform])
    (OracleComp.iterate_zero _ _) (fun m => OracleComp.iterate_succ m _ _) k

omit [DecidableEq V] in
/-- Exact `PMF` law of `localUidPriorityMIS` as the `chosen` projection of `localUidPriorityRun`. -/
theorem eval_localUidPriorityMIS (uid : V → ℕ) (k : ℕ) :
    ProbComp.eval (localUidPriorityMIS G uid k) =
      (ProbComp.eval (localUidPriorityRun G uid k)).map LubyMIS.State.chosen := by
  rw [localUidPriorityMIS, ProbComp.eval_map]

omit [DecidableEq V] in
private theorem invariant_of_mem_support_localUidPriorityRun {uid : V → ℕ} {k : ℕ}
    {s : LubyMIS.State V} (hs : s ∈ (ProbComp.eval (localUidPriorityRun G uid k)).support) :
    LubyMIS.Invariant G s := by
  classical
  rw [eval_localUidPriorityRun] at hs
  exact ProbComp.iterate_invariant k (localUidPriorityPhase G uid) LubyMIS.init
    (fun _ s => LubyMIS.Invariant G s) (LubyMIS.invariant_init G)
    (fun _ _ s hinv next hnext => by
      supp_cases hnext [eval_localUidPriorityPhase] with ⟨r, rfl⟩
      exact invariant_lexPriorityStep G hinv uid _) s hs

omit [DecidableEq V] in
/-- Step towards `#7505` and `#3270` (independent-coin `LOCAL` random-priority Luby, after
[Luby][Luby1986] and [Wattenhofer][Wattenhofer2016], §7.3): after `2 * k` synchronous `LOCAL`
rounds of `localUidPriorityMIS`, every support outcome is an independent set of `G`. -/
theorem isIndepSet_of_mem_support_localUidPriorityMIS {uid : V → ℕ} {k : ℕ} {S : Finset V}
    (hS : S ∈ (ProbComp.eval (localUidPriorityMIS G uid k)).support) :
    G.IsIndepSet (S : Set V) := by
  supp_cases hS [localUidPriorityMIS] with ⟨s, hs, rfl⟩
  exact (invariant_of_mem_support_localUidPriorityRun G hs).isIndepSet

omit [DecidableEq V] in
/-- Step towards `#7505` and `#3270` (independent-coin `LOCAL` random-priority Luby with injective
UID tie-breaking, after [Luby][Luby1986] and [Wattenhofer][Wattenhofer2016], §7.3): with injective
`uid`, after `2 * k` synchronous `LOCAL` rounds with `Fintype.card V ≤ k`, every support outcome of
`localUidPriorityMIS G uid k` is a maximal independent set of `G`.

Without injective `uid`, equal priorities on adjacent live vertices prevent either vertex from
joining (for instance on `K₂` with constant `uid = 0` and tied priorities `0`, both vertices remain
live indefinitely); lexicographic `(rank, uid)` tie-breaking guarantees genuine `2 |V|`-round Las
Vegas termination under independent finite-domain per-vertex `LOCAL` coins (`ProbComp.sampleEach`).
-/
theorem maximal_of_mem_support_localUidPriorityMIS {uid : V → ℕ} (huid : Function.Injective uid)
    {k : ℕ} (hk : Fintype.card V ≤ k) {S : Finset V}
    (hS : S ∈ (ProbComp.eval (localUidPriorityMIS G uid k)).support) :
    Maximal G.IsIndepSet (S : Set V) := by
  classical
  supp_cases hS [localUidPriorityMIS] with ⟨s, hs, rfl⟩
  refine (invariant_of_mem_support_localUidPriorityRun G hs).maximal_iff.2 ?_
  rw [eval_localUidPriorityRun] at hs
  have hcard := ProbComp.iterate_invariant k (localUidPriorityPhase G uid) LubyMIS.init
    (fun i t => t.live = ∅ ∨ t.live.card + i ≤ Fintype.card V) (Or.inr (by simp [LubyMIS.init]))
    (fun _ _ t ht next hnext => by
      supp_cases hnext [eval_localUidPriorityPhase] with ⟨r, rfl⟩
      rcases t.live.eq_empty_or_nonempty with he | hne
      · exact Or.inl (Finset.subset_empty.1 (he ▸ lexPriorityStep_live_subset G t uid _))
      · rcases ht with he | ht
        · exact absurd he hne.ne_empty
        · have := card_live_lexPriorityStep_lt G hne huid fun v => (r v).val
          exact Or.inr (by omega)) s hs
  exact hcard.elim id fun h => Finset.card_eq_zero.1 (by omega)

/-- Orbit-averaging over `Equiv.Perm V` couples uniform injective draws `x : V ↪ Fin M` directly to
`LubyMIS.two_mul_sum_liveEdges_step_le`. -/
private theorem two_mul_sum_embedding_liveEdges_le {M : ℕ} (s : LubyMIS.State V) (uid : V → ℕ) :
    letI : Fintype (V ↪ Fin M) := Fintype.ofFinite _
    2 * ∑ x : V ↪ Fin M, LubyMIS.liveEdges G (lexPriorityStep G s uid fun v => (x v).val) ≤
      Fintype.card (V ↪ Fin M) * LubyMIS.liveEdges G s := by
  let _ : Fintype (V ↪ Fin M) := Fintype.ofFinite _
  let g (x : V ↪ Fin M) := LubyMIS.liveEdges G (lexPriorityStep G s uid fun v => (x v).val)
  have horbit (x : V ↪ Fin M) :
      2 * ∑ π : Equiv.Perm V, g (π.toEmbedding.trans x) ≤
        Fintype.card (Equiv.Perm V) * LubyMIS.liveEdges G s := by
    let iso := (univ.image x).orderIsoOfFin
      (by rw [card_image_of_injective _ x.injective, card_univ])
    let σ₀ : LubyMIS.Ranking V := Equiv.ofBijective
      (fun v => iso.symm ⟨x v, mem_image_of_mem x (mem_univ v)⟩)
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨fun _ _ h => x.injective (congrArg Subtype.val (iso.symm.injective h)),
          (Fintype.card_fin _).symm⟩)
    let φ : Equiv.Perm V ≃ LubyMIS.Ranking V := ⟨(·.trans σ₀), (·.trans σ₀.symm),
      fun _ => Equiv.ext fun _ => by simp, fun _ => Equiv.ext fun _ => by simp⟩
    have hJ (π : Equiv.Perm V) :
        lexPriorityJoiners G s uid (fun v => (x (π v)).val) = LubyMIS.joiners G s (φ π) :=
      Finset.filter_congr fun v _ => forall₂_congr fun w _ => imp_congr_right fun hadj => by
        have hlt : (x (π v)).val < (x (π w)).val ↔ φ π v < φ π w := by simp [φ, σ₀]
        exact ⟨fun h => hlt.1 (h.elim id fun h' => absurd
          (π.injective (x.injective (Fin.ext h'.1))) (G.ne_of_adj hadj)),
          fun h => Or.inl (hlt.2 h)⟩
    rw [Fintype.card_congr φ, Finset.sum_congr rfl fun π _ =>
      show g (π.toEmbedding.trans x) = LubyMIS.liveEdges G (LubyMIS.step G s (φ π)) by
        simp only [g, lexPriorityStep, LubyMIS.step, Equiv.coe_toEmbedding,
          Function.Embedding.trans_apply, hJ π],
      φ.sum_comp fun σ => LubyMIS.liveEdges G (LubyMIS.step G s σ)]
    exact LubyMIS.two_mul_sum_liveEdges_step_le G s
  have hperm (π : Equiv.Perm V) : ∑ x, g (π.toEmbedding.trans x) = ∑ x, g x := by
    simpa [Function.Embedding.congr] using
      (Equiv.embeddingCongr π.symm (Equiv.refl (Fin M))).sum_comp g
  refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := Equiv.Perm V))
  calc Fintype.card (Equiv.Perm V) * (2 * ∑ x, g x)
      = ∑ x, 2 * ∑ π : Equiv.Perm V, g (π.toEmbedding.trans x) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hperm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          mul_left_comm]
    _ ≤ ∑ _x, Fintype.card (Equiv.Perm V) * LubyMIS.liveEdges G s :=
        Finset.sum_le_sum fun x _ => horbit x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_left_comm]

/-- Step towards `#7505` and `#3270` (independent-coin `LOCAL` random-priority Luby, after
[Luby][Luby1986] and Lemma 7.14 of [Wattenhofer][Wattenhofer2016], §7.3, p. 78): one phase drawing
independent uniform per-vertex priorities in `Fin (4 |V| ^ 2 + 1)` via `ProbComp.sampleEach` keeps
at most `3 / 4` of the live edges in expectation (`4 · E[liveEdges'] ≤ 3 · liveEdges`). -/
theorem four_mul_expect_liveEdges_localUidPriorityPhase_le (uid : V → ℕ) (s : LubyMIS.State V) :
    4 * ∑' t, ProbComp.eval (localUidPriorityPhase G uid s) t * (LubyMIS.liveEdges G t : ℝ≥0∞) ≤
      3 * (LubyMIS.liveEdges G s : ℝ≥0∞) := by
  classical
  rw [eval_localUidPriorityPhase, PMF.tsum_map_mul, tsum_fintype]
  ennreal_to_real
  let n := Fintype.card V
  let M := localPriorityRange V
  let g (r : V → Fin M) := LubyMIS.liveEdges G (lexPriorityStep G s uid fun v => (r v).val)
  rcases Nat.eq_zero_or_pos (LubyMIS.liveEdges G s) with hE0 | hEpos
  · have h0 (r : V → ℕ) := Nat.le_zero.1 (hE0 ▸ liveEdges_lexPriorityStep_le G s uid r)
    simp only [hE0, h0, Nat.cast_zero, mul_zero, Finset.sum_const_zero, le_refl]
  · let e := Fintype.equivFin V
    let _ : Fintype (Fin n ↪ Fin M) := Fintype.ofFinite _
    let _ : Fintype (V ↪ Fin M) := Fintype.ofFinite _
    have _ : Nonempty (Fin n ↪ Fin M) := ⟨Fin.castLEEmb ((Nat.le_self_pow two_ne_zero n).trans
      (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by decide))))⟩
    let ψ : (Fin n → Fin M) ≃ (V → Fin M) :=
      ⟨(· ∘ e), (· ∘ e.symm), fun _ => funext fun _ => by simp, fun _ => funext fun _ => by simp⟩
    let χ : (Fin n ↪ Fin M) ≃ (V ↪ Fin M) := ⟨(e.toEmbedding.trans ·), (e.symm.toEmbedding.trans ·),
      fun _ => Function.Embedding.ext fun _ => by simp,
      fun _ => Function.Embedding.ext fun _ => by simp⟩
    let f (a : Fin n → Fin M) : ℝ := (g (ψ a) : ℝ) / LubyMIS.liveEdges G s
    have hsplit := PMF.expect_le_expect_embedding_add (α := Fin M) n f (fun _ => by positivity)
      fun _ => div_le_one_of_le₀ (Nat.cast_le.2 (liveEdges_lexPriorityStep_le G s uid _))
        (by positivity)
    have hlhs : (∑ r : V → Fin M, (PMF.uniformOfFintype (V → Fin M) r).toReal *
        (LubyMIS.liveEdges G (lexPriorityStep G s uid fun v => (r v).val) : ℝ)) =
        LubyMIS.liveEdges G s * (𝔼 a : Fin n → Fin M, f a) := by
      rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, ψ.sum_comp (g · : _ → ℝ),
        div_right_comm _ (LubyMIS.liveEdges G s : ℝ), mul_div_cancel₀ _ (Nat.cast_pos.2 hEpos).ne',
        Fintype.card_congr ψ, div_eq_inv_mul, Finset.mul_sum]
      simp [g, PMF.uniformOfFintype_apply]
    have hemb : (𝔼 x : Fin n ↪ Fin M, f x) ≤ 1 / 2 := by
      rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, ← Nat.cast_sum,
        show (∑ x : Fin n ↪ Fin M, g (ψ x)) = _ from χ.sum_comp (g ·),
        div_div, div_le_iff₀ (by positivity), Fintype.card_congr χ]
      cast_linarith [two_mul_sum_embedding_liveEdges_le G (M := M) s uid]
    have hcol : (n.choose 2 : ℝ) / Fintype.card (Fin M) ≤ 1 / 4 := by
      rw [Fintype.card_fin, div_le_iff₀ (by exact_mod_cast Nat.succ_pos (4 * n ^ 2))]
      cast_linarith [Nat.choose_le_pow n 2, show M = 4 * n ^ 2 + 1 from rfl]
    rw [hlhs]
    nlinarith [show (0 : ℝ) < LubyMIS.liveEdges G s by exact_mod_cast hEpos]

/-- Step towards `#7505` and `#3270` (independent-coin `LOCAL` random-priority Luby): after `k`
phases (`2 * k` synchronous `LOCAL` rounds) of `localUidPriorityRun`,
`4 ^ k · E[liveEdges_k] ≤ 3 ^ k · |E(G)|`. -/
theorem four_pow_mul_expect_liveEdges_localUidPriorityRun_le (uid : V → ℕ) (k : ℕ) :
    (4 : ℝ≥0∞) ^ k *
        ∑' t, ProbComp.eval (localUidPriorityRun G uid k) t * (LubyMIS.liveEdges G t : ℝ≥0∞) ≤
      (3 : ℝ≥0∞) ^ k * G.edgeFinset.card := by
  rw [eval_localUidPriorityRun]
  simpa only [ProbComp.expect, LubyMIS.liveEdges_init] using
    ProbComp.pow_mul_expect_iterate_le (localUidPriorityPhase G uid) LubyMIS.init
      (fun t => (LubyMIS.liveEdges G t : ℝ≥0∞))
      (four_mul_expect_liveEdges_localUidPriorityPhase_le G uid) k

private theorem live_lexPriorityStep_eq_empty_of_liveEdges_eq_zero {s : LubyMIS.State V}
    (h0 : LubyMIS.liveEdges G s = 0) (uid r : V → ℕ) :
    (lexPriorityStep G s uid r).live = ∅ := by
  have hedge_empty : (LubyMIS.liveGraph G s.live).edgeFinset = ∅ := Finset.card_eq_zero.1 h0
  have hno_adj : ∀ u ∈ s.live, ∀ w ∈ s.live, ¬ G.Adj u w := fun u hu w hw hadj => by
    have hmem : s(u, w) ∈ (LubyMIS.liveGraph G s.live).edgeFinset :=
      (SimpleGraph.mem_edgeFinset).2 ⟨hadj, hu, hw⟩
    simp [hedge_empty] at hmem
  refine Finset.eq_empty_iff_forall_notMem.2 fun v hv => ?_
  obtain ⟨hL, hnotJ, -⟩ := (mem_lexPriorityStep_live G).1 hv
  exact hnotJ ((mem_lexPriorityJoiners G).2
    ⟨hL, fun w hw hadj => absurd hadj (hno_adj v hL w hw)⟩)

omit [DecidableEq V] in
/-- Step towards `#7505` and `#3270` (independent-coin `LOCAL` random-priority Luby): after `k + 1`
phases (`2 * (k + 1)` synchronous `LOCAL` rounds) of `localUidPriorityRun`, some vertex remains live
with probability at most `(3 / 4) ^ k · |E(G)|`. -/
theorem four_pow_mul_toOuterMeasure_live_nonempty_localUidPriorityRun_le (uid : V → ℕ) (k : ℕ) :
    (4 : ℝ≥0∞) ^ k *
        (ProbComp.eval (localUidPriorityRun G uid (k + 1))).toOuterMeasure {s | s.live.Nonempty} ≤
      (3 : ℝ≥0∞) ^ k * G.edgeFinset.card := by
  classical
  rw [eval_localUidPriorityRun, OracleComp.iterate_succ, ProbComp.eval_bind,
    ← eval_localUidPriorityRun]
  refine (mul_le_mul_right (PMF.toOuterMeasure_bind_le_tsum_nat _ _ _ (LubyMIS.liveEdges G)
    fun a _ h0 b hb => ?_) _).trans (four_pow_mul_expect_liveEdges_localUidPriorityRun_le G uid k)
  supp_cases hb [eval_localUidPriorityPhase] with ⟨r, rfl⟩
  simp [live_lexPriorityStep_eq_empty_of_liveEdges_eq_zero G h0 uid]

private theorem two_mul_3_pow_3_le_4_pow_3 : 2 * 3 ^ 3 ≤ 4 ^ 3 := by decide

omit [DecidableEq V] in
/-- Step towards `#7505` and `#3270` (independent-coin `LOCAL` random-priority Luby, after
[Luby][Luby1986] and Corollary 7.18 of [Wattenhofer][Wattenhofer2016], §7.3, p. 79): since
`2 · 3 ^ 3 ≤ 4 ^ 3`, every `3` phases at least halve the expected live edges; on a nonempty graph
(`[Nonempty V]`), after `3 * (c + 2) * ⌈log₂ |V|⌉ + 1` phases
(`2 * (3 * (c + 2) * ⌈log₂ |V|⌉ + 1)` synchronous `LOCAL` rounds) with independent per-vertex
uniform priorities in `Fin (4 |V| ^ 2 + 1)` via `ProbComp.sampleEach`, `localUidPriorityMIS` fails
to output a maximal independent set with probability at most `|V| ^ (-c)`. -/
-- Nonemptiness excludes the vacuous `V = Empty` (`0⁻¹ = ⊤`) case; the `ℝ≥0∞` bound holds
-- algebraically without it.
@[nolint unusedArguments]
theorem toOuterMeasure_not_maximal_localUidPriorityMIS_le_inv_pow [Nonempty V] (uid : V → ℕ)
    (c : ℕ) :
    (ProbComp.eval
        (localUidPriorityMIS G uid (3 * (c + 2) * Nat.clog 2 (Fintype.card V) + 1))).toOuterMeasure
        {S | ¬ Maximal G.IsIndepSet (S : Set V)} ≤ ((Fintype.card V : ℝ≥0∞) ^ c)⁻¹ := by
  rw [localUidPriorityMIS]
  exact toOuterMeasure_not_maximal_le_inv_pow_of_geometric G (run := localUidPriorityRun G uid)
    (by decide) two_mul_3_pow_3_le_4_pow_3
    (fun hs => invariant_of_mem_support_localUidPriorityRun G hs)
    (four_pow_mul_toOuterMeasure_live_nonempty_localUidPriorityRun_le G uid) c

end LocalUidPriority

/-! ### Variant B: Independent-coin degree-weighted Luby in `LOCAL` (`1 / (2 d(v))` marking) -/

section VariantB

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Priority comparison of [Wattenhofer][Wattenhofer2016], §7.2, Algorithm 7.6: `w` outranks `u`
when `w` has strictly larger live degree, or equal live degree and strictly larger identifier. -/
@[expose] def higherPriority (s : LubyMIS.State V) (uid : V → ℕ) (u w : V) : Prop :=
  let d := (LubyMIS.liveGraph G s.live).degree
  d u < d w ∨ (d u = d w ∧ uid u < uid w)

instance (s : LubyMIS.State V) (uid : V → ℕ) : DecidableRel (higherPriority G s uid) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

private theorem higherPriority_asymm {s : LubyMIS.State V} {uid : V → ℕ} {u w : V}
    (h : higherPriority G s uid u w) : ¬ higherPriority G s uid w u := by
  unfold higherPriority at h ⊢
  dsimp only at h ⊢
  omega

private theorem higherPriority_total {s : LubyMIS.State V} {uid : V → ℕ}
    (huid : Function.Injective uid) {u w : V} (hne : u ≠ w) :
    higherPriority G s uid u w ∨ higherPriority G s uid w u := by
  have huid_ne : uid u ≠ uid w := fun h => hne (huid h)
  unfold higherPriority
  dsimp only
  omega

private theorem degree_le_of_higherPriority {s : LubyMIS.State V} {uid : V → ℕ} {u w : V}
    (h : higherPriority G s uid u w) :
    (LubyMIS.liveGraph G s.live).degree u ≤ (LubyMIS.liveGraph G s.live).degree w := by
  unfold higherPriority at h
  dsimp only at h
  omega

/-- Degree-weighted marking probability of Algorithm 7.6 ([Wattenhofer][Wattenhofer2016], §7.2):
`0` for non-live vertices, `1` for isolated live vertices (`d_H(v) = 0`), and `1 / (2 d_H(v))` for
live vertices with `d_H(v) ≥ 1`. -/
@[expose] def markProb (s : LubyMIS.State V) (v : V) : ℚ :=
  if v ∈ s.live then
    let d := (LubyMIS.liveGraph G s.live).degree v
    if d = 0 then 1 else 1 / (2 * (d : ℚ))
  else 0

theorem markProb_nonneg (s : LubyMIS.State V) (v : V) : 0 ≤ markProb G s v := by
  unfold markProb
  dsimp only
  split_ifs with hv hd
  · exact zero_le_one
  · positivity
  · exact le_rfl

theorem markProb_le_one (s : LubyMIS.State V) (v : V) : markProb G s v ≤ 1 := by
  unfold markProb
  dsimp only
  split_ifs with hv hd
  · exact le_rfl
  · exact div_le_one_of_le₀ (by cast_linarith [Nat.pos_of_ne_zero hd]) (by positivity)
  · exact zero_le_one

/-- Sample independent degree-weighted Bernoulli marks across all vertices via
`ProbComp.sampleEach` and `ProbComp.bernoulliRat`. -/
noncomputable def sampleMarks (s : LubyMIS.State V) : ProbComp (V → Bool) :=
  ProbComp.sampleEach fun v => ProbComp.bernoulliRat (markProb G s v)

/-- Live vertices that marked themselves and have no marked live neighbor of higher `(d_H, uid)`
priority. -/
@[expose] def coinJoiners (s : LubyMIS.State V) (uid : V → ℕ) (m : V → Bool) : Finset V :=
  {v ∈ s.live |
    m v = true ∧ ∀ w ∈ s.live, G.Adj v w → higherPriority G s uid v w → m w = false}

/-- Deterministic state update of one degree-weighted Luby phase for mark vector `m`. -/
@[expose] def coinStep (s : LubyMIS.State V) (uid : V → ℕ) (m : V → Bool) : LubyMIS.State V where
  chosen := s.chosen ∪ coinJoiners G s uid m
  live := {v ∈ s.live | v ∉ coinJoiners G s uid m ∧ ∀ u ∈ coinJoiners G s uid m, ¬ G.Adj u v}

/-- One randomized phase of degree-weighted Luby (`[Wattenhofer2016]`, Algorithm 7.6). -/
noncomputable def coinPhase (uid : V → ℕ) (s : LubyMIS.State V) : ProbComp (LubyMIS.State V) := do
  let m ← sampleMarks G s
  return coinStep G s uid m

/-- Iterate `k` randomized phases of degree-weighted Luby from `LubyMIS.init`. -/
noncomputable def coinRun (uid : V → ℕ) (k : ℕ) : ProbComp (LubyMIS.State V) :=
  OracleComp.iterate k (coinPhase G uid) LubyMIS.init

/-- Output independent set chosen after `k` phases of degree-weighted Luby. -/
noncomputable def coinLubyMIS (uid : V → ℕ) (k : ℕ) : ProbComp (Finset V) :=
  LubyMIS.State.chosen <$> coinRun G uid k

theorem mem_coinJoiners {s : LubyMIS.State V} {uid : V → ℕ} {m : V → Bool} {v : V} :
    v ∈ coinJoiners G s uid m ↔
      v ∈ s.live ∧ m v = true ∧
        ∀ w ∈ s.live, G.Adj v w → higherPriority G s uid v w → m w = false := by
  simp only [coinJoiners, mem_filter]

theorem coinStep_chosen (s : LubyMIS.State V) (uid : V → ℕ) (m : V → Bool) :
    (coinStep G s uid m).chosen = s.chosen ∪ coinJoiners G s uid m := rfl

theorem mem_coinStep_live {s : LubyMIS.State V} {uid : V → ℕ} {m : V → Bool} {v : V} :
    v ∈ (coinStep G s uid m).live ↔
      v ∈ s.live ∧ v ∉ coinJoiners G s uid m ∧ ∀ u ∈ coinJoiners G s uid m, ¬ G.Adj u v := by
  simp only [coinStep, mem_filter]

theorem coinStep_live_subset (s : LubyMIS.State V) (uid : V → ℕ) (m : V → Bool) :
    (coinStep G s uid m).live ⊆ s.live :=
  fun _ hv => ((mem_coinStep_live G).1 hv).1

theorem eval_coinPhase (uid : V → ℕ) (s : LubyMIS.State V) :
    ProbComp.eval (coinPhase G uid s) =
      (ProbComp.eval (sampleMarks G s)).map (coinStep G s uid) := by
  rw [coinPhase, ProbComp.eval_bind]
  rfl

/-! #### Three-round synchronous `LOCAL` realization of one degree-weighted phase -/

/-- One-round `BroadcastProtocol` in which every node broadcasts its `live` bit and counts its live
neighbors (`d_H(u)`). -/
@[expose] def liveDegreeProtocol : BroadcastProtocol Bool (Bool × ℕ) Bool ℕ where
  init live := (live, 0)
  send _ s := s.1
  recv _ s msgs := (s.1, (msgs.filter (· = true)).card)
  output s := if s.1 then s.2 else 0

/-- In `1` synchronous broadcast round, `liveDegreeProtocol` computes
`(LubyMIS.liveGraph G s.live).degree u` at every vertex `u`. -/
theorem liveDegreeProtocol_run (s : LubyMIS.State V) (u : V) :
    liveDegreeProtocol.run G (fun v => decide (v ∈ s.live)) 1 u =
      (LubyMIS.liveGraph G s.live).degree u := by
  change (if decide (u ∈ s.live) = true then
      ((((G.neighborFinset u).val.map fun w => decide (w ∈ s.live)).filter
        (· = true)).card)
    else 0) = (LubyMIS.liveGraph G s.live).degree u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hu : u ∈ s.live
  · simp only [hu, decide_true, ↓reduceIte, Multiset.filter_map, Function.comp_def,
      decide_eq_true_eq, ← Finset.filter_val, Multiset.card_map, ← Finset.card_def]
    refine congrArg Finset.card ?_
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset,
      LubyMIS.liveGraph_adj, hu, true_and]
  · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact hu ((SimpleGraph.mem_neighborFinset _ _ _).1 hw).2.1

/-- Per-node input to the 2-round conflict-resolution and deactivation `BroadcastProtocol`. -/
structure CoinResolveInput where
  /-- Node identifier for tie-breaking. -/
  uid : ℕ
  /-- Whether the node was already chosen before this phase. -/
  chosen : Bool
  /-- Whether the node is live at the start of this phase. -/
  live : Bool
  /-- Live degree `d_H(u)` learned from `liveDegreeProtocol`. -/
  liveDeg : ℕ
  /-- Local degree-weighted coin flip `m u`. -/
  marked : Bool
  deriving @[expose] DecidableEq

/-- Per-node state for `coinResolveProtocol`. -/
structure CoinResolveState where
  /-- Node identifier. -/
  uid : ℕ
  /-- Current `chosen` bit. -/
  chosen : Bool
  /-- Current `live` bit. -/
  live : Bool
  /-- Live degree `d_H(u)` at the start of the phase. -/
  liveDeg : ℕ
  /-- Local mark bit `m u`. -/
  marked : Bool
  /-- Whether this node won Step 2 (`u ∈ coinJoiners`). -/
  joining : Bool
  deriving @[expose] DecidableEq

/-- One-hop broadcast message for `coinResolveProtocol`. -/
structure CoinResolveMsg where
  /-- Sender's UID. -/
  uid : ℕ
  /-- Sender's `live` bit. -/
  live : Bool
  /-- Sender's `liveDeg`. -/
  liveDeg : ℕ
  /-- Sender's `marked` bit. -/
  marked : Bool
  /-- Sender's `joining` bit. -/
  joining : Bool
  deriving @[expose] DecidableEq

/-- Per-node output `(chosen, live)` after the 2-round conflict-resolution protocol. -/
structure CoinResolveOutput where
  /-- Updated `chosen` bit. -/
  chosen : Bool
  /-- Updated `live` bit. -/
  live : Bool
  deriving @[expose] DecidableEq

/-- Two-round `BroadcastProtocol` executing Steps 2–3 of Algorithm 7.6:
Round `0` exchanges `(uid, live, liveDeg, marked)` to determine `joining`; Round `1` exchanges
`joining` to update `(chosen, live)`. -/
@[expose] def coinResolveProtocol :
    BroadcastProtocol CoinResolveInput CoinResolveState CoinResolveMsg CoinResolveOutput where
  init inp :=
    { uid := inp.uid
      chosen := inp.chosen
      live := inp.live
      liveDeg := inp.liveDeg
      marked := inp.marked
      joining := false }
  send _ st :=
    { uid := st.uid
      live := st.live
      liveDeg := st.liveDeg
      marked := st.marked
      joining := st.joining }
  recv r st msgs :=
    if r = 0 then
      let won := st.live && st.marked && decide (∀ msg ∈ msgs,
        msg.live = true →
          (st.liveDeg < msg.liveDeg ∨ (st.liveDeg = msg.liveDeg ∧ st.uid < msg.uid)) →
            msg.marked = false)
      { st with joining := won }
    else
      let noNbrJoined := decide (∀ msg ∈ msgs, msg.joining = false)
      { st with
        chosen := st.chosen || st.joining
        live := st.live && !st.joining && noNbrJoined }
  output st := { chosen := st.chosen, live := st.live }

omit [DecidableEq V] in
private theorem coinResolveProtocol_state_succ (inp : V → CoinResolveInput) (r : ℕ) (u : V) :
    coinResolveProtocol.state G inp (r + 1) u =
      let st := coinResolveProtocol.state G inp r u
      let msgs := (G.neighborFinset u).val.map fun w =>
        let sw := coinResolveProtocol.state G inp r w
        ({ uid := sw.uid, live := sw.live, liveDeg := sw.liveDeg,
           marked := sw.marked, joining := sw.joining } : CoinResolveMsg)
      if r = 0 then
        { st with joining := st.live && st.marked && decide (∀ msg ∈ msgs,
            msg.live = true →
              (st.liveDeg < msg.liveDeg ∨ (st.liveDeg = msg.liveDeg ∧ st.uid < msg.uid)) →
                msg.marked = false) }
      else
        { st with
          chosen := st.chosen || st.joining
          live := st.live && !st.joining && decide (∀ msg ∈ msgs, msg.joining = false) } := rfl

/-- Running `coinResolveProtocol` for `2` synchronous `LOCAL` rounds from the locally computed live
degrees and coin flips `m` produces the exact `(chosen, live)` state `coinStep G s uid m`. -/
theorem coinResolveProtocol_run (s : LubyMIS.State V) (uid : V → ℕ) (m : V → Bool) (u : V) :
    let inp : V → CoinResolveInput := fun v =>
      { uid := uid v
        chosen := decide (v ∈ s.chosen)
        live := decide (v ∈ s.live)
        liveDeg := liveDegreeProtocol.run G (fun w => decide (w ∈ s.live)) 1 v
        marked := m v }
    ((coinResolveProtocol.run G inp 2 u).chosen = true ↔ u ∈ (coinStep G s uid m).chosen) ∧
    ((coinResolveProtocol.run G inp 2 u).live = true ↔ u ∈ (coinStep G s uid m).live) := by
  intro inp
  have h0_eq : ∀ w, coinResolveProtocol.state G inp 0 w =
      { uid := uid w
        chosen := decide (w ∈ s.chosen)
        live := decide (w ∈ s.live)
        liveDeg := (LubyMIS.liveGraph G s.live).degree w
        marked := m w
        joining := false } := fun w => by
    change coinResolveProtocol.init (inp w) = _
    dsimp only [coinResolveProtocol, inp]
    rw [liveDegreeProtocol_run]
  have hjoin : ∀ w,
      (coinResolveProtocol.state G inp 1 w).joining = true ↔
        w ∈ coinJoiners G s uid m := by
    intro w
    change (coinResolveProtocol.state G inp (0 + 1) w).joining = true ↔ _
    rw [coinResolveProtocol_state_succ]
    simp only [↓reduceIte, h0_eq, Bool.and_eq_true, decide_eq_true_eq, Multiset.mem_map,
      Finset.mem_val, SimpleGraph.mem_neighborFinset, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, mem_coinJoiners, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h z hz hadj hprio => h z hadj hz hprio, fun h z hadj hz hprio => h z hz hadj hprio⟩
  have hst2 : coinResolveProtocol.run G inp 2 u =
      { chosen := (coinResolveProtocol.state G inp (1 + 1) u).chosen
        live := (coinResolveProtocol.state G inp (1 + 1) u).live } := rfl
  rw [hst2, coinResolveProtocol_state_succ]
  have h1_chosen : (coinResolveProtocol.state G inp 1 u).chosen = decide (u ∈ s.chosen) := rfl
  have h1_live : (coinResolveProtocol.state G inp 1 u).live = decide (u ∈ s.live) := rfl
  simp only [Nat.one_ne_zero, ↓reduceIte, h1_chosen, h1_live, Bool.or_eq_true, hjoin,
    coinStep_chosen, mem_union, Bool.and_eq_true, decide_eq_true_eq, Multiset.mem_map,
    Finset.mem_val, SimpleGraph.mem_neighborFinset, mem_coinStep_live, Bool.not_eq_true',
    ← Bool.not_eq_true, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    forall_adj_notMem_iff, and_assoc, iff_self, true_and]

/-- Local marking probability computed by a node solely from its own `live` bit and its locally
discovered `liveDeg` (`0` if non-live, `1` if `liveDeg = 0`, and `1 / (2 * liveDeg)` otherwise). -/
@[expose] def localMarkProb (live : Bool) (liveDeg : ℕ) : ℚ :=
  if live then
    if liveDeg = 0 then 1 else 1 / (2 * (liveDeg : ℚ))
  else 0

/-- One `3`-round synchronous `LOCAL` phase of degree-weighted Luby:
1. `1` broadcast round (`liveDegreeProtocol`) in which each node learns `liveDeg`;
2. independent local Bernoulli coin flips with probability `localMarkProb`;
3. `2` broadcast rounds (`coinResolveProtocol`) updating `(chosen, live)`. -/
noncomputable def localCoinPhase (uid : V → ℕ) (s : LubyMIS.State V) :
    ProbComp (LubyMIS.State V) := do
  let liveDeg := liveDegreeProtocol.run G (fun v => decide (v ∈ s.live)) 1
  let m ← ProbComp.sampleEach fun v =>
    ProbComp.bernoulliRat (localMarkProb (decide (v ∈ s.live)) (liveDeg v))
  let out := coinResolveProtocol.run G
    (fun v =>
      { uid := uid v
        chosen := decide (v ∈ s.chosen)
        live := decide (v ∈ s.live)
        liveDeg := liveDeg v
        marked := m v }) 2
  return { chosen := univ.filter fun u => (out u).chosen = true
           live := univ.filter fun u => (out u).live = true }

/-- Iterate `k` synchronous `3`-round `LOCAL` phases (`3 * k` communication rounds in total) of
degree-weighted Luby from `LubyMIS.init`. -/
noncomputable def localCoinRun (uid : V → ℕ) (k : ℕ) : ProbComp (LubyMIS.State V) :=
  OracleComp.iterate k (localCoinPhase G uid) LubyMIS.init

/-- Output independent set chosen after `k` synchronous `3`-round `LOCAL` phases (`3 * k`
communication rounds) of degree-weighted Luby. -/
noncomputable def localCoinLubyMIS (uid : V → ℕ) (k : ℕ) : ProbComp (Finset V) :=
  LubyMIS.State.chosen <$> localCoinRun G uid k

/-- Each `3`-round `LOCAL` phase `localCoinPhase G uid s` equals `coinPhase G uid s` as a
`ProbComp` program. -/
theorem localCoinPhase_eq_coinPhase (uid : V → ℕ) (s : LubyMIS.State V) :
    localCoinPhase G uid s = coinPhase G uid s := by
  have hprob : (fun v =>
      ProbComp.bernoulliRat
        (localMarkProb (decide (v ∈ s.live))
          (liveDegreeProtocol.run G (fun w => decide (w ∈ s.live)) 1 v))) =
      fun v => ProbComp.bernoulliRat (markProb G s v) := by
    funext v
    congr 1
    rw [liveDegreeProtocol_run]
    unfold localMarkProb markProb
    by_cases hv : v ∈ s.live <;> simp [hv]
  have hout : ∀ m : V → Bool,
      ({ chosen := univ.filter fun u =>
           (coinResolveProtocol.run G
             (fun v =>
               { uid := uid v
                 chosen := decide (v ∈ s.chosen)
                 live := decide (v ∈ s.live)
                 liveDeg := liveDegreeProtocol.run G (fun w => decide (w ∈ s.live)) 1 v
                 marked := m v }) 2 u).chosen = true
         live := univ.filter fun u =>
           (coinResolveProtocol.run G
             (fun v =>
               { uid := uid v
                 chosen := decide (v ∈ s.chosen)
                 live := decide (v ∈ s.live)
                 liveDeg := liveDegreeProtocol.run G (fun w => decide (w ∈ s.live)) 1 v
                 marked := m v }) 2 u).live = true } :
        LubyMIS.State V) = coinStep G s uid m := fun m =>
    state_eq_of_iff (fun u => (coinResolveProtocol_run G s uid m u).1)
      (fun u => (coinResolveProtocol_run G s uid m u).2)
  dsimp only [localCoinPhase, coinPhase, sampleMarks]
  rw [hprob]
  congr 1 with m : 1
  rw [hout m]

/-- `k` synchronous `3`-round `LOCAL` phases `localCoinRun G uid k` equal `coinRun G uid k`. -/
theorem localCoinRun_eq_coinRun (uid : V → ℕ) (k : ℕ) :
    localCoinRun G uid k = coinRun G uid k := by
  simp only [localCoinRun, coinRun, funext (localCoinPhase_eq_coinPhase G uid)]

/-- Law equality between `localCoinRun` (`3 * k` synchronous `LOCAL` rounds) and `coinRun`. -/
theorem eval_localCoinRun (uid : V → ℕ) (k : ℕ) :
    ProbComp.eval (localCoinRun G uid k) = ProbComp.eval (coinRun G uid k) :=
  congrArg ProbComp.eval (localCoinRun_eq_coinRun G uid k)

/-- Law equality between `localCoinLubyMIS` (`3 * k` synchronous `LOCAL` rounds) and
`coinLubyMIS`. -/
theorem eval_localCoinLubyMIS (uid : V → ℕ) (k : ℕ) :
    ProbComp.eval (localCoinLubyMIS G uid k) = ProbComp.eval (coinLubyMIS G uid k) := by
  simp only [localCoinLubyMIS, coinLubyMIS, localCoinRun_eq_coinRun]

/-! #### `Invariant` preservation for injective identifiers -/

/-- For injective `uid`, `coinStep` preserves `LubyMIS.Invariant G` under every mark vector
`m : V → Bool`. -/
theorem invariant_coinStep {s : LubyMIS.State V} (hs : LubyMIS.Invariant G s) {uid : V → ℕ}
    (huid : Function.Injective uid) (m : V → Bool) :
    LubyMIS.Invariant G (coinStep G s uid m) :=
  hs.of_joiners G (fun _ hv => ((mem_coinJoiners G).1 hv).1) fun u hu v hv huv hadj => by
    obtain ⟨hul, hum, hup⟩ := (mem_coinJoiners G).1 hu
    obtain ⟨hvl, hvm, hvp⟩ := (mem_coinJoiners G).1 hv
    rcases higherPriority_total G huid huv with hp | hp
    · exact Bool.false_ne_true ((hup v hvl hadj hp).symm.trans hvm)
    · exact Bool.false_ne_true ((hvp u hul hadj.symm hp).symm.trans hum)

/-- For injective `uid`, every reachable state of `coinRun` satisfies `LubyMIS.Invariant G`. -/
theorem invariant_of_mem_support_coinRun {uid : V → ℕ} (huid : Function.Injective uid)
    {k : ℕ} {s : LubyMIS.State V} (hs : s ∈ (ProbComp.eval (coinRun G uid k)).support) :
    LubyMIS.Invariant G s :=
  ProbComp.iterate_invariant k (coinPhase G uid) LubyMIS.init (fun _ s => LubyMIS.Invariant G s)
    (LubyMIS.invariant_init G)
    (fun _ _ s hinv next hnext => by
      supp_cases hnext [eval_coinPhase] with ⟨m, _, rfl⟩
      exact invariant_coinStep G hinv huid m) s hs

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after [Luby][Luby1986] and Algorithm
7.6 of [Wattenhofer][Wattenhofer2016], §7.2, p. 73): for injective `uid` and any phase count `k`,
every support outcome of `coinLubyMIS G uid k` is an independent set of `G`. -/
theorem isIndepSet_of_mem_support_coinLubyMIS {uid : V → ℕ} (huid : Function.Injective uid)
    {k : ℕ} {S : Finset V} (hS : S ∈ (ProbComp.eval (coinLubyMIS G uid k)).support) :
    G.IsIndepSet (S : Set V) := by
  supp_cases hS [coinLubyMIS] with ⟨s, hs, rfl⟩
  exact (invariant_of_mem_support_coinRun G huid hs).isIndepSet

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after [Luby][Luby1986] and Algorithm
7.6 of [Wattenhofer][Wattenhofer2016], §7.2, p. 73): for injective `uid`, after `k` synchronous
`3`-round `LOCAL` phases (`3 * k` rounds), every support outcome of `localCoinLubyMIS G uid k`
is an independent set of `G`.
-/
theorem isIndepSet_of_mem_support_localCoinLubyMIS {uid : V → ℕ} (huid : Function.Injective uid)
    {k : ℕ} {S : Finset V} (hS : S ∈ (ProbComp.eval (localCoinLubyMIS G uid k)).support) :
    G.IsIndepSet (S : Set V) :=
  isIndepSet_of_mem_support_coinLubyMIS G huid (eval_localCoinLubyMIS G uid k ▸ hS)

/-! #### Product-coin independence helpers and single-phase progress -/

private theorem eval_sampleMarks (s : LubyMIS.State V) :
    ProbComp.eval (sampleMarks G s) =
      PMF.pi fun v => ProbComp.eval (ProbComp.bernoulliRat (markProb G s v)) :=
  ProbComp.eval_sampleEach _

private theorem toReal_eval_markCoin_true (s : LubyMIS.State V) (v : V) :
    (ProbComp.eval (ProbComp.bernoulliRat (markProb G s v)) true).toReal =
      (markProb G s v : ℝ) :=
  ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc (markProb_nonneg G s v) (markProb_le_one G s v)

private theorem toReal_eval_markCoin_true_of_degree_ne_zero {s : LubyMIS.State V} {v : V}
    (hv : v ∈ s.live) (hd : (LubyMIS.liveGraph G s.live).degree v ≠ 0) :
    (ProbComp.eval (ProbComp.bernoulliRat (markProb G s v)) true).toReal =
      (1 : ℝ) / (2 * (LubyMIS.liveGraph G s.live).degree v) := by
  rw [toReal_eval_markCoin_true]
  simp only [markProb, hv, hd, ↓reduceIte]
  push_cast
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem one_div_two_mul_le_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℝ) / (2 * b) ≤ 1 / (2 * a) :=
  one_div_le_one_div_of_le (mul_pos two_pos (Nat.cast_pos.2 ha)) (by gcongr)

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after [Luby][Luby1986] and Algorithm
7.6 of [Wattenhofer][Wattenhofer2016], §7.2, p. 73): whenever `s.live` is nonempty, a single phase
of `coinPhase G uid s` strictly reduces `s.live.card` with probability at least `1 / (2 |V|)`
(since the highest-`(d_H, uid)` live vertex joins whenever it marks itself). -/
theorem inv_two_mul_card_le_prob_live_lt {s : LubyMIS.State V} (hs : s.live.Nonempty)
    (uid : V → ℕ) :
    (1 : ℝ) / (2 * Fintype.card V) ≤
      ((ProbComp.eval (coinPhase G uid s)).toOuterMeasure
        {t | t.live.card < s.live.card}).toReal := by
  let H := LubyMIS.liveGraph G s.live
  let M := s.live.sup uid + 1
  obtain ⟨v, hv_live, hv_max⟩ := s.live.exists_max_image (fun w => H.degree w * M + uid w) hs
  have hv_top : ∀ w ∈ s.live, ¬ higherPriority G s uid v w := by
    intro w hw hprio
    have hle : H.degree w * M + uid w ≤ H.degree v * M + uid v := hv_max w hw
    have huv_le : uid v < M := Nat.lt_succ_of_le (Finset.le_sup hv_live)
    unfold higherPriority at hprio
    dsimp only [H] at hprio hle
    rcases hprio with hlt | ⟨heq, hult⟩
    · have hmul : ((LubyMIS.liveGraph G s.live).degree v + 1) * M ≤
          (LubyMIS.liveGraph G s.live).degree w * M := Nat.mul_le_mul_right M hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rw [heq] at hle
      omega
  -- If `m v = true`, `v` joins `coinJoiners` and `(coinStep G s uid m).live.card < s.live.card`.
  have hshrink : ∀ m : V → Bool, m v = true →
      (coinStep G s uid m).live.card < s.live.card := by
    intro m hmv
    have hvJ : v ∈ coinJoiners G s uid m :=
      (mem_coinJoiners G).2 ⟨hv_live, hmv, fun w hw _ hprio => absurd hprio (hv_top w hw)⟩
    refine Finset.card_lt_card ⟨coinStep_live_subset G s uid m, fun hsub => ?_⟩
    exact ((mem_coinStep_live G).1 (hsub hv_live)).2.1 hvJ
  have hmono :
      ((ProbComp.eval (sampleMarks G s)).toOuterMeasure {m | m v = true}).toReal ≤
        ((ProbComp.eval (coinPhase G uid s)).toOuterMeasure
          {t | t.live.card < s.live.card}).toReal := by
    rw [eval_coinPhase, _root_.PMF.toOuterMeasure_map_apply]
    exact PMF.toOuterMeasure_toReal_mono _ fun m hm => hshrink m hm
  refine le_trans ?_ hmono
  rw [eval_sampleMarks, PMF.toOuterMeasure_pi_eq, toReal_eval_markCoin_true]
  by_cases hd0 : (LubyMIS.liveGraph G s.live).degree v = 0
  · simp only [markProb, hv_live, hd0, ↓reduceIte, Rat.cast_one]
    exact div_le_one_of_le₀ (by cast_linarith [Fintype.card_pos_iff.2 ⟨v⟩]) (by positivity)
  · rw [← toReal_eval_markCoin_true, toReal_eval_markCoin_true_of_degree_ne_zero G hv_live hd0]
    exact one_div_two_mul_le_of_le (Nat.pos_of_ne_zero hd0)
      ((LubyMIS.liveGraph G s.live).degree_lt_card_verts v).le

/-! #### Expected edge removal (`≥ |E(H)| / 72`, after `[Wattenhofer2016]` §7.2) -/

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after Lemma 7.7 of
[Wattenhofer][Wattenhofer2016], §7.2, pp. 73–74): every live vertex `v ∈ s.live` with live degree
`d_H(v) ≥ 1` joins `coinJoiners` with probability at least `1 / (4 d_H(v))`. -/
theorem one_div_four_deg_le_prob_coinJoiners {s : LubyMIS.State V} {uid : V → ℕ} {v : V}
    (hv : v ∈ s.live) (hdeg : 1 ≤ (LubyMIS.liveGraph G s.live).degree v) :
    (1 : ℝ) / (4 * (LubyMIS.liveGraph G s.live).degree v) ≤
      ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
        {m | v ∈ coinJoiners G s uid m}).toReal := by
  let H := LubyMIS.liveGraph G s.live
  let p : V → _root_.PMF Bool := fun u =>
    ProbComp.eval (ProbComp.bernoulliRat (markProb G s u))
  set highNbrs : Finset V := (H.neighborFinset v).filter (higherPriority G s uid v)
  have hv_not_high : v ∉ (highNbrs : Set V) := fun hmem =>
    H.loopless.irrefl v ((H.mem_neighborFinset v v).1 (Finset.mem_of_mem_filter v hmem))
  let anyHigh : Set (V → Bool) := ⋃ w ∈ highNbrs, {m | m w = true}
  have hdep_high : DependsOn (· ∈ anyHighᶜ) (highNbrs : Set V) := fun m₁ m₂ h => by
    simp only [anyHigh, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact propext (not_congr (exists_congr fun w => exists_congr fun hw => by rw [h w hw]))
  have hevent_eq : {m : V → Bool | v ∈ coinJoiners G s uid m} =
      {m | m v = true} ∩ anyHighᶜ := by
    ext m
    simp only [anyHigh, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
      exists_prop, not_exists, not_and, Bool.not_eq_true, mem_coinJoiners, hv, true_and,
      highNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact and_congr_right fun _ =>
      ⟨fun h w ⟨⟨hadj, _, hwl⟩, hprio⟩ => h w hwl hadj hprio,
       fun h w hwl hadj hprio => h w ⟨⟨hadj, hv, hwl⟩, hprio⟩⟩
  rw [hevent_eq, eval_sampleMarks, PMF.toOuterMeasure_pi_eq_inter p hv_not_high hdep_high,
    ENNReal.toReal_mul]
  have hpv : (p v true).toReal = (1 : ℝ) / (2 * H.degree v) :=
    toReal_eval_markCoin_true_of_degree_ne_zero G hv (by omega)
  have hany_le : ((PMF.pi p).toOuterMeasure anyHigh).toReal ≤ 1 / 2 := by
    refine (PMF.toOuterMeasure_toReal_biUnion_finset_le (PMF.pi p) highNbrs _).trans ?_
    have hterm : ∀ w ∈ highNbrs,
        ((PMF.pi p).toOuterMeasure {m | m w = true}).toReal ≤ (1 : ℝ) / (2 * H.degree v) := by
      intro w hw
      obtain ⟨hnbr, hprio⟩ := Finset.mem_filter.1 hw
      have hdw_ge : H.degree v ≤ H.degree w := degree_le_of_higherPriority G hprio
      rw [PMF.toOuterMeasure_pi_eq, toReal_eval_markCoin_true_of_degree_ne_zero G
        ((H.mem_neighborFinset v w).1 hnbr).2.2 (Nat.one_le_iff_ne_zero.1 (hdeg.trans hdw_ge))]
      exact one_div_two_mul_le_of_le hdeg hdw_ge
    have hcard_le : (highNbrs.card : ℝ) ≤ H.degree v := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq
        (SimpleGraph.card_neighborFinset_eq_degree H v)
    have hdv_pos : (0 : ℝ) < H.degree v := by exact_mod_cast hdeg
    calc ∑ w ∈ highNbrs, ((PMF.pi p).toOuterMeasure {m | m w = true}).toReal
        ≤ ∑ _w ∈ highNbrs, (1 : ℝ) / (2 * H.degree v) := Finset.sum_le_sum hterm
      _ = (highNbrs.card : ℝ) * ((1 : ℝ) / (2 * H.degree v)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H.degree v : ℝ) * ((1 : ℝ) / (2 * H.degree v)) := by gcongr
      _ = 1 / 2 := by
          have hne : (H.degree v : ℝ) ≠ 0 := ne_of_gt hdv_pos
          field_simp [hne]
  have hquiet_ge : (1 / 2 : ℝ) ≤ ((PMF.pi p).toOuterMeasure anyHighᶜ).toReal := by
    linarith [PMF.toOuterMeasure_toReal_add_compl (PMF.pi p) anyHigh]
  rw [hpv]
  calc (1 : ℝ) / (4 * H.degree v)
      = ((1 : ℝ) / (2 * H.degree v)) * (1 / 2) := by ring
    _ ≤ ((1 : ℝ) / (2 * H.degree v)) * ((PMF.pi p).toOuterMeasure anyHighᶜ).toReal := by gcongr

omit [Fintype V] [DecidableEq V] in
/-- Second-order inclusion–exclusion (Bonferroni) lower bound for finite distributions:
`Pr[⋃_{u ∈ S} E u] ≥ ∑_{u ∈ S} Pr[E u] - ∑_{(u, w) ∈ S.offDiag} Pr[E u ∩ E w]`. -/
private theorem bonferroni_toReal {α : Type} [Finite α] (μ : _root_.PMF α) (S : Finset V)
    (E : V → Set α) :
    (∑ u ∈ S, (μ.toOuterMeasure (E u)).toReal) -
        ∑ q ∈ S.offDiag, (μ.toOuterMeasure (E q.1 ∩ E q.2)).toReal ≤
      (μ.toOuterMeasure (⋃ u ∈ S, E u)).toReal := by
  classical
  let _ := Fintype.ofFinite α
  simp only [PMF.toOuterMeasure_toReal_eq_sum_ite]
  have hrew :
      (∑ u ∈ S, ∑ a : α, (μ a).toReal * if a ∈ E u then (1 : ℝ) else 0) -
        (∑ q ∈ S.offDiag, ∑ a : α, (μ a).toReal * if a ∈ E q.1 ∩ E q.2 then (1 : ℝ) else 0) =
      ∑ a : α, (μ a).toReal *
        ((∑ u ∈ S, if a ∈ E u then (1 : ℝ) else 0) -
          ∑ q ∈ S.offDiag, if a ∈ E q.1 ∩ E q.2 then (1 : ℝ) else 0) := by
    sum_ring
  rw [hrew]
  refine Finset.sum_le_sum fun a _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  set T := S.filter (a ∈ E ·)
  have h1 : (∑ u ∈ S, if a ∈ E u then (1 : ℝ) else 0) = T.card := by simp [T]
  have h2 : (∑ q ∈ S.offDiag, if a ∈ E q.1 ∩ E q.2 then (1 : ℝ) else 0) =
      (T.card : ℝ) * ((T.card : ℝ) - 1) := by
    have hoff : T.offDiag = S.offDiag.filter (fun q => a ∈ E q.1 ∩ E q.2) := by
      ext ⟨u, w⟩
      simp only [T, Finset.mem_offDiag, Finset.mem_filter, Set.mem_inter_iff]
      tauto
    rw [← Finset.sum_filter, ← hoff, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  rw [h1, h2]
  rcases T.eq_empty_or_nonempty with hTe | ⟨u₀, hu₀⟩
  · have hno : a ∉ ⋃ u ∈ S, E u := fun h => by
      obtain ⟨u, huS, huE⟩ := Set.mem_iUnion₂.1 h
      exact Finset.notMem_empty u (hTe ▸ Finset.mem_filter.2 ⟨huS, huE⟩)
    simp [hTe, hno]
  · obtain ⟨huS, huE⟩ := Finset.mem_filter.1 hu₀
    rw [ite_eq_left (Set.mem_iUnion₂.2 ⟨u₀, huS, huE⟩)]
    cast_nlinarith [Finset.card_pos.2 ⟨u₀, hu₀⟩, sq_nonneg ((T.card : ℝ) - 1)]

omit [Fintype V] [DecidableEq V] in
private theorem exists_subset_sum_mem_Icc {N : Finset V} {wt : V → ℝ}
    (h0 : ∀ w ∈ N, 0 ≤ wt w) (h6 : ∀ w ∈ N, wt w ≤ 1 / 6)
    (hsum : 1 / 6 ≤ ∑ w ∈ N, wt w) :
    ∃ S ⊆ N, 1 / 6 ≤ ∑ u ∈ S, wt u ∧ ∑ u ∈ S, wt u ≤ 1 / 3 := by
  classical
  induction N using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    linarith
  | insert a N' ha ih =>
    rw [Finset.sum_insert ha] at hsum
    by_cases hN' : 1 / 6 ≤ ∑ w ∈ N', wt w
    · obtain ⟨S, hSN', hlow, hhigh⟩ := ih
        (fun w hw => h0 w (Finset.mem_insert_of_mem hw))
        (fun w hw => h6 w (Finset.mem_insert_of_mem hw)) hN'
      exact ⟨S, hSN'.trans (Finset.subset_insert a N'), hlow, hhigh⟩
    · refine ⟨insert a N', Subset.rfl, ?_, ?_⟩
      · rw [Finset.sum_insert ha]
        exact hsum
      · rw [Finset.sum_insert ha]
        have ha6 := h6 a (Finset.mem_insert_self a N')
        linarith

/-- A vertex `v` is **good** in state `s` ([Wattenhofer][Wattenhofer2016], §7.2, Lemma 7.8) if
`∑_{w ∈ N_H(v)} 1 / (2 d_H(w)) ≥ 1 / 6`. -/
@[expose] def isGoodVertex (s : LubyMIS.State V) (v : V) : Prop :=
  let H := LubyMIS.liveGraph G s.live
  (1 / 6 : ℝ) ≤ ∑ w ∈ H.neighborFinset v, (1 : ℝ) / (2 * H.degree w)

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after Lemma 7.8 of
[Wattenhofer][Wattenhofer2016], §7.2, pp. 74–75, presenting [Luby][Luby1986]): every good vertex `v`
is removed from the live set (`v ∉ (coinStep G s uid m).live`) in one phase with probability at
least `1 / 36`. -/
theorem one_div_36_le_prob_removed_of_isGoodVertex {s : LubyMIS.State V} {uid : V → ℕ} {v : V}
    (hgood : isGoodVertex G s v) :
    (1 / 36 : ℝ) ≤
      ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
        {m | v ∉ (coinStep G s uid m).live}).toReal := by
  let H := LubyMIS.liveGraph G s.live
  let p : V → _root_.PMF Bool := fun u =>
    ProbComp.eval (ProbComp.bernoulliRat (markProb G s u))
  -- Any neighbor `w ∈ H.neighborFinset v` is live and has `1 ≤ H.degree w`.
  have hnbr_live_deg : ∀ w ∈ H.neighborFinset v, w ∈ s.live ∧ 1 ≤ H.degree w := by
    intro w hw
    have hadj := (H.mem_neighborFinset v w).1 hw
    exact ⟨hadj.2.2, (H.degree_pos_iff_exists_adj w).2 ⟨v, hadj.symm⟩⟩
  -- Split on whether some live neighbor `w` has `H.degree w ≤ 2`.
  by_cases hlow_deg : ∃ w ∈ H.neighborFinset v, H.degree w ≤ 2
  · obtain ⟨w, hw_nbr, hdw2⟩ := hlow_deg
    obtain ⟨hw_live, hdw1⟩ := hnbr_live_deg w hw_nbr
    have hadj_vw : G.Adj v w := ((H.mem_neighborFinset v w).1 hw_nbr).1
    have hjoin_w := one_div_four_deg_le_prob_coinJoiners G (uid := uid) hw_live hdw1
    have hmono :
        ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
          {m | w ∈ coinJoiners G s uid m}).toReal ≤
          ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
            {m | v ∉ (coinStep G s uid m).live}).toReal :=
      PMF.toOuterMeasure_toReal_mono _ fun m hm hvl =>
        ((mem_coinStep_live G).1 hvl).2.2 w hm hadj_vw.symm
    have h18 : (1 / 8 : ℝ) ≤ (1 : ℝ) / (4 * H.degree w) :=
      one_div_le_one_div_of_le (by positivity) (by cast_linarith [hdw2])
    dsimp only [H] at h18
    linarith
  · push Not at hlow_deg
    let wt : V → ℝ := fun w => (1 : ℝ) / (2 * H.degree w)
    have hwt0 : ∀ w ∈ H.neighborFinset v, 0 ≤ wt w := fun w _ => by
      dsimp only [wt]; positivity
    have hwt6 : ∀ w ∈ H.neighborFinset v, wt w ≤ 1 / 6 := by
      intro w hw
      have hd3 : 3 ≤ H.degree w := hlow_deg w hw
      dsimp only [wt]
      exact one_div_le_one_div_of_le (by norm_num) (by cast_linarith [hd3])
    obtain ⟨S, hSN, hS_low, hS_high⟩ := exists_subset_sum_mem_Icc hwt0 hwt6 hgood
    let E : V → Set (V → Bool) := fun u => {m | u ∈ coinJoiners G s uid m}
    have hbonf := bonferroni_toReal (ProbComp.eval (sampleMarks G s)) S E
    have hsub_rem :
        ((ProbComp.eval (sampleMarks G s)).toOuterMeasure (⋃ u ∈ S, E u)).toReal ≤
          ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
            {m | v ∉ (coinStep G s uid m).live}).toReal :=
      PMF.toOuterMeasure_toReal_mono _ fun m hm hvl => by
        obtain ⟨u, huS, huJ⟩ := Set.mem_iUnion₂.1 hm
        exact ((mem_coinStep_live G).1 hvl).2.2 u huJ
          ((H.mem_neighborFinset v u).1 (hSN huS)).1.symm
    have hlin : (1 / 2 : ℝ) * ∑ u ∈ S, wt u ≤
        ∑ u ∈ S, ((ProbComp.eval (sampleMarks G s)).toOuterMeasure (E u)).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      obtain ⟨hul, hud⟩ := hnbr_live_deg u (hSN hu)
      have h4 := one_div_four_deg_le_prob_coinJoiners G (uid := uid) hul hud
      have hhalf :
          (1 / 2 : ℝ) * wt u = (1 : ℝ) / (4 * (LubyMIS.liveGraph G s.live).degree u) := by
        dsimp only [wt, H]; ring
      dsimp only [E]
      linarith
    have hquad :
        (∑ q ∈ S.offDiag,
          ((ProbComp.eval (sampleMarks G s)).toOuterMeasure (E q.1 ∩ E q.2)).toReal) ≤
          (∑ u ∈ S, wt u) ^ 2 := by
      have hwt_mark : ∀ u ∈ S, (p u true).toReal = wt u := fun u hu =>
        have ⟨hul, hud⟩ := hnbr_live_deg u (hSN hu)
        toReal_eval_markCoin_true_of_degree_ne_zero G hul (Nat.one_le_iff_ne_zero.1 hud)
      have hpair : ∀ q ∈ S.offDiag,
          ((ProbComp.eval (sampleMarks G s)).toOuterMeasure (E q.1 ∩ E q.2)).toReal ≤
            wt q.1 * wt q.2 := by
        rintro ⟨u, w⟩ hq
        obtain ⟨huS, hwS, huw⟩ := Finset.mem_offDiag.1 hq
        dsimp only at huS hwS huw ⊢
        have hmono_mark :
            ((ProbComp.eval (sampleMarks G s)).toOuterMeasure (E u ∩ E w)).toReal ≤
              ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
                ({m | m u = true} ∩ {m | m w = true})).toReal :=
          PMF.toOuterMeasure_toReal_mono _ fun m ⟨hmu, hmw⟩ =>
            ⟨((mem_coinJoiners G).1 hmu).2.1, ((mem_coinJoiners G).1 hmw).2.1⟩
        refine hmono_mark.trans_eq ?_
        rw [eval_sampleMarks,
          PMF.toOuterMeasure_pi_eq_inter p (Set.notMem_singleton_iff.2 huw)
            (E := {m | m w = true}) (fun _ _ h => propext <| by simp [h w rfl]),
          PMF.toOuterMeasure_pi_eq, ENNReal.toReal_mul, hwt_mark u huS, hwt_mark w hwS]
      calc (∑ q ∈ S.offDiag,
              ((ProbComp.eval (sampleMarks G s)).toOuterMeasure (E q.1 ∩ E q.2)).toReal)
          ≤ ∑ q ∈ S.offDiag, wt q.1 * wt q.2 := Finset.sum_le_sum hpair
        _ ≤ ∑ q ∈ S ×ˢ S, wt q.1 * wt q.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun q hq => Finset.mem_product.2 ⟨(Finset.mem_offDiag.1 hq).1,
                (Finset.mem_offDiag.1 hq).2.1⟩)
              fun q hq _ => mul_nonneg (hwt0 q.1 (hSN (Finset.mem_product.1 hq).1))
                (hwt0 q.2 (hSN (Finset.mem_product.1 hq).2))
        _ = (∑ u ∈ S, wt u) ^ 2 := by
            simp only [Finset.sum_product, sq, Finset.sum_mul, ← Finset.mul_sum]
    have halg : (1 / 36 : ℝ) ≤ (1 / 2 : ℝ) * (∑ u ∈ S, wt u) - (∑ u ∈ S, wt u) ^ 2 := by
      nlinarith
    linarith

/-- Directed in-neighbors of `v` under the orientation toward higher `(d_H, uid)` priority. -/
private def inNbrs (s : LubyMIS.State V) (uid : V → ℕ) (L : Finset V) (v : V) : Finset V :=
  ((LubyMIS.liveGraph G L).neighborFinset v).filter fun w => higherPriority G s uid w v

/-- Directed out-neighbors of `v` under the orientation toward higher `(d_H, uid)` priority. -/
private def outNbrs (s : LubyMIS.State V) (uid : V → ℕ) (L : Finset V) (v : V) : Finset V :=
  ((LubyMIS.liveGraph G L).neighborFinset v).filter fun w => higherPriority G s uid v w

private theorem card_inNbrs_add_outNbrs (s : LubyMIS.State V) {uid : V → ℕ}
    (huid : Function.Injective uid) (L : Finset V) (v : V) :
    (inNbrs G s uid L v).card + (outNbrs G s uid L v).card =
      (LubyMIS.liveGraph G L).degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (inNbrs G s uid L v) (outNbrs G s uid L v) := by
    refine Finset.disjoint_left.2 fun w hwin hwout => ?_
    exact higherPriority_asymm G (Finset.mem_filter.1 hwin).2 (Finset.mem_filter.1 hwout).2
  have hunion : inNbrs G s uid L v ∪ outNbrs G s uid L v =
      (LubyMIS.liveGraph G L).neighborFinset v := by
    ext w
    simp only [inNbrs, outNbrs, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hnbr => ?_⟩
    have hadj := ((LubyMIS.liveGraph G L).mem_neighborFinset v w).1 hnbr
    have hne : w ≠ v := fun h => (LubyMIS.liveGraph G L).loopless.irrefl v (h ▸ hadj)
    rcases higherPriority_total G huid hne with hp | hp
    · exact Or.inl ⟨hnbr, hp⟩
    · exact Or.inr ⟨hnbr, hp⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem sum_card_outNbrs_eq_sum_card_inNbrs (s : LubyMIS.State V) (uid : V → ℕ)
    (L : Finset V) :
    (∑ v : V, (outNbrs G s uid L v).card) = ∑ v : V, (inNbrs G s uid L v).card := by
  have hout : ∀ u : V, (outNbrs G s uid L u).card =
      ∑ w : V, if (LubyMIS.liveGraph G L).Adj u w ∧ higherPriority G s uid u w then 1 else 0 := by
    intro u
    rw [Finset.sum_boole, Nat.cast_id]
    refine congrArg Finset.card ?_
    ext w
    simp [outNbrs, SimpleGraph.mem_neighborFinset]
  have hin : ∀ v : V, (inNbrs G s uid L v).card =
      ∑ u : V, if (LubyMIS.liveGraph G L).Adj v u ∧ higherPriority G s uid u v then 1 else 0 := by
    intro v
    rw [Finset.sum_boole, Nat.cast_id]
    refine congrArg Finset.card ?_
    ext u
    simp [inNbrs, SimpleGraph.mem_neighborFinset]
  simp_rw [hout, hin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [(LubyMIS.liveGraph G L).adj_comm u v]

private theorem sum_card_inNbrs_eq_liveEdges (s : LubyMIS.State V) {uid : V → ℕ}
    (huid : Function.Injective uid) (t : LubyMIS.State V) :
    (∑ v : V, (inNbrs G s uid t.live v).card) = LubyMIS.liveEdges G t := by
  have h2 : 2 * ∑ v : V, (inNbrs G s uid t.live v).card = 2 * LubyMIS.liveEdges G t := by
    calc 2 * ∑ v : V, (inNbrs G s uid t.live v).card
        = (∑ v : V, (inNbrs G s uid t.live v).card) +
            ∑ v : V, (outNbrs G s uid t.live v).card := by
          rw [sum_card_outNbrs_eq_sum_card_inNbrs, two_mul]
      _ = ∑ v : V, ((inNbrs G s uid t.live v).card + (outNbrs G s uid t.live v).card) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ v : V, (LubyMIS.liveGraph G t.live).degree v :=
          Finset.sum_congr rfl fun v _ => card_inNbrs_add_outNbrs G s huid t.live v
      _ = 2 * LubyMIS.liveEdges G t := by
          rw [LubyMIS.liveEdges, SimpleGraph.sum_degrees_eq_twice_card_edges]
  omega

/-- Helper step towards `#7505` and `#3270` (after Lemma 7.10 of [Wattenhofer][Wattenhofer2016],
§7.2, p. 75): every vertex `v` that is not good has `2 * indeg(v) ≤ outdeg(v)`. -/
private theorem two_mul_inNbrs_le_outNbrs_of_not_good {s : LubyMIS.State V} {uid : V → ℕ}
    (huid : Function.Injective uid) {v : V} (hbad : ¬ isGoodVertex G s v) :
    2 * (inNbrs G s uid s.live v).card ≤ (outNbrs G s uid s.live v).card := by
  let H := LubyMIS.liveGraph G s.live
  have hpart : (inNbrs G s uid s.live v).card + (outNbrs G s uid s.live v).card = H.degree v :=
    card_inNbrs_add_outNbrs G s huid s.live v
  suffices h3 : 3 * (inNbrs G s uid s.live v).card ≤ H.degree v by omega
  rcases Nat.eq_zero_or_pos (H.degree v) with hd0 | hd_pos
  · omega
  · by_contra hgt
    push Not at hgt
    apply hbad
    unfold isGoodVertex
    have hterm : ∀ w ∈ inNbrs G s uid s.live v,
        (1 : ℝ) / (2 * H.degree v) ≤ (1 : ℝ) / (2 * H.degree w) := by
      intro w hw
      obtain ⟨hnbr, hprio⟩ := Finset.mem_filter.1 hw
      exact one_div_two_mul_le_of_le ((H.degree_pos_iff_exists_adj w).2
        ⟨v, ((H.mem_neighborFinset v w).1 hnbr).symm⟩) (degree_le_of_higherPriority G hprio)
    have hsub : inNbrs G s uid s.live v ⊆ H.neighborFinset v := Finset.filter_subset _ _
    have hsum_ge :
        ((inNbrs G s uid s.live v).card : ℝ) * ((1 : ℝ) / (2 * H.degree v)) ≤
          ∑ w ∈ H.neighborFinset v, (1 : ℝ) / (2 * H.degree w) := by
      calc ((inNbrs G s uid s.live v).card : ℝ) * ((1 : ℝ) / (2 * H.degree v))
          = ∑ _w ∈ inNbrs G s uid s.live v, (1 : ℝ) / (2 * H.degree v) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ inNbrs G s uid s.live v, (1 : ℝ) / (2 * H.degree w) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ w ∈ H.neighborFinset v, (1 : ℝ) / (2 * H.degree w) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h16 : (1 / 6 : ℝ) ≤
        ((inNbrs G s uid s.live v).card : ℝ) * ((1 : ℝ) / (2 * H.degree v)) := by
      rw [mul_one_div, le_div_iff₀ (by cast_linarith [hd_pos])]
      cast_linarith [hgt]
    dsimp only [H] at hsum_ge h16
    linarith

/-- Helper step towards `#7505` and `#3270` (after Lemma 7.9 of [Wattenhofer][Wattenhofer2016],
§7.2, p. 75, and Lemma 4.4 of [Alon, Babai and Itai][AlonBabaiItai1986], p. 572): at least half of
all live edges are directed into good vertices. -/
private theorem liveEdges_le_two_mul_sum_good_inNbrs {s : LubyMIS.State V} {uid : V → ℕ}
    (huid : Function.Injective uid) :
    open scoped Classical in
    LubyMIS.liveEdges G s ≤
      2 * ∑ v ∈ univ.filter (isGoodVertex G s), (inNbrs G s uid s.live v).card := by
  classical
  set goodSet := univ.filter (isGoodVertex G s)
  set badSet := univ.filter (fun v => ¬ isGoodVertex G s v)
  have hsplit : (∑ v : V, (inNbrs G s uid s.live v).card) =
      (∑ v ∈ goodSet, (inNbrs G s uid s.live v).card) +
        ∑ v ∈ badSet, (inNbrs G s uid s.live v).card := by
    simpa only [goodSet, badSet] using
      (Finset.sum_filter_add_sum_filter_not univ (isGoodVertex G s)
        (fun v => (inNbrs G s uid s.live v).card)).symm
  have hbad_le : 2 * ∑ v ∈ badSet, (inNbrs G s uid s.live v).card ≤ LubyMIS.liveEdges G s := by
    calc 2 * ∑ v ∈ badSet, (inNbrs G s uid s.live v).card
        = ∑ v ∈ badSet, 2 * (inNbrs G s uid s.live v).card := Finset.mul_sum _ _ _
      _ ≤ ∑ v ∈ badSet, (outNbrs G s uid s.live v).card :=
          Finset.sum_le_sum fun v hv =>
            two_mul_inNbrs_le_outNbrs_of_not_good G huid (Finset.mem_filter.1 hv).2
      _ ≤ ∑ v : V, (outNbrs G s uid s.live v).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = LubyMIS.liveEdges G s := by
          rw [sum_card_outNbrs_eq_sum_card_inNbrs, sum_card_inNbrs_eq_liveEdges G s huid s]
  have htot := sum_card_inNbrs_eq_liveEdges G s huid s
  omega

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after Theorem 7.11 of
[Wattenhofer][Wattenhofer2016], §7.2, pp. 75–76, presenting [Luby][Luby1986]): one phase of
degree-weighted coin-flip Luby with injective identifier tie-breaking leaves at most `71 / 72` of
the live edges in expectation (`72 · E[liveEdges'] ≤ 71 · liveEdges`). -/
theorem seventyTwo_mul_expect_liveEdges_coinPhase_le {uid : V → ℕ}
    (huid : Function.Injective uid) (s : LubyMIS.State V) :
    72 * ∑' t, ProbComp.eval (coinPhase G uid s) t * (LubyMIS.liveEdges G t : ℝ≥0∞) ≤
      71 * (LubyMIS.liveEdges G s : ℝ≥0∞) := by
  classical
  -- Prove the contraction in `ℝ` first, then convert to `ℝ≥0∞`.
  have hreal :
      (∑ m : V → Bool,
        (ProbComp.eval (sampleMarks G s) m).toReal *
          (LubyMIS.liveEdges G (coinStep G s uid m) : ℝ)) ≤
        (71 / 72 : ℝ) * LubyMIS.liveEdges G s := by
    -- Express `liveEdges (coinStep ...)` via `inNbrs` and bound vertex-by-vertex.
    have hpt : ∀ m : V → Bool,
        (LubyMIS.liveEdges G (coinStep G s uid m) : ℝ) ≤
          ∑ v : V, if v ∈ (coinStep G s uid m).live then
            ((inNbrs G s uid s.live v).card : ℝ) else 0 := by
      intro m
      rw [← sum_card_inNbrs_eq_liveEdges G s huid (coinStep G s uid m), Nat.cast_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have hsub := coinStep_live_subset G s uid m
      split_ifs with hvl
      · refine Nat.cast_le.2 (Finset.card_le_card fun w hw => ?_)
        simp only [inNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
          LubyMIS.liveGraph_adj] at hw ⊢
        exact ⟨⟨hw.1.1, hsub hw.1.2.1, hsub hw.1.2.2⟩, hw.2⟩
      · refine (Nat.cast_eq_zero.2 (Finset.card_eq_zero.2
          (Finset.eq_empty_of_forall_notMem fun w hw => hvl ?_))).le
        exact (((LubyMIS.liveGraph G _).mem_neighborFinset v w).1 (Finset.mem_filter.1 hw).1).2.1
    have hstep1 :
        (∑ m : V → Bool,
          (ProbComp.eval (sampleMarks G s) m).toReal *
            (LubyMIS.liveEdges G (coinStep G s uid m) : ℝ)) ≤
          ∑ v : V, ((inNbrs G s uid s.live v).card : ℝ) *
            ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
              {m | v ∈ (coinStep G s uid m).live}).toReal := by
      calc _ ≤ ∑ m : V → Bool, (ProbComp.eval (sampleMarks G s) m).toReal *
                ∑ v : V, if v ∈ (coinStep G s uid m).live then
                  ((inNbrs G s uid s.live v).card : ℝ) else 0 :=
            Finset.sum_le_sum fun m _ =>
              mul_le_mul_of_nonneg_left (hpt m) ENNReal.toReal_nonneg
        _ = ∑ v : V, ((inNbrs G s uid s.live v).card : ℝ) *
              ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
                {m | v ∈ (coinStep G s uid m).live}).toReal := by
            have hite (v : V) (m : V → Bool) :
                (if v ∈ (coinStep G s uid m).live then
                  ((inNbrs G s uid s.live v).card : ℝ) else 0) =
                  ((inNbrs G s uid s.live v).card : ℝ) *
                    if v ∈ (coinStep G s uid m).live then (1 : ℝ) else 0 := by
              split_ifs <;> ring
            sum_ring [hite, PMF.toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq]
    refine hstep1.trans ?_
    -- Split `V` into `goodSet` (survival `≤ 35 / 36`) and `badSet` (survival `≤ 1`).
    set goodSet := univ.filter (isGoodVertex G s)
    set badSet := univ.filter (fun v => ¬ isGoodVertex G s v)
    have hsplit_exp :
        (∑ v : V, ((inNbrs G s uid s.live v).card : ℝ) *
          ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
            {m | v ∈ (coinStep G s uid m).live}).toReal) =
        (∑ v ∈ goodSet, ((inNbrs G s uid s.live v).card : ℝ) *
          ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
            {m | v ∈ (coinStep G s uid m).live}).toReal) +
        (∑ v ∈ badSet, ((inNbrs G s uid s.live v).card : ℝ) *
          ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
            {m | v ∈ (coinStep G s uid m).live}).toReal) := by
      simpa only [goodSet, badSet] using
        (Finset.sum_filter_add_sum_filter_not univ (isGoodVertex G s) _).symm
    have hgood_bound :
        (∑ v ∈ goodSet, ((inNbrs G s uid s.live v).card : ℝ) *
          ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
            {m | v ∈ (coinStep G s uid m).live}).toReal) ≤
          (35 / 36 : ℝ) * ∑ v ∈ goodSet, ((inNbrs G s uid s.live v).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hg : isGoodVertex G s v := (Finset.mem_filter.1 hv).2
      have hrem := one_div_36_le_prob_removed_of_isGoodVertex G (uid := uid) hg
      have hcomp := PMF.toOuterMeasure_toReal_add_compl
        (ProbComp.eval (sampleMarks G s)) {m | v ∈ (coinStep G s uid m).live}
      rw [Set.compl_ofPred] at hcomp
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hbad_bound :
        (∑ v ∈ badSet, ((inNbrs G s uid s.live v).card : ℝ) *
          ((ProbComp.eval (sampleMarks G s)).toOuterMeasure
            {m | v ∈ (coinStep G s uid m).live}).toReal) ≤
          ∑ v ∈ badSet, ((inNbrs G s uid s.live v).card : ℝ) := by
      exact Finset.sum_le_sum fun v _ =>
        mul_le_of_le_one_right (Nat.cast_nonneg _) (PMF.toOuterMeasure_toReal_le_one _ _)
    have htot_split :
        (∑ v ∈ goodSet, ((inNbrs G s uid s.live v).card : ℝ)) +
          ∑ v ∈ badSet, ((inNbrs G s uid s.live v).card : ℝ) = LubyMIS.liveEdges G s := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add]
      have h := Finset.sum_filter_add_sum_filter_not univ (isGoodVertex G s)
        (fun v => (inNbrs G s uid s.live v).card)
      simpa only [goodSet, badSet, sum_card_inNbrs_eq_liveEdges G s huid s] using
        congrArg (Nat.cast (R := ℝ)) h
    cast_linarith [liveEdges_le_two_mul_sum_good_inNbrs G (s := s) huid]
  -- Transfer the finite expectation inequality from `ℝ` to `ℝ≥0∞`.
  rw [eval_coinPhase, PMF.tsum_map_mul, tsum_fintype]
  ennreal_to_real
  linarith

/-! #### Multi-phase geometric contraction and `O(log n)`-phase w.h.p. `MIS` convergence -/

theorem coinRun_zero (uid : V → ℕ) :
    coinRun G uid 0 = pure (LubyMIS.init : LubyMIS.State V) := by
  simp only [coinRun, OracleComp.iterate_zero]

theorem coinRun_succ (uid : V → ℕ) (k : ℕ) :
    coinRun G uid (k + 1) = coinRun G uid k >>= coinPhase G uid := by
  simp only [coinRun, OracleComp.iterate_succ]

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after Theorem 7.11 of
[Wattenhofer][Wattenhofer2016], §7.2, pp. 75–76, presenting [Luby][Luby1986]): after `k` phases of
`coinRun`, `(72 ^ k) · E[liveEdges_k] ≤ (71 ^ k) · |E(G)|`. -/
theorem seventyTwo_pow_mul_expect_liveEdges_coinRun_le {uid : V → ℕ}
    (huid : Function.Injective uid) (k : ℕ) :
    (72 : ℝ≥0∞) ^ k * ∑' t, ProbComp.eval (coinRun G uid k) t * (LubyMIS.liveEdges G t : ℝ≥0∞) ≤
      (71 : ℝ≥0∞) ^ k * G.edgeFinset.card := by
  simpa only [coinRun, ProbComp.expect, LubyMIS.liveEdges_init] using
    ProbComp.pow_mul_expect_iterate_le (coinPhase G uid) LubyMIS.init
      (fun t => (LubyMIS.liveEdges G t : ℝ≥0∞))
      (seventyTwo_mul_expect_liveEdges_coinPhase_le G huid) k

/-- When no live edges remain (`liveEdges G s = 0`), every live vertex has live degree `0`, marks
itself with probability `1` on every outcome in the support of `sampleMarks G s`, joins
`coinJoiners`, and leaves `(coinStep G s uid m).live = ∅`. -/
private theorem live_coinStep_eq_empty_of_liveEdges_eq_zero {s : LubyMIS.State V}
    (h0 : LubyMIS.liveEdges G s = 0) (uid : V → ℕ) {m : V → Bool}
    (hm : m ∈ (ProbComp.eval (sampleMarks G s)).support) :
    (coinStep G s uid m).live = ∅ := by
  have hedge_empty : (LubyMIS.liveGraph G s.live).edgeFinset = ∅ :=
    Finset.card_eq_zero.1 h0
  have hno_adj : ∀ u ∈ s.live, ∀ w ∈ s.live, ¬ G.Adj u w := fun u hu w hw hadj => by
    have hmem : s(u, w) ∈ (LubyMIS.liveGraph G s.live).edgeFinset :=
      (SimpleGraph.mem_edgeFinset).2 ⟨hadj, hu, hw⟩
    simp [hedge_empty] at hmem
  have hdeg0 : ∀ v ∈ s.live, (LubyMIS.liveGraph G s.live).degree v = 0 := fun v hv =>
    Nat.eq_zero_of_not_pos fun hpos =>
      have ⟨w, hadj⟩ := ((LubyMIS.liveGraph G s.live).degree_pos_iff_exists_adj v).1 hpos
      hno_adj v hv w hadj.2.2 hadj.1
  have hmv_true : ∀ v ∈ s.live, m v = true := by
    intro v hv
    rw [eval_sampleMarks] at hm
    have hv_supp := (PMF.mem_support_pi_iff _ _).1 hm v
    have hprob1 : markProb G s v = 1 := by simp [markProb, hv, hdeg0 v hv]
    rwa [hprob1, ProbComp.eval_bernoulliRat_of_one_le le_rfl,
      _root_.PMF.mem_support_pure_iff] at hv_supp
  refine Finset.eq_empty_iff_forall_notMem.2 fun v hv => ?_
  obtain ⟨hL, hnotJ, -⟩ := (mem_coinStep_live G).1 hv
  exact hnotJ ((mem_coinJoiners G).2
    ⟨hL, hmv_true v hL, fun w hw hadj _ => absurd hadj (hno_adj v hL w hw)⟩)

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after Theorem 7.11 of
[Wattenhofer][Wattenhofer2016], §7.2, pp. 75–76, presenting [Luby][Luby1986]): after `k + 1` phases
of `coinRun`, some vertex remains live with probability at most `(71 / 72) ^ k · |E(G)|`. -/
theorem seventyTwo_pow_mul_toOuterMeasure_live_nonempty_coinRun_le {uid : V → ℕ}
    (huid : Function.Injective uid) (k : ℕ) :
    (72 : ℝ≥0∞) ^ k *
        (ProbComp.eval (coinRun G uid (k + 1))).toOuterMeasure {s | s.live.Nonempty} ≤
      (71 : ℝ≥0∞) ^ k * G.edgeFinset.card := by
  rw [coinRun_succ, ProbComp.eval_bind]
  refine (mul_le_mul_right (PMF.toOuterMeasure_bind_le_tsum_nat _ _ _ (LubyMIS.liveEdges G)
    fun a _ h0 b hb => ?_) _).trans (seventyTwo_pow_mul_expect_liveEdges_coinRun_le G huid k)
  supp_cases hb [eval_coinPhase] with ⟨m, hm, rfl⟩
  simp [live_coinStep_eq_empty_of_liveEdges_eq_zero G h0 uid hm]

private theorem two_mul_71_pow_50_le_72_pow_50 : 2 * 71 ^ 50 ≤ 72 ^ 50 := by decide

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after Theorem 7.11 of
[Wattenhofer][Wattenhofer2016], §7.2, pp. 75–76, presenting [Luby][Luby1986]): since
`2 · 71 ^ 50 ≤ 72 ^ 50`, every `50` phases at least halve the expected live edges; on a nonempty
graph with injective `uid`, after `50 * (c + 2) * ⌈log₂ |V|⌉ + 1` phases, `coinLubyMIS` fails to
output a maximal independent set with probability at most `|V| ^ (-c)`. -/
-- Nonemptiness excludes the vacuous `V = Empty` (`0⁻¹ = ⊤`) case; the `ℝ≥0∞` bound holds
-- algebraically without it.
@[nolint unusedArguments]
theorem toOuterMeasure_not_maximal_coinLubyMIS_le_inv_pow [Nonempty V] {uid : V → ℕ}
    (huid : Function.Injective uid) (c : ℕ) :
    (ProbComp.eval
        (coinLubyMIS G uid (50 * (c + 2) * Nat.clog 2 (Fintype.card V) + 1))).toOuterMeasure
        {S | ¬ Maximal G.IsIndepSet (S : Set V)} ≤ ((Fintype.card V : ℝ≥0∞) ^ c)⁻¹ := by
  rw [coinLubyMIS]
  exact toOuterMeasure_not_maximal_le_inv_pow_of_geometric G (run := coinRun G uid)
    (by decide) two_mul_71_pow_50_le_72_pow_50
    (fun hs => invariant_of_mem_support_coinRun G huid hs)
    (seventyTwo_pow_mul_toOuterMeasure_live_nonempty_coinRun_le G huid) c

/-- Step towards `#7505` and `#3270` (not the cited endpoint, after Theorem 7.11 of
[Wattenhofer][Wattenhofer2016], §7.2, pp. 75–76, presenting [Luby][Luby1986]): on a nonempty graph
with injective `uid`, after `50 * (c + 2) * ⌈log₂ |V|⌉ + 1` synchronous `3`-round `LOCAL` phases
(`3 * (50 * (c + 2) * ⌈log₂ |V|⌉ + 1)` communication rounds), `localCoinLubyMIS` fails to output a
maximal independent set with probability at most `|V| ^ (-c)`. -/
theorem toOuterMeasure_not_maximal_localCoinLubyMIS_le_inv_pow [Nonempty V] {uid : V → ℕ}
    (huid : Function.Injective uid) (c : ℕ) :
    (ProbComp.eval
        (localCoinLubyMIS G uid (50 * (c + 2) * Nat.clog 2 (Fintype.card V) + 1))).toOuterMeasure
        {S | ¬ Maximal G.IsIndepSet (S : Set V)} ≤ ((Fintype.card V : ℝ≥0∞) ^ c)⁻¹ := by
  rw [eval_localCoinLubyMIS]
  exact toOuterMeasure_not_maximal_coinLubyMIS_le_inv_pow G huid c

end VariantB

end Cslib.Distributed.LocalGraph
