/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.Exploration
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Online reverse exploration

Draw the root once and query a fresh edge coin at each inspected slot of a visited row.
A failed trial redirects the visit to the current vertex, whose flag is already set.
Rows need not be sorted. Duplicate-free rows ensure that each ordered pair is queried
at most once on each path, so the fixed live graph analysis applies.

## Main definitions

* `rrScanStep` queries one incoming edge and dispatches the next visit.
* `rrVisit` explores one row recursively. `rrDraw` chooses the initial vertex uniformly.

## Main results

* `isCostBounded_rrVisit` rules out repeated queries to any ordered pair.
* `IndependentCascadeModel.evalWith_rrDraw` identifies the resulting law with `rrLaw`.
* `IndependentCascadeModel.evalWith_replicateFin_rrDraw` gives the joint law of repeated draws.
-/

public section

namespace Cslib.GameTheory.Network

open Cslib.Algorithms.Lean Cslib.OracleComp Cslib.Probability

variable {V : Type} [DecidableEq V] (incoming : V → List V)

/-- Query the edge from `v` to `u` and visit `v` on success or `u` on failure.
With `rrVisit`, revisiting the marked vertex `u` leaves the state unchanged. -/
@[expose] def rrScanStep
    (visit : V → DFS.State V → OracleComp (fun _ : V × V => Bool) (DFS.State V))
    (u : V) (s : DFS.State V) (v : V) : OracleComp (fun _ : V × V => Bool) (DFS.State V) := do
  let live ← query (spec := fun _ : V × V => Bool) (v, u)
  visit (if live then v else u) s

/-- Depth-first visit that reads an edge coin only when scanning the corresponding slot.
As in `DFS.visit`, the fuel bounds the depth, while siblings use the same depth budget. -/
@[expose] def rrVisit : ℕ → V → DFS.State V →
    OracleComp (fun _ : V × V => Bool) (DFS.State V)
  | 0, _, s => pure s
  | depth + 1, u, s => do
    if u ∈ s.visited then return s
    let t ← (rrRow incoming u).foldlM (rrScanStep (rrVisit depth) u)
      ⟨insert u s.visited, s.finished⟩
    return ⟨t.visited, u :: t.finished⟩

/-- With answers fixed by a graph, the online program reproduces the visited set
and the finishing order, including on inputs with empty incoming lists. -/
theorem evalPure_rrVisit (H : Digraph V) [DecidableRel H.Adj]
    (depth : ℕ) (u : V) (s : DFS.State V) :
    evalPure (fun e => decide (H.Adj e.1 e.2)) (rrVisit incoming depth u s) =
      DFS.visit (rrAdj incoming H) depth u s := by
  induction depth generalizing u s with
  | zero => rfl
  | succ depth ih =>
    by_cases hu : u ∈ s.visited
    · simp [rrVisit, DFS.visit, hu]
    · simp [rrVisit, rrScanStep, DFS.visit, hu, rrAdj, List.foldl_map, ih]

/- A unit budget is held for the target edge until its row is opened. While that row
is active, the budget is held by its unscanned suffix instead of a recursive child.
The continuation can also spend a reserve for rows higher up the recursion stack. -/
private theorem visit_budget (hn : ∀ v, (incoming v).Nodup) (e : V × V) (depth : ℕ)
    (u : V) (s : DFS.State V) (reserve : ℕ)
    (f : DFS.State V → OracleComp (fun _ : V × V => Bool) (DFS.State V))
    (hf : ∀ t, s.visited ⊆ t.visited →
      IsCostBounded (fun j => if j = e then 1 else 0) (f t)
        ((if e.2 ∈ t.visited then 0 else 1) + reserve)) :
    IsCostBounded (fun j => if j = e then 1 else 0) (rrVisit incoming depth u s >>= f)
      ((if e.2 ∈ s.visited then 0 else 1) + reserve) := by
  induction depth generalizing u s reserve f with
  | zero => simpa [rrVisit] using hf s (Finset.Subset.refl _)
  | succ depth ih =>
    by_cases hu : u ∈ s.visited
    · simpa [rrVisit, hu] using hf s (Finset.Subset.refl _)
    let finish (t : DFS.State V) := f ⟨t.visited, u :: t.finished⟩
    let pending (l : List V) := if e.2 = u ∧ e.1 ∈ l then 1 else 0
    have row (l : List V) (hl : l.Nodup) (t : DFS.State V)
        (ht : insert u s.visited ⊆ t.visited) :
        IsCostBounded (fun j => if j = e then 1 else 0)
          (l.foldlM (rrScanStep (rrVisit incoming depth) u) t >>= finish)
          ((if e.2 ∈ t.visited then 0 else 1) + (pending l + reserve)) := by
      induction l generalizing t with
      | nil =>
        simpa [finish, pending] using
          hf ⟨t.visited, u :: t.finished⟩ ((Finset.subset_insert _ _).trans ht)
      | cons v l il =>
        obtain ⟨hv, hl⟩ := List.nodup_cons.mp hl
        have hsplit : pending (v :: l) = pending l + (if (v, u) = e then 1 else 0) := by
          rcases e with ⟨a, b⟩
          by_cases ha : v = a
          · subst a
            simp [pending, hv, eq_comm]
          · simp [pending, ha, Ne.symm ha]
        simp only [List.foldlM_cons, rrScanStep, bind_assoc, hsplit]
        rw [Nat.add_right_comm (pending l) _ reserve, ← Nat.add_assoc]
        apply IsCostBounded.liftBind
        intro b
        apply ih
        exact fun t' ht' => il hl t' (ht.trans ht')
    have hnd : (rrRow incoming u).Nodup := by
      unfold rrRow
      split
      · simp
      · exact hn u
    simp only [rrVisit, hu, ↓reduceIte, bind_assoc, pure_bind]
    refine (row _ hnd ⟨insert u s.visited, s.finished⟩ (Finset.Subset.refl _)).mono ?_
    by_cases he : e.2 = u
    · simp only [pending, he, hu, Finset.mem_insert_self, true_and, ↓reduceIte]
      split <;> omega
    · simp [pending, he]

/-- No edge key is read twice, even on paths of probability zero. -/
theorem isCostBounded_rrVisit (hn : ∀ v, (incoming v).Nodup) (e : V × V)
    (depth : ℕ) (u : V) (s : DFS.State V) :
    IsCostBounded (fun j => if j = e then 1 else 0) (rrVisit incoming depth u s) 1 := by
  have h := visit_budget incoming hn e depth u s 0 pure (fun t _ => .pure t _)
  rw [bind_pure] at h
  exact h.mono (by split <;> omega)

variable [Fintype V] [Nonempty V]

/-- One reverse sample. The private draw chooses a uniform root and the external
calls are individual incoming-edge trials, including zero-probability padding. -/
@[expose] noncomputable def rrDraw :
    ProbOracleComp (fun _ : V × V => Bool) (Finset V) := do
  let u ← ProbOracleComp.sample (ProbComp.uniform V)
  let s ← liftRight (rrVisit incoming (Fintype.card V) u ⟨∅, []⟩)
  return s.visited

namespace IndependentCascadeModel

variable {G : Digraph V} (IC : IndependentCascadeModel G)

/-- The private uniform draws and independent edge trials for reverse sampling. -/
@[expose] noncomputable def rrHandler :
    (q : ℕ ⊕ (V × V)) → PMF (probOracleSpec (fun _ : V × V => Bool) q) :=
  sumHandler ProbComp.unifOracle IC.edgeTrial

/-- Online DFS from a private uniform root samples the reverse reachability law exactly.
Each row must contain all predecessors without repetitions. Extra candidates have
activation probability zero and do not change the law. -/
theorem evalWith_rrDraw (hadj : ∀ v w, G.Adj w v → w ∈ incoming v)
    (hn : ∀ v, (incoming v).Nodup) :
    evalWith IC.rrHandler (rrDraw incoming) = IC.rrLaw := by
  classical
  simp only [rrDraw, rrHandler, evalWith_bind, ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
    ProbComp.eval_uniform, evalWith_sumHandler_liftRight, evalWith_pure,
    IC.evalWith_edgeTrials _ (fun e => isCostBounded_rrVisit incoming hn e _ _ _), PMF.bind_map,
    Function.comp_def, evalPure_rrVisit]
  rw [PMF.bind_comm, rrLaw]
  refine PMF.bind_congr_on_support _ _ _ fun H hH => ?_
  have hHG : H ≤ G := by
    by_contra hne
    exact (PMF.mem_support_ofRealWeights_iff _ _ |>.mp hH).ne'
      (liveGraphWeight_eq_zero_of_not_le IC hne)
  unfold PMF.map
  congr 1
  funext u
  exact congrArg PMF.pure
    (visited_dfs_rrAdj incoming (H := H) (fun v w hw => hadj v w (hHG hw)) u)

/-- Repeating the online search draws a fresh root and fresh edge replies each time.
The full indexed sample has product law, even when some of the sets coincide. -/
theorem evalWith_replicateFin_rrDraw (hadj : ∀ v w, G.Adj w v → w ∈ incoming v)
    (hn : ∀ v, (incoming v).Nodup) (J : ℕ) :
    evalWith IC.rrHandler (replicateFin J (rrDraw incoming)) =
      PMF.pi (fun _ : Fin J => IC.rrLaw) := by
  simp only [replicateFin_eq_pi, evalWith_pi_eq_piFin, IC.evalWith_rrDraw incoming hadj hn,
    PMF.piFin_eq_pi]

end IndependentCascadeModel

end Cslib.GameTheory.Network
