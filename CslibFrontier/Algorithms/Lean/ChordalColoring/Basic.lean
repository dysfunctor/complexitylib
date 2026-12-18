/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.GreedyColoring
public import CslibFrontier.Algorithms.Lean.LexBFS.Basic

import CslibFrontier.Algorithms.Lean.LexBFS.Chordal

/-!
# Optimal coloring of chordal graphs

`chordalColoring adj vs` greedily colors vertices in LexBFS visiting order. For any finite input
list inducing a chordal graph, keeping the first LexBFS occurrence of each vertex gives a
reversed perfect elimination order with the same greedy coloring, so the coloring is optimal. The
ambient graph may be infinite; Boolean adjacency need agree with it only on input pairs. Colors
start at zero, and empty inputs are allowed.

For finite chordal graphs, we prove `χ = ω`
([Penev2022, Lemma 13.3.9, p. 218]). No running-time bound is proved.

## Main definitions

* `Cslib.Algorithms.Lean.ChordalColoring.chordalColoring`: greedy coloring in LexBFS order.
* `Cslib.Algorithms.Lean.ChordalColoring.coloring`: the proper coloring on the input vertices.

## Main results

* `Cslib.Algorithms.Lean.ChordalColoring.lt_of_coloring`: optimality on a chordal induced subgraph.
* `Cslib.ForMathlib.SimpleGraph.IsChordal.chromaticNumber_eq_cliqueNum`: finite chordal graphs
  satisfy `χ = ω`.

## References

* [I. Penev, *Combinatorics and Graph Theory 1 & 2*][Penev2022], §13.3.3, Lemma 13.3.9 (p. 218).
-/

public section

namespace Cslib.Algorithms.Lean.ChordalColoring

open LexBFS Cslib.ForMathlib.SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Greedy coloring in LexBFS visiting order, with color zero outside `vs`. -/
@[expose] def chordalColoring (adj : V → V → Bool) (vs : List V) : V → ℕ :=
  GreedyColoring.greedy adj (lexBFS adj vs).reverse

variable {G : SimpleGraph V} {adj : V → V → Bool}

private theorem idxOf_getElem_le {l : List V} {m : ℕ} (hm : m < l.length) :
    l.idxOf l[m] ≤ m := by
  by_contra hlt
  simpa using List.not_of_lt_findIdx (p := (· == l[m])) (Nat.lt_of_not_le hlt)

private theorem idxOf_strictMono_dedup_reverse :
    ∀ {l : List V} {i j : ℕ} (hij : i < j) (hj : j < l.dedup.reverse.length),
      l.reverse.idxOf (l.dedup.reverse[i]'(hij.trans hj)) <
        l.reverse.idxOf l.dedup.reverse[j]
  | [], _, _, _, hj => by simp at hj
  | a :: t, i, j, hij, hj => by
    have hmem (k) (hk : k < t.dedup.reverse.length) : t.dedup.reverse[k] ∈ t.reverse :=
      List.mem_reverse.mpr (List.mem_dedup.mp (List.mem_reverse.mp (List.getElem_mem hk)))
    by_cases ha : a ∈ t
    · simp only [List.dedup_cons_of_mem ha] at hj ⊢
      rw [List.reverse_cons, List.idxOf_append_of_mem (hmem i (by omega)),
        List.idxOf_append_of_mem (hmem j hj)]
      exact idxOf_strictMono_dedup_reverse hij hj
    · simp only [List.dedup_cons_of_notMem ha, List.reverse_cons,
        List.length_append, List.length_singleton] at hj ⊢
      by_cases hjt : j < t.dedup.reverse.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hjt,
          List.idxOf_append_of_mem (hmem i (by omega)), List.idxOf_append_of_mem (hmem j hjt)]
        exact idxOf_strictMono_dedup_reverse hij hjt
      · obtain rfl : j = t.dedup.reverse.length := by omega
        rw [List.getElem_append_left hij, List.getElem_append_right le_rfl,
          List.idxOf_append_of_mem (hmem i hij)]
        simp only [Nat.sub_self, List.getElem_cons_zero,
          List.idxOf_append_of_notMem (show a ∉ t.reverse by simpa using ha), List.idxOf_cons_self]
        exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hmem i hij)) (Nat.le_add_right _ _)

private theorem fourPoint_dedup_reverse {σ : List V} (hσ : HasLexBFSFourPointProperty G σ) :
    HasLexBFSFourPointProperty G σ.reverse.dedup.reverse := by
  set τ := σ.reverse.dedup.reverse
  have hmem (x : V) : x ∈ τ ↔ x ∈ σ := by simp [τ]
  have hmono {a b} (hab : a < b) (hb : b < τ.length) :
      σ.idxOf (τ[a]'(hab.trans hb)) < σ.idxOf τ[b] := by
    simpa [τ] using idxOf_strictMono_dedup_reverse (l := σ.reverse) hab hb
  intro i j k hk hij hjk hik hij'
  have hlt_σ {m} (hm : m < τ.length) : σ.idxOf τ[m] < σ.length :=
    List.idxOf_lt_length_of_mem ((hmem _).mp (List.getElem_mem hm))
  have hi' := hlt_σ (hij.trans (hjk.trans hk))
  have hk' := hlt_σ hk
  obtain ⟨l', hl'i, hl'j, hl'k⟩ := hσ _ _ _ hk' (hmono hij (hjk.trans hk)) (hmono hjk hk)
    (by simpa [List.getElem_idxOf] using hik) (by simpa [List.getElem_idxOf] using hij')
  set l := τ.idxOf (σ[l']'(hl'i.trans hi'))
  have hl : l < τ.length := List.idxOf_lt_length_of_mem ((hmem _).mpr (List.getElem_mem _))
  have hget_τ : τ[l]'hl = σ[l']'(hl'i.trans hi') := List.getElem_idxOf _
  have hli : l < i := by
    by_contra hge
    have hle : σ.idxOf τ[i] ≤ σ.idxOf (σ[l']'(hl'i.trans hi')) := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hlt
      · simp only [← hget_τ, heq, le_refl]
      · exact le_of_lt (by simpa [hget_τ] using hmono hlt hl)
    exact absurd (hle.trans (idxOf_getElem_le (hl'i.trans hi'))) (not_le_of_gt hl'i)
  exact ⟨l, hli, by simpa [hget_τ, List.getElem_idxOf] using hl'j,
    by simpa [hget_τ, List.getElem_idxOf] using hl'k⟩

/-- A proper coloring of the listed vertices, without distinctness or chordality assumptions. -/
@[expose] def coloring (vs : List V)
    (hadj : ∀ u ∈ vs, ∀ v ∈ vs, adj u v = true ↔ G.Adj u v) :
    (G.induce {v | v ∈ vs}).Coloring ℕ :=
  SimpleGraph.Coloring.mk (fun v => chordalColoring adj vs v) fun {u v} huv =>
    (GreedyColoring.coloring (lexBFS adj vs).reverse
      (fun x hx y hy => hadj x (mem_lexBFS.mp (List.mem_reverse.mp hx))
        y (mem_lexBFS.mp (List.mem_reverse.mp hy)))).valid
      (v := ⟨u, List.mem_reverse.mpr (mem_lexBFS.mpr u.property)⟩)
      (w := ⟨v, List.mem_reverse.mpr (mem_lexBFS.mpr v.property)⟩) huv

/-- On a chordal induced subgraph, every assigned color is below the number of colors
in any proper coloring. -/
theorem lt_of_coloring {vs : List V}
    (hadj : ∀ u ∈ vs, ∀ v ∈ vs, adj u v = true ↔ G.Adj u v)
    (hG : IsChordal (G.induce {v | v ∈ vs})) {k : ℕ}
    (c : (G.induce {v | v ∈ vs}).Coloring (Fin k)) {v : V} (hv : v ∈ vs) :
    chordalColoring adj vs v < k := by
  set order := (lexBFS adj vs).reverse.dedup
  have hmem (x : V) : x ∈ order ↔ x ∈ vs := by simp [order, mem_lexBFS]
  have hpeo : IsPerfectEliminationOrder G order := by
    have hlex := fourPoint_dedup_reverse (hasLexBFSFourPointProperty_lexBFS vs hadj)
    have hset : {x | x ∈ order.reverse} = {x | x ∈ vs} := Set.ext fun x => by simp [hmem]
    simpa [order] using hlex.isPerfectEliminationOrder_reverse
      (List.nodup_reverse.mpr (List.nodup_dedup _)) (hset ▸ hG)
  have hgreed : chordalColoring adj vs v = GreedyColoring.greedy adj order v :=
    congrFun (GreedyColoring.greedy_eq_dedup fun u hu w hw =>
      hadj u (mem_lexBFS.mp (List.mem_reverse.mp hu)) w (mem_lexBFS.mp (List.mem_reverse.mp hw))) v
  let c' : (G.induce {x | x ∈ order}).Coloring (Fin k) :=
    SimpleGraph.Coloring.mk (fun x => c ⟨x, (hmem x).mp x.property⟩) fun huv => c.valid huv
  exact hgreed ▸ GreedyColoring.lt_of_coloring
    (fun u hu w hw => hadj u ((hmem u).mp hu) w ((hmem w).mp hw)) hpeo c' ((hmem v).mpr hv)

end Cslib.Algorithms.Lean.ChordalColoring

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Finite chordal graphs satisfy `χ = ω` ([Penev2022, Lemma 13.3.9, p. 218]). -/
theorem IsChordal.chromaticNumber_eq_cliqueNum [Finite V] (hG : IsChordal G) :
    G.chromaticNumber = G.cliqueNum := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨order, horder, hmem⟩ :=
    Cslib.Algorithms.Lean.LexBFS.isChordal_iff_exists_isPerfectEliminationOrder.mp hG
  let adj : V → V → Bool := fun u v => decide (G.Adj u v)
  have hadj : ∀ u ∈ order, ∀ v ∈ order, adj u v = true ↔ G.Adj u v :=
    fun _ _ _ _ => decide_eq_true_iff
  let c : G.Coloring (Fin G.cliqueNum) :=
    Coloring.mk (fun v => ⟨Cslib.Algorithms.Lean.GreedyColoring.greedy adj order v,
      Cslib.Algorithms.Lean.GreedyColoring.lt_cliqueNum hadj horder v⟩)
      (fun {u v} huv heq =>
        (Cslib.Algorithms.Lean.GreedyColoring.coloring order hadj).valid
          (v := ⟨u, hmem u⟩) (w := ⟨v, hmem v⟩) huv (congrArg Fin.val heq))
  exact le_antisymm (chromaticNumber_le_iff_colorable.mpr ⟨c⟩) cliqueNum_le_chromaticNumber

end Cslib.ForMathlib.SimpleGraph
