/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: local-only (tests of lexicographic breadth-first search)

-- The executable checks reduce `lexBFS` and its private fuel worker.
import all CslibFrontier.Algorithms.Lean.LexBFS.Basic
import CslibFrontier.Algorithms.Lean.LexBFS.Chordal
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Lexicographic breadth-first search on small graphs. On the fan (a hub joined to every vertex
of a path) LexBFS visits the hub, then the path from one end; the reversed order is a perfect
elimination order, so `isChordal_induce_iff` certifies chordality from a single run. On the
four-cycle the reversed LexBFS order is not a perfect elimination order, which by the same theorem
proves that the cycle is not chordal. The order `0, 2, 1` of the path `0 - 1 - 2` violates the
four-point property: LexBFS never visits `2` before `1`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.LexBFS

open SimpleGraph Cslib.ForMathlib.SimpleGraph Cslib.Algorithms.Lean.LexBFS

/-- An earlier adjacency beats two later adjacencies: `[true, false, false]` beats
`[false, true, true]`. The first of the tied maximizers `4` and `5` is selected. -/
example : select (fun w u : ℕ => decide (if u = 3 then w ≠ 0 else w = 0))
    [0, 1, 2] 3 [4, 5] = 4 := by decide

/-- The fan on five vertices: the hub `0` is adjacent to every other vertex, and `1, 2, 3, 4` form
a path. -/
def fan : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v => u = 0 ∨ u.val + 1 = v.val

instance : DecidableRel fan.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Boolean adjacency of a graph with decidable adjacency. -/
abbrev adjOf {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Bool :=
  decide (G.Adj u v)

/-- LexBFS visits the hub first; then the vertex `2` has the label `1, 1` (adjacent to `0` and
`1`) and beats `3` and `4`, whose label is `1, 0`. -/
example : lexBFS (adjOf fan) [0, 1, 2, 3, 4] = [0, 1, 2, 3, 4] := by decide

/-- Ties are broken by the input order: starting from the list `4, 3, 2, 1, 0`, LexBFS visits `4`,
then its neighbor `3`, then the hub `0`, the only vertex adjacent to both. -/
example : lexBFS (adjOf fan) [4, 3, 2, 1, 0] = [4, 3, 0, 2, 1] := by decide

/-- The fan is chordal, certified by its reversed LexBFS order. -/
example : IsChordal (fan.induce {v | v ∈ [0, 1, 2, 3, 4]}) :=
  (isChordal_induce_iff (G := fan) (fun _ _ _ _ => decide_eq_true_iff) (by decide)).mpr
    (isPerfectEliminationOrder_iff_fin.mpr (by decide))

/-- The four-cycle is not chordal: its reversed LexBFS order is not a perfect elimination
order. -/
example : ¬IsChordal ((cycleGraph 4).induce {v | v ∈ [0, 1, 2, 3]}) := by
  rw [isChordal_induce_iff (adj := adjOf (cycleGraph 4)) (fun _ _ _ _ => decide_eq_true_iff)
    (by decide), isPerfectEliminationOrder_iff_fin]
  decide

/-- The order `0, 2, 1` of the path `0 - 1 - 2` is not a LexBFS order: `0` is adjacent to `1` and
not to `2`, and no vertex comes before `0`. -/
example : ¬IsLexBFSOrder (SimpleGraph.pathGraph 3) [0, 2, 1] := by
  intro h
  obtain ⟨l, hl, -⟩ := h.2.2 0 1 2 (by simp) (by omega) (by omega) (by decide) (by decide)
  omega

/-- LexBFS orders have the four-point property; here, the order of the fan from its hub. -/
example : IsLexBFSOrder fan [0, 1, 2, 3, 4] := by
  have := isLexBFSOrder_lexBFS (G := fan) (adj := adjOf fan) [0, 1, 2, 3, 4]
    (fun _ _ _ _ => decide_eq_true_iff) (by decide) (by decide)
  rwa [show lexBFS (adjOf fan) [0, 1, 2, 3, 4] = [0, 1, 2, 3, 4] by decide] at this

/-- The empty graph has an empty search order and elimination order. -/
example : lexBFS (fun (_ _ : Fin 0) => false) [] = [] ∧
    IsPerfectEliminationOrder (⊥ : SimpleGraph (Fin 0)) [] := by
  constructor
  · decide
  · exact isPerfectEliminationOrder_iff_fin.mpr (by decide)

/-- With equal labels, even repeated vertices retain their input order. Recognition separately
requires a distinct list, whereas the search itself preserves multiplicities. -/
example : lexBFS (fun (_ _ : Fin 3) => false) [2, 0, 2, 1] = [2, 0, 2, 1] := by decide

/-- An induced path is recognized from a table that is false outside the input list, even
though the ambient fan has edges to the omitted hub. -/
example : IsChordal (fan.induce {v | v ∈ [1, 2, 3]}) := by
  let adj (u v : Fin 5) : Bool := decide (u ∈ [1, 2, 3] ∧ v ∈ [1, 2, 3] ∧ fan.Adj u v)
  have hadj : ∀ u ∈ [1, 2, 3], ∀ v ∈ [1, 2, 3], adj u v = true ↔ fan.Adj u v := by
    intro u hu v hv
    simp only [adj, decide_eq_true_eq, hu, hv, true_and]
  exact (isChordal_induce_iff hadj (by decide)).mpr
    (isPerfectEliminationOrder_iff_fin.mpr (by decide))

/-- The four-point predicate alone imposes neither coverage nor distinctness. -/
example : HasLexBFSFourPointProperty fan [] ∧
    HasLexBFSFourPointProperty (⊥ : SimpleGraph (Fin 1)) [0, 0] := by
  constructor
  · intro i j k hk
    simp at hk
  · intro i j k hk hij hjk
    simp only [List.length_cons, List.length_nil] at hk
    omega

/-- The full order predicate excludes the same incomplete and repeated inputs. -/
example : ¬IsLexBFSOrder fan [] ∧ ¬IsLexBFSOrder (⊥ : SimpleGraph (Fin 1)) [0, 0] := by
  constructor
  · intro h
    exact (by decide : (0 : Fin 5) ∉ ([] : List (Fin 5))) (h.2.1 0)
  · intro h
    exact (by decide : ¬ ([0, 0] : List (Fin 1)).Nodup) h.1

/-- Repeated vertices cannot form a perfect elimination order, even when the graph has no edges. -/
example : ¬IsPerfectEliminationOrder (⊥ : SimpleGraph (Fin 1)) [0, 0] := by
  intro h
  have := h.nodup
  simp at this

/-- A perfect elimination order listing every vertex proves chordality of the whole graph. -/
example : IsChordal fan :=
  (isPerfectEliminationOrder_iff_fin.mpr (by decide) :
    IsPerfectEliminationOrder fan [4, 3, 2, 1, 0]).isChordal fun v => by
      fin_cases v <;> simp

end CslibFrontierTests.LexBFS
