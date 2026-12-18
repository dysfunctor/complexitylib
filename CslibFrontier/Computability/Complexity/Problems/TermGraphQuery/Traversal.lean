/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.TermGraphQuery
public import Mathlib.ModelTheory.Encoding
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.UnaryHeader
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.LogSpace

/-!
# From a simple term DAG to explicit prefix traversals

Emit the selected vertex first. A cursor records a vertex and its next
argument slot. On descent, emit the child, visiting a leaf in one step.
To return from a nonleaf, rescan for its unique incoming slot. Stop at the
selected vertex, even when it has a parent. This permits queries at internal vertices.

## Main definitions

* `prefixTraversal` lists variable names and ranked function symbols in prefix order.
* `encPrefixSymbol` encodes a variable or a ranked function symbol with a binary name.

## Main results

* `prefixTraversal_eq` identifies the output with the unfolded term's prefix traversal.
* `prefixTraversal_logSpace` gives a logspace writer for tags, function arities and names.
* `listEncode_length_le` bounds the number of symbols by the rows and argument slots plus one.
* `prefixTraversal_names_logSpace` streams just the names when they already encode the symbols.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984],
  §2.1, p. 38. The bound counts symbols, including repeated visits to a shared leaf.
  An arbitrary selection may leave some rows unused.
-/

public section

open Turing.MultiTapeTM Cslib.TermRewriting FirstOrder Relation

namespace Cslib.Complexity.TermGraphQuery

/-- A position in the argument list of a vertex. -/
private structure Cursor where
  /-- The vertex whose arguments are being visited. -/
  vertex : ℕ
  /-- The next slot, or the arity when all arguments are done. -/
  slot : ℕ
  deriving DecidableEq

variable {S : Type*} [Inhabited S] (G : TermGraph S)

-- Number the cursors by their position in this list. Its length, one per
-- slot plus one per row, bounds the entire traversal.
private def cursors : List Cursor :=
  (List.range G.rows.length).flatMap fun x =>
    (List.range (G.arity x + 1)).map (Cursor.mk x)

private def position (x i : ℕ) : ℕ := (cursors G).idxOf ⟨x, i⟩

private def lookup (p : ℕ) : Cursor := ((cursors G)[p]?).getD ⟨0, 0⟩

-- Find the position immediately after the incoming slot.
private def resume (y : ℕ) : ℕ :=
  (cursors G).findIdx fun c => decide (0 < c.slot) &&
    decide (G.child c.vertex (c.slot - 1) = y)

private def step (root p : ℕ) : ℕ :=
  let c := lookup G p
  if c.slot < G.arity c.vertex then
    let y := G.child c.vertex c.slot
    if G.arity y = 0 then position G c.vertex (c.slot + 1) else position G y 0
  else if c.vertex = root then position G root (G.arity root)
  else resume G c.vertex

private def emit (p : ℕ) : List ℕ :=
  let c := lookup G p
  if c.slot < G.arity c.vertex then [G.child c.vertex c.slot] else []

private def run (root p n : ℕ) : List ℕ :=
  (List.range n).flatMap fun k => emit G ((step G root)^[k] p)

private def walk (root : ℕ) : List ℕ :=
  root :: run G root (position G root 0) (cursors G).length

private def symbol (x : ℕ) : S ⊕ (Σ n, (TermGraph.language S).Functions n) :=
  if (G.row x).isVar then .inl (G.row x).name else .inr ⟨G.arity x, (G.row x).name⟩

/-- Prefix traversal starting at `root`. The walk is bounded on every table,
including those with cycles and out-of-range indices. For the space bound we
recompute each cursor from the start. This makes `#eval` slow on large tables. -/
def prefixTraversal (root : ℕ) : List (S ⊕ (Σ n, (TermGraph.language S).Functions n)) :=
  (walk G root).map (symbol G)

variable {G} {x i root p q r : ℕ}

private theorem mem_cursors {c : Cursor} :
    c ∈ cursors G ↔ c.vertex < G.rows.length ∧ c.slot ≤ G.arity c.vertex := by
  cases c
  simp [cursors]

private theorem lookup_position (hx : x < G.rows.length) (hi : i ≤ G.arity x) :
    lookup G (position G x i) = ⟨x, i⟩ := by
  have mem : Cursor.mk x i ∈ cursors G := mem_cursors.mpr ⟨hx, hi⟩
  rw [lookup, position, List.getElem?_idxOf mem]
  rfl

private theorem resume_eq (simple : G.Simple) (hx : x < G.rows.length) (hi : i < G.arity x)
    (pos : 0 < G.arity (G.child x i)) : resume G (G.child x i) = position G x (i + 1) := by
  let f := fun c : Cursor => decide (0 < c.slot) &&
    decide (G.child c.vertex (c.slot - 1) = G.child x i)
  have h : (cursors G).map f = (cursors G).map (· == Cursor.mk x (i + 1)) := by
    apply List.map_congr_left
    intro c hc
    obtain ⟨hy, hj⟩ := mem_cursors.mp hc
    rw [Bool.eq_iff_iff, beq_iff_eq]
    simp only [f, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨ne, eq⟩
      obtain ⟨a, b⟩ := simple x hx i hi c.vertex hy (c.slot - 1) (by omega) eq.symm pos
      rw [a, b, Nat.sub_add_cancel ne]
    · rintro rfl
      simp
  simpa only [List.findIdx_map, Function.id_comp, resume, position, f, List.idxOf] using
    congrArg (List.findIdx id) h

private theorem step_bound (G : TermGraph S) (root p : ℕ) :
    step G root p ≤ (cursors G).length := by
  unfold step
  dsimp only
  split
  · split <;> exact List.idxOf_le_length
  · split
    · exact List.idxOf_le_length
    · exact List.findIdx_le_length

/-! ### Traversing a subtree -/

private theorem run_add (G : TermGraph S) (root p m n : ℕ) :
    run G root p (m + n) =
      run G root p m ++ run G root ((step G root)^[m] p) n := by
  rw [run, List.range_add, List.flatMap_append, List.flatMap_map]
  simp only [run, Nat.add_comm m, Function.iterate_add_apply]

-- No time bound is needed inside the induction. Record only the endpoints
-- and the symbols emitted between them.
private def Segment (G : TermGraph S) (root p q : ℕ)
    (xs : List (S ⊕ (Σ n, (TermGraph.language S).Functions n))) : Prop :=
  ∃ k, (step G root)^[k] p = q ∧ (run G root p k).map (symbol G) = xs

variable {xs ys : List (S ⊕ (Σ n, (TermGraph.language S).Functions n))}

private theorem Segment.trans (left : Segment G root p q xs) (right : Segment G root q r ys) :
    Segment G root p r (xs ++ ys) := by
  obtain ⟨m, hm, em⟩ := left
  obtain ⟨n, hn, en⟩ := right
  refine ⟨m + n, ?_, ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]
  · rw [run_add, List.map_append, hm, em, en]

private theorem Segment.single (move : step G root p = q) (out : (emit G p).map (symbol G) = xs) :
    Segment G root p q xs :=
  ⟨1, move, by simpa [run] using out⟩

private theorem traversal_row (H : G.Valid) (hx : x < G.rows.length) :
    (H.term x).listEncode = symbol G x ::
      (List.range (G.arity x)).flatMap fun i => (H.term (G.child x i)).listEncode := by
  rw [H.term_eq hx, symbol]
  split
  next isVar => simp [Language.Term.listEncode, H.leaf x hx isVar]
  · rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    rfl

private theorem traverse_children (H : G.Valid) (simple : G.Simple) (hx : x < G.rows.length)
    (reach : ReflTransGen G.Edge root x) :
    Segment G root (position G x 0) (position G x (G.arity x))
      ((List.range (G.arity x)).flatMap fun i => (H.term (G.child x i)).listEncode) := by
  induction x, hx using H.induction with
  | step x hx ih =>
    suffices ∀ j ≤ G.arity x, Segment G root (position G x 0) (position G x j)
        ((List.range j).flatMap fun i => (H.term (G.child x i)).listEncode) from this _ le_rfl
    intro j hj
    induction j with
    | zero => exact ⟨0, rfl, rfl⟩
    | succ i done =>
      have hi : i < G.arity x := hj
      have hy := H.closed x hx i hi
      have edge : G.Edge x (G.child x i) := ⟨hx, i, hi, rfl⟩
      have atSlot := lookup_position hx hi.le
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, traversal_row H hy]
      refine (done hi.le).trans ?_
      by_cases leaf : G.arity (G.child x i) = 0
      · rw [leaf, List.range_zero, List.flatMap_nil]
        exact .single (by simp [step, atSlot, hi, leaf]) (by simp [emit, atSlot, hi])
      -- The incoming slot is unique, and acyclicity prevents us from
      -- mistaking this child for the selected vertex.
      have ne : G.child x i ≠ root := by
        intro eq
        have path := TransGen.tail' reach edge
        rw [eq] at path
        exact H.acyclic.irrefl root path
      have enter : Segment G root (position G x i) (position G (G.child x i) 0)
          [symbol G (G.child x i)] :=
        .single (by simp [step, atSlot, hi, leaf]) (by simp [emit, atSlot, hi])
      have leave : Segment G root (position G (G.child x i) (G.arity (G.child x i)))
          (position G x (i + 1)) [] := by
        have done := lookup_position hy le_rfl
        have back := resume_eq simple hx hi (Nat.pos_of_ne_zero leaf)
        exact .single (by simpa [step, done, ne] using back) (by simp [emit, done])
      simpa only [List.append_nil, List.singleton_append] using
        enter.trans ((ih i hi (reach.tail edge)).trans leave)

-- Once stopped, the walk stays at the selected vertex. Its first visit
-- occurs before the number of possible positions, including the sentinel.
private theorem reaches_stop (fixed : step G root q = q)
    (hit : (step G root)^[i] (position G root 0) = q) :
    (step G root)^[(cursors G).length] (position G root 0) = q := by
  let n := (cursors G).length
  let start : Fin (n + 1) := ⟨position G root 0, Nat.lt_succ_of_le List.idxOf_le_length⟩
  let next (p : Fin (n + 1)) : Fin (n + 1) :=
    ⟨step G root p, Nat.lt_succ_of_le (step_bound G root p)⟩
  have proj : Function.Semiconj Fin.val next (step G root) := fun _ => rfl
  have reach : ∃ k, (next^[k] start).val = q := ⟨i, (proj.iterate_right i start).trans hit⟩
  obtain ⟨k, hk, done, _⟩ := Cslib.FunctionalGraph.exists_first_visit next
    (fun p => p.val = q) start reach
  have small : k ≤ (cursors G).length := Nat.le_of_lt_succ (by simpa [n] using hk)
  have eq : (step G root)^[k] (position G root 0) = q :=
    (proj.iterate_right k start).symm.trans done
  rw [← Nat.sub_add_cancel small, Function.iterate_add_apply, eq, Function.iterate_fixed fixed]

/-- A valid simple table yields the complete prefix traversal at any of its
vertices, with variables, function names, arities and slot order preserved. -/
theorem prefixTraversal_eq (H : G.Valid) (simple : G.Simple) (hx : x < G.rows.length) :
    prefixTraversal G x = (H.term x).listEncode := by
  have done := lookup_position hx le_rfl
  let q := position G x (G.arity x)
  let p := position G x 0
  have fixed : step G x q = q := by simp [q, step, done]
  have silent (n : ℕ) : run G x q n = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro k _
    rw [Function.iterate_fixed fixed]
    simp [emit, q, done]
  have pad {m : ℕ} (hit : (step G x)^[m] p = q) (n : ℕ) :
      run G x p (m + n) = run G x p m := by
    rw [run_add, hit, silent, List.append_nil]
  obtain ⟨k, hit, out⟩ := traverse_children H simple hx (.refl (a := x))
  rw [prefixTraversal, walk, List.map_cons, traversal_row H hx, ← out,
    ← pad (reaches_stop fixed hit) k, Nat.add_comm _ k, pad hit]

/-- One direction of the size comparison on p. 38 of [DworkKanellakisMitchell1984].
The number of symbols in the unfolded term is at most the number of vertices plus
the number of arcs plus one. This counts slots even when they share a target. -/
theorem listEncode_length_le (H : G.Valid) (simple : G.Simple) (hx : x < G.rows.length) :
    (H.term x).listEncode.length ≤
      G.rows.length + (G.rows.map fun row => row.args.length).sum + 1 := by
  have arities : (List.range G.rows.length).map G.arity =
      G.rows.map fun row => row.args.length := by
    simpa only [List.map_map] using!
      congrArg (List.map fun row : TermGraph.Row S => row.args.length)
        (List.map_getD_range G.rows default)
  rw [← prefixTraversal_eq H simple hx, prefixTraversal, List.length_map, walk, List.length_cons]
  apply Nat.succ_le_succ
  rw [run, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ 1 ?_).trans ?_
  · simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ _ _ rfl
    dsimp only [emit]
    split <;> simp
  · simp [cursors, List.length_flatMap, List.sum_map_add, arities, Nat.add_comm]

/-! ### Computing a traversal -/

open Turing.MultiTapeTM.ComputableInLogSpace

/-- A framed unary vertex number followed by a unary slot number. -/
private enc_structure encCursor : Cursor logspace where
  vertex : encUnary, slot : encUnary

section Space

variable {α : Type} {e : α ↪ List Bool} {g : α → TermGraph (List Bool)} {v j : α → ℕ}

@[local fun_prop]
private theorem mkCursor_logSpace (hv : ComputableInLogSpace v e encUnary)
    (hj : ComputableInLogSpace j e encUnary) :
    ComputableInLogSpace (fun a => Cursor.mk (v a) (j a)) e encCursor :=
  (hv.pair hj).congr fun _ => rfl

private theorem cursors_logSpace (hg : ComputableInLogSpace g e encGraph) :
    ComputableInLogSpace (fun a => cursors (g a)) e (encList encCursor) := by
  have count : ComputableInLogSpace (fun z : α × ℕ => (g z.1).arity z.2 + 1)
      (encProd e encUnary) encUnary := by fun_prop
  refine (size_logSpace hg).flatMap_range_of_logSpace
    (count.map_range (f := fun z => Cursor.mk z.1.2 z.2) ?_)
  fun_prop

private theorem scan_logSpace (hg : ComputableInLogSpace g e encGraph)
    {test : α → Cursor → Bool}
    (ht : ComputableInLogSpace (fun a : α × Cursor => test a.1 a.2) (encProd e encCursor)
      encBool) :
    ComputableInLogSpace (fun a => (cursors (g a)).findIdx (test a)) e encUnary := by
  have flags := (cursors_logSpace hg).mapWithInput ht
  refine ((bitsFindIdx id).comp' (listToBits.comp' flags)).congr_fun fun _ => ?_
  rw [List.findIdx_map, Function.id_comp]

@[local fun_prop]
private theorem position_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hv : ComputableInLogSpace v e encUnary) (hj : ComputableInLogSpace j e encUnary) :
    ComputableInLogSpace (fun a => position (g a) (v a) (j a)) e encUnary := by
  refine scan_logSpace hg ?_
  apply ComputableInLogSpace.equal (snd e encCursor)
  fun_prop

@[local fun_prop]
private theorem resume_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hv : ComputableInLogSpace v e encUnary) :
    ComputableInLogSpace (fun a => resume (g a) (v a)) e encUnary := by
  unfold resume
  refine scan_logSpace hg ?_
  fun_prop

@[local fun_prop]
private theorem lookup_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hv : ComputableInLogSpace v e encUnary) :
    ComputableInLogSpace (fun a => lookup (g a) (v a)) e encCursor :=
  (optionGetD (⟨0, 0⟩ : Cursor)).comp' ((cursors_logSpace hg).getElem?' hv)

@[local fun_prop]
private theorem step_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hv : ComputableInLogSpace v e encUnary) (hj : ComputableInLogSpace j e encUnary) :
    ComputableInLogSpace (fun a => step (g a) (v a) (j a)) e encUnary := by
  logspace [step]

private theorem emit_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hv : ComputableInLogSpace v e encUnary) :
    ComputableInLogSpace (fun a => emit (g a) (v a)) e (encList encUnary) := by
  logspace [emit]

private theorem walk_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hv : ComputableInLogSpace v e encUnary) :
    ComputableInLogSpace (fun a => walk (g a) (v a)) e (encList encUnary) := by
  let cursorCount (a : α) := (cursors (g a)).length
  have count : ComputableInLogSpace cursorCount e encUnary :=
    listLength.comp' (cursors_logSpace hg)
  have counter : ComputableInLogSpace (fun z : α × ℕ =>
      (step (g z.1) (v z.1))^[z.2] (position (g z.1) (v z.1) 0))
      (encProd e encUnary) encUnary := by
    -- A failed lookup on malformed input can return the length as a sentinel.
    refine iterate_unary (n := fun z => cursorCount z.1 + 1) (by logspace)
      (by logspace) (snd e encUnary) (by logspace) ?_
    rintro z (_ | k) _
    · exact Nat.lt_succ_of_le List.idxOf_le_length
    · rw [Function.iterate_succ_apply']
      exact Nat.lt_succ_of_le (step_bound _ _ _)
  exact hv.listCons (count.flatMap_range_of_logSpace
    (emit_logSpace (hg.comp' (fst e encUnary)) counter))

end Space

/-- A variable has tag bit zero followed by its name. A function has tag bit
one, a framed unary arity and its name. Both names are arbitrary bit strings. -/
abbrev encPrefixSymbol :
    (List Bool ⊕ (Σ n, (TermGraph.language (List Bool)).Functions n)) ↪ List Bool :=
  Cslib.Encoding.encSum encBits (Cslib.Encoding.encSigma encUnary fun _ => encBits)

section Space

variable {α : Type} {e : α ↪ List Bool} {g : α → TermGraph (List Bool)} {v : α → ℕ}

private theorem symbol_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hv : ComputableInLogSpace v e encUnary) :
    ComputableInLogSpace (fun a => symbol (g a) (v a)) e encPrefixSymbol := by
  have out : ComputableInLogSpace (fun a =>
      let row := (g a).row (v a)
      if row.isVar then [false] ++ row.name
      else [true] ++ encProd encUnary encBits ((g a).arity (v a), row.name)) e encBits := by
    logspace
  refine out.congr fun a => ?_
  unfold symbol
  dsimp only
  split <;> rfl

/-- Emit the general ranked alphabet in deterministic logarithmic space.
The table and selected index may themselves be produced by logspace functions. -/
theorem prefixTraversal_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hv : ComputableInLogSpace v e encUnary) :
    ComputableInLogSpace (fun a => prefixTraversal (g a) (v a)) e (encList encPrefixSymbol) :=
  (walk_logSpace hg hv).mapWithInput
    (symbol_logSpace (hg.comp' (fst e encUnary)) (snd e encUnary))

/-- Write the names in prefix order. This projection is useful for encodings
where the name already determines the tag and arity. -/
theorem prefixTraversal_names_logSpace (hg : ComputableInLogSpace g e encGraph)
    (hv : ComputableInLogSpace v e encUnary) :
    ComputableInLogSpace
      (fun a => (prefixTraversal (g a) (v a)).map (Sum.elim id fun f => f.snd))
      e (encList encBits) := by
  refine ((walk_logSpace hg hv).mapWithInput (f := fun a i => ((g a).row i).name)
    (encRow_name_logSpace.comp' (row_logSpace (hg.comp' (fst e encUnary))
      (snd e encUnary)))).congr_fun fun a => ?_
  rw [prefixTraversal, List.map_map]
  apply List.map_congr_left
  intro i _
  rw [Function.comp_apply, symbol]
  split <;> rfl

end Space

end Cslib.Complexity.TermGraphQuery
