/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Lexicographic breadth-first search

Lexicographic breadth-first search (LexBFS) visits the vertices of a graph
one at a time, following the procedure on p. 29 of [BrandstadtDraganNicolai1997]. Each unvisited
vertex carries a *label*: the list of its adjacencies to the visited
vertices, in visiting order. The next vertex visited is one whose label is lexicographically
largest, where adjacency beats nonadjacency; ties are broken by the order of the input list.

Labels are Boolean lists, compared lexicographically with `false < true`: the earliest visited
vertex where two labels differ decides the comparison.
`Cslib.Algorithms.Lean.LexBFS.lexBFS adj vs` runs the search on the vertices `vs`, with adjacency
given by the Boolean function `adj`.

Every LexBFS order has the *four-point property* of Brandstädt, Dragan and Nicolai
[BrandstadtDraganNicolai1997, Lemma 2.1(1), pp. 29–30]
(`Cslib.Algorithms.Lean.LexBFS.HasLexBFSFourPointProperty`): if
`a` comes before `b`, `b` before `c`, `a` is adjacent to `c` but not to `b`, then some `d` before
`a` is adjacent to `b` but not to `c`. When `b` was chosen while `c` was still unvisited, the label
of `b` was at least that of `c`, although they differ at `a` in favor of `c`; so they differ
earlier, at some `d`, in favor of `b`.

The source numbers selected vertices from `n` down to `1`; this implementation returns visiting
order, reversing those numbers. Its equal-length Boolean labels record membership of every visited
vertex instead of listing only adjacent selected numbers. Earlier visited entries take priority,
so label comparisons make the same selection; ties are broken by input order. The four-point
property below uses this visiting-order convention. The algorithm is defined on arbitrary lists
and preserves multiplicities; chordal recognition requires a list of distinct vertices.

## Main definitions

* `Cslib.Algorithms.Lean.LexBFS.label`: the label of a vertex after a list of visited vertices.
* `Cslib.Algorithms.Lean.LexBFS.select`: the first vertex of largest label in a nonempty list.
* `Cslib.Algorithms.Lean.LexBFS.lexBFS`: lexicographic breadth-first search.
* `Cslib.Algorithms.Lean.LexBFS.HasLexBFSFourPointProperty`: the four-point property on a list.
* `Cslib.Algorithms.Lean.LexBFS.IsLexBFSOrder`: a complete order with this property.

## Main results

* `Cslib.Algorithms.Lean.LexBFS.lexBFS_perm`: the search visits every vertex of the input exactly
  as often as it is listed.
* `Cslib.Algorithms.Lean.LexBFS.label_le_lexBFS`: when a vertex is visited, its label is at least
  the label of every vertex visited later.
* `Cslib.Algorithms.Lean.LexBFS.hasLexBFSFourPointProperty_lexBFS`: the four-point property.
* `Cslib.Algorithms.Lean.LexBFS.isLexBFSOrder_lexBFS`: full orders from complete inputs.

## References

* [D. J. Rose, R. E. Tarjan and G. S. Lueker, *Algorithmic aspects of vertex elimination on
  graphs*][RoseTarjanLueker1976]
* [A. Brandstädt, F. F. Dragan and F. Nicolai, *LexBFS-orderings and powers of chordal
  graphs*][BrandstadtDraganNicolai1997]
-/

public section

namespace Cslib.Algorithms.Lean.LexBFS

variable {α : Type*}

/-! ### The search -/

/-- The LexBFS label of `u` after visiting `vis`: the adjacencies of `u` to the visited vertices,
in visiting order. Labels are compared lexicographically with `false < true`. -/
@[expose] def label (adj : α → α → Bool) (vis : List α) (u : α) : List Bool :=
  vis.map fun w => adj w u

-- Use the linear order's decision procedure so the selection matches `List.le_of_mem_argmax`.
attribute [local instance 2000] LinearOrder.toDecidableLT

/-- The first vertex of largest label in the nonempty list `best :: rest`. -/
@[expose] def select (adj : α → α → Bool) (vis : List α) (best : α) (rest : List α) : α :=
  ((best :: rest).argmax (label adj vis)).get (by simp [Option.isSome_iff_ne_none])

theorem select_mem (adj : α → α → Bool) (vis : List α) (best : α) (rest : List α) :
    select adj vis best rest ∈ best :: rest :=
  List.argmax_mem (Option.get_mem _)

/-- The selected vertex has the largest label. -/
theorem label_le_select (adj : α → α → Bool) (vis : List α) (best : α) (rest : List α) :
    ∀ u ∈ best :: rest, label adj vis u ≤ label adj vis (select adj vis best rest) := by
  have hsel : select adj vis best rest ∈ (best :: rest).argmax (label adj vis) :=
    Option.get_mem _
  exact fun _ hu => List.le_of_mem_argmax hu hsel

variable [DecidableEq α]

/-- LexBFS from the visited vertices `vis` (in visiting order) on the unvisited vertices `rem`,
for at most `fuel` steps: visit the first unvisited vertex of largest label and continue. With
`rem.length ≤ fuel` the search visits every vertex of `rem`. -/
private def lexBFSAux (adj : α → α → Bool) : ℕ → List α → List α → List α
  | 0, vis, _ => vis
  | _ + 1, vis, [] => vis
  | fuel + 1, vis, r :: rs =>
    lexBFSAux adj fuel (vis ++ [select adj vis r rs]) ((r :: rs).erase (select adj vis r rs))

/-- **Lexicographic breadth-first search** on the vertices `vs`, with adjacency `adj`: the
vertices in visiting order. -/
def lexBFS (adj : α → α → Bool) (vs : List α) : List α :=
  lexBFSAux adj vs.length [] vs

/-- Iterating the LexBFS update on distinct vertices computes the search and exhausts the input. -/
theorem iterate_eq_lexBFS {σ : Type*} (adj : α → α → Bool)
    (state : List α → List α → σ) (step : σ → σ)
    (hcons : ∀ vis r rs, (r :: rs).Nodup →
      step (state vis (r :: rs)) =
        state (vis ++ [select adj vis r rs]) ((r :: rs).erase (select adj vis r rs)))
    {vs : List α} (hvs : vs.Nodup) :
    step^[vs.length] (state [] vs) = state (lexBFS adj vs) [] := by
  have haux : ∀ fuel vis rem, rem.Nodup → rem.length = fuel →
      step^[fuel] (state vis rem) = state (lexBFSAux adj fuel vis rem) [] := by
    intro fuel
    induction fuel with
    | zero =>
      intro vis rem _ hlen
      obtain rfl : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      rfl
    | succ fuel ih =>
      intro vis rem hnd hlen
      cases rem with
      | nil => simp at hlen
      | cons r rs =>
        rw [Function.iterate_succ_apply, hcons vis r rs hnd, lexBFSAux]
        apply ih _ _ (hnd.erase _)
        rw [List.length_erase_of_mem (select_mem adj vis r rs)]
        simp only [List.length_cons] at hlen ⊢
        omega
  exact haux vs.length [] vs hvs rfl

/-- The search extends the visited list by a permutation of the unvisited vertices. -/
private theorem exists_lexBFSAux_eq (adj : α → α → Bool) (fuel : ℕ) (vis rem : List α)
    (hfuel : rem.length ≤ fuel) :
    ∃ ext, lexBFSAux adj fuel vis rem = vis ++ ext ∧ ext.Perm rem := by
  induction fuel generalizing vis rem with
  | zero =>
    obtain rfl : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simp [lexBFSAux], List.Perm.refl _⟩
  | succ fuel ih =>
    obtain _ | ⟨r, rs⟩ := rem
    · exact ⟨[], by simp [lexBFSAux], List.Perm.refl _⟩
    obtain ⟨ext, heq, hperm⟩ := ih (vis ++ [select adj vis r rs])
      ((r :: rs).erase (select adj vis r rs)) (by
        rw [List.length_erase_of_mem (select_mem adj vis r rs)]
        simp only [List.length_cons] at hfuel ⊢
        omega)
    refine ⟨select adj vis r rs :: ext, by rw [lexBFSAux, heq]; simp, ?_⟩
    exact (hperm.cons _).trans (List.perm_cons_erase (select_mem adj vis r rs)).symm

/-- LexBFS visits a permutation of its input. -/
theorem lexBFS_perm (adj : α → α → Bool) (vs : List α) : (lexBFS adj vs).Perm vs := by
  obtain ⟨ext, heq, hperm⟩ := exists_lexBFSAux_eq adj vs.length [] vs le_rfl
  rw [lexBFS, heq, List.nil_append]
  exact hperm

theorem length_lexBFS (adj : α → α → Bool) (vs : List α) :
    (lexBFS adj vs).length = vs.length :=
  (lexBFS_perm adj vs).length_eq

theorem mem_lexBFS {adj : α → α → Bool} {vs : List α} {v : α} : v ∈ lexBFS adj vs ↔ v ∈ vs :=
  (lexBFS_perm adj vs).mem_iff

theorem nodup_lexBFS {adj : α → α → Bool} {vs : List α} (h : vs.Nodup) :
    (lexBFS adj vs).Nodup :=
  (lexBFS_perm adj vs).nodup_iff.mpr h

/-- The selection invariant of the search from `vis`: each vertex visited after `vis` has, at the
moment it is visited, a label at least that of every vertex visited after it. -/
private theorem label_le_lexBFSAux (adj : α → α → Bool) (fuel : ℕ) (vis rem : List α)
    (hfuel : rem.length ≤ fuel) :
    ∀ i j (hj : j < (lexBFSAux adj fuel vis rem).length), vis.length ≤ i → (hij : i < j) →
      label adj ((lexBFSAux adj fuel vis rem).take i) (lexBFSAux adj fuel vis rem)[j] ≤
        label adj ((lexBFSAux adj fuel vis rem).take i)
          ((lexBFSAux adj fuel vis rem)[i]'(hij.trans hj)) := by
  induction fuel generalizing vis rem with
  | zero =>
    intro i j hj hi hij
    simp only [lexBFSAux] at hj
    omega
  | succ fuel ih =>
    obtain _ | ⟨r, rs⟩ := rem
    · intro i j hj hi hij
      simp only [lexBFSAux] at hj
      omega
    intro i j hj hi hij
    have hfuel' : ((r :: rs).erase (select adj vis r rs)).length ≤ fuel := by
      rw [List.length_erase_of_mem (select_mem adj vis r rs)]
      simp only [List.length_cons] at hfuel ⊢
      omega
    simp only [lexBFSAux] at hj ⊢
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · obtain ⟨ext, heq, hperm⟩ := exists_lexBFSAux_eq adj fuel (vis ++ [select adj vis r rs])
        ((r :: rs).erase (select adj vis r rs)) hfuel'
      simp only [heq] at hj ⊢
      have htake : (vis ++ [select adj vis r rs] ++ ext).take vis.length = vis := by simp
      have hi : (vis ++ [select adj vis r rs] ++ ext)[vis.length]'(by simp) =
          select adj vis r rs := by
        simp
      rw [htake, hi]
      apply label_le_select
      have hmem : (vis ++ [select adj vis r rs] ++ ext)[j] ∈ ext := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hj
        rw [List.getElem_append_right (by simp; omega)]
        exact List.getElem_mem _
      exact List.mem_of_mem_erase (hperm.mem_iff.mp hmem)
    · exact ih _ _ hfuel' i j hj (by simp; omega) hij

/-- **The LexBFS selection property.** When the vertex at position `i` of a LexBFS order is
visited, its label is at least the label of the vertex at every later position `j`. -/
theorem label_le_lexBFS (adj : α → α → Bool) (vs : List α) (i j : ℕ)
    (hj : j < (lexBFS adj vs).length) (hij : i < j) :
    label adj ((lexBFS adj vs).take i) (lexBFS adj vs)[j] ≤
      label adj ((lexBFS adj vs).take i) (lexBFS adj vs)[i] :=
  label_le_lexBFSAux adj vs.length [] vs le_rfl i j hj (Nat.zero_le _) hij

/-! ### The four-point property -/

/-- The *four-point property* on positions in a list `σ`: if `σ[i]` is adjacent to `σ[k]`
but not to `σ[j]`, where `i < j < k`, then some `σ[l]` with `l < i` is adjacent to `σ[j]`
but not to `σ[k]`. This predicate requires neither distinctness nor coverage of the vertex set.

LexBFS implies this property [BrandstadtDraganNicolai1997, Lemma 2.1(1), pp. 29–30]. The converse
in part (2) concerns orderings of the entire vertex set and allows ties to be chosen freely;
it is not proved here for the deterministic input-order tie rule. -/
@[expose] def HasLexBFSFourPointProperty (G : SimpleGraph α) (σ : List α) : Prop :=
  ∀ i j k (hk : k < σ.length) (hij : i < j) (hjk : j < k),
    G.Adj σ[i] σ[k] → ¬G.Adj σ[i] σ[j] →
      ∃ l, ∃ hli : l < i, G.Adj σ[l] σ[j] ∧ ¬G.Adj σ[l] σ[k]

/-- A visiting order of every vertex exactly once, satisfying the four-point condition. -/
@[expose] def IsLexBFSOrder (G : SimpleGraph α) (σ : List α) : Prop :=
  σ.Nodup ∧ (∀ v, v ∈ σ) ∧ HasLexBFSFourPointProperty G σ

/-- **LexBFS orders have the four-point property.** Boolean adjacency need agree with the graph
only on pairs of input vertices [BrandstadtDraganNicolai1997, Lemma 2.1(1), pp. 29–30]. -/
theorem hasLexBFSFourPointProperty_lexBFS {G : SimpleGraph α} {adj : α → α → Bool}
    (vs : List α) (hadj : ∀ u ∈ vs, ∀ v ∈ vs, adj u v = true ↔ G.Adj u v) :
    HasLexBFSFourPointProperty G (lexBFS adj vs) := by
  intro i j k hk hij hjk hac hab
  set σ := lexBFS adj vs
  have hmem (t : ℕ) (ht : t < σ.length) : σ[t] ∈ vs :=
    (lexBFS_perm adj vs).mem_iff.mp (List.getElem_mem ht)
  have hadj' (t r : ℕ) (ht : t < σ.length) (hr : r < σ.length) :
      adj σ[t] σ[r] = true ↔ G.Adj σ[t] σ[r] := hadj _ (hmem t ht) _ (hmem r hr)
  have hfalse (t r : ℕ) (ht : t < σ.length) (hr : r < σ.length) :
      adj σ[t] σ[r] = false ↔ ¬G.Adj σ[t] σ[r] := by
    rw [← hadj' t r ht hr, Bool.not_eq_true]
  have hle := label_le_lexBFS adj vs j k hk hjk
  change ((σ.take j).map fun w => adj w σ[k]) ≤
    ((σ.take j).map fun w => adj w σ[j]) at hle
  have hi : i < ((σ.take j).map fun w => adj w σ[j]).length := by
    simp only [List.length_map, List.length_take]
    omega
  have hib : adj σ[i] σ[j] = false := (hfalse i j (by omega) (by omega)).mpr hab
  have hic : adj σ[i] σ[k] = true := (hadj' i k (by omega) hk).mpr hac
  have hne : (σ.take j).map (fun w => adj w σ[k]) ≠
      (σ.take j).map (fun w => adj w σ[j]) := by
    intro h
    have := List.getElem_of_eq h (i := i) (by simpa using hi)
    simp [List.getElem_take, hib, hic] at this
  obtain hprefix | ⟨l, hlb, hlc, heq, hlt⟩ := List.lt_iff_exists.mp (lt_of_le_of_ne hle hne)
  · simp at hprefix
  have hli : l < i := by
    by_contra h
    rcases (show i ≤ l by omega).eq_or_lt with rfl | hil
    · simp [List.getElem_take, hib, hic, Bool.lt_iff] at hlt
    · have := heq i hil
      simp [List.getElem_take, hib, hic] at this
  refine ⟨l, hli, ?_, ?_⟩
  · apply (hadj' l j (by omega) (by omega)).mp
    simpa only [List.getElem_map, List.getElem_take] using (Bool.lt_iff.mp hlt).2
  · apply (hfalse l k (by omega) hk).mp
    simpa only [List.getElem_map, List.getElem_take] using (Bool.lt_iff.mp hlt).1

/-- Searching a complete, duplicate-free input produces a LexBFS order of the graph. -/
theorem isLexBFSOrder_lexBFS {G : SimpleGraph α} {adj : α → α → Bool}
    (vs : List α) (hadj : ∀ u ∈ vs, ∀ v ∈ vs, adj u v = true ↔ G.Adj u v)
    (hnd : vs.Nodup) (hall : ∀ v, v ∈ vs) : IsLexBFSOrder G (lexBFS adj vs) :=
  ⟨nodup_lexBFS hnd, fun v => mem_lexBFS.mpr (hall v),
    hasLexBFSFourPointProperty_lexBFS vs hadj⟩

end Cslib.Algorithms.Lean.LexBFS
