/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.WordRAM.StateTransition
import CslibFrontier.Tactic.WramOmega

/-!
# Neiman–Solomon Dynamic `(3/2)`-Approximate Matching: Public Specification and Calling Convention

This module defines the public abstract specification, Word-RAM space/charge bounds, and
register-level calling convention (`neimanSolomonEncode`, `neimanSolomonArgMatch`,
`neimanSolomonDecode`) for a deterministic fully dynamic `(3/2)`-approximate matching data
structure after Neiman and Solomon [NeimanSolomon2016]. Its update charges are amortized; Theorem
3.2 of that paper bounds each update in the worst case.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.UndirectedEdge`, `UndirectedEdge.mkUnordered`,
  `DynamicMatchingState`, `DynamicMatchingHandleState`, `DynamicMatchingOp`,
  `dynamicMatchingValid`, `dynamicMatchingStep`, `dynamicMatchingSpec`: handle-addressed fully
  dynamic `(3/2)`-approximate matching specification.
* `Cslib.DataStructure.DynamicGraph.rNS`, `neimanSolomonSpace`, `neimanSolomonCharge`:
  register count, arena footprint, and `O(√(|E| + 1))` amortized charges.
* `Cslib.DataStructure.DynamicGraph.neimanSolomonEncode`, `neimanSolomonArgMatch`,
  `neimanSolomonDecode`: standalone and inline Word-RAM calling convention.

## Implementation notes

* Separating the public specification and calling convention from the internal Word-RAM program
  and representation invariants (`NeimanSolomon.Program`) allows `NeimanSolomon.DeleteAndAssemble`
  and the umbrella module `DecrementalSSSPAndMatching` to re-export only the stable public
  interface.

## References

* [J. E. Hopcroft and R. M. Karp, *An `n^{5/2}` Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [O. Neiman and S. Solomon, *Simple Deterministic Algorithms for Fully Dynamic Maximal
  Matching*][NeimanSolomon2016]
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM

/-! ### Undirected Edges and Dynamic Matching Specification -/

/-- Undirected simple graph edge `{u, v}` (`u ≠ v`) represented canonically with `lo < hi`. -/
structure UndirectedEdge (n : ℕ) where
  /-- Lower-index endpoint of the undirected edge. -/
  lo : Fin n
  /-- Higher-index endpoint of the undirected edge. -/
  hi : Fin n
  lt : lo < hi
  deriving DecidableEq, Repr

/-- Canonical undirected edge from two distinct vertices `u ≠ v`. -/
@[expose] def UndirectedEdge.mkUnordered {n : ℕ} (u v : Fin n) (h : u ≠ v) : UndirectedEdge n :=
  if hlt : u < v then ⟨u, v, hlt⟩ else ⟨v, u, lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- Relational state of a dynamic simple graph together with a maintained matching `mate`
having no augmenting paths of length `1` or `3`. -/
structure DynamicMatchingState (n : ℕ) where
  /-- Current active undirected edge set. -/
  edgeSet : Finset (UndirectedEdge n)
  /-- Maintained matching mate map (`none` if unmatched). -/
  mate : Fin n → Option (Fin n)
  mate_symm : ∀ u v, mate u = some v → mate v = some u
  mate_irrefl : ∀ u, mate u ≠ some u
  mate_mem_edges : ∀ u v, (h : u < v) → mate u = some v → ⟨u, v, h⟩ ∈ edgeSet
  no_len1_aug : ∀ e ∈ edgeSet, (mate e.lo).isSome ∨ (mate e.hi).isSome
  no_len3_aug : ∀ u v, mate u = some v → ∀ fu fv, fu ≠ fv → (mate fu).isNone → (mate fv).isNone →
      (∀ h1 : min fu u < max fu u, ⟨min fu u, max fu u, h1⟩ ∈ edgeSet →
       ∀ h2 : min fv v < max fv v, ¬⟨min fv v, max fv v, h2⟩ ∈ edgeSet)

/-- Empty `n`-vertex dynamic matching state. -/
@[expose] def DynamicMatchingState.empty (n : ℕ) : DynamicMatchingState n where
  edgeSet := ∅
  mate _ := none
  mate_symm _ _ h := nomatch h
  mate_irrefl _ h := nomatch h
  mate_mem_edges _ _ _ h := nomatch h
  no_len1_aug _ h := nomatch h
  no_len3_aug _ _ h := nomatch h

/-- Handle-addressed dynamic simple graph state extending `DynamicMatchingState n` with `mCap`
edge handles for `O(1)` WordRAM edge lookup. -/
structure DynamicMatchingHandleState (n mCap : ℕ) extends DynamicMatchingState n where
  /-- Edge-handle table mapping each handle ID to its active edge, if any. -/
  handles : Fin mCap → Option (UndirectedEdge n)
  handles_inj : ∀ e₁ e₂ e, handles e₁ = some e → handles e₂ = some e → e₁ = e₂
  mem_edgeSet_iff : ∀ e, e ∈ edgeSet ↔ ∃ eid, handles eid = some e

/-- Empty `n`-vertex handle-addressed dynamic matching state with capacity `mCap`. -/
@[expose] def DynamicMatchingHandleState.empty (n mCap : ℕ) : DynamicMatchingHandleState n mCap :=
  { DynamicMatchingState.empty n with
    handles := fun _ => none
    handles_inj := fun _ _ _ h => nomatch h
    mem_edgeSet_iff := fun _ => by simp [DynamicMatchingState.empty] }

/-- Operations of handle-addressed fully dynamic `(3/2)`-approximate matching. -/
inductive DynamicMatchingOp (n mCap : ℕ) where
  | insertEdge (eid : Fin mCap) (e : UndirectedEdge n)
  | deleteEdge (eid : Fin mCap)
  | matchedMate (u : Fin n)
  | matchingSize
  deriving DecidableEq, Repr

/-- Result types of `DynamicMatchingOp`. -/
abbrev DynamicMatchingOp.Result {n mCap : ℕ} : DynamicMatchingOp n mCap → Type
  | .insertEdge _ _ => PUnit
  | .deleteEdge _ => PUnit
  | .matchedMate _ => Option (Fin n)
  | .matchingSize => ℕ

/-- Admissibility precondition for `DynamicMatchingOp`. -/
@[expose] def dynamicMatchingValid {n mCap : ℕ} (s : DynamicMatchingHandleState n mCap) :
    DynamicMatchingOp n mCap → Prop
  | .insertEdge eid e => s.handles eid = none ∧ e ∉ s.edgeSet
  | .deleteEdge eid => (s.handles eid).isSome
  | .matchedMate _ => True
  | .matchingSize => True

/-- Relational transition predicate for `DynamicMatchingOp` (allowing deterministic surrogate-swap
tie-breaking while requiring every output state to satisfy `no_len1_aug` and `no_len3_aug`). -/
@[expose] def dynamicMatchingStep {n mCap : ℕ} (s : DynamicMatchingHandleState n mCap) :
    (o : DynamicMatchingOp n mCap) → DynamicMatchingHandleState n mCap → o.Result → Prop
  | .insertEdge eid e, s', r =>
      s'.handles = Function.update s.handles eid (some e) ∧ r = PUnit.unit
  | .deleteEdge eid, s', r => s'.handles = Function.update s.handles eid none ∧ r = PUnit.unit
  | .matchedMate u, s', r => s' = s ∧ r = s.mate u
  | .matchingSize, s', r =>
      s' = s ∧ r = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2

/-- Canonical relational `StateTransitionSpec` for fully dynamic `(3/2)`-approximate matching. -/
@[expose] def dynamicMatchingSpec (n mCap : ℕ) : StateTransitionSpec where
  State := DynamicMatchingHandleState n mCap
  Op := DynamicMatchingOp n mCap
  Result := DynamicMatchingOp.Result
  valid := dynamicMatchingValid
  step := dynamicMatchingStep

/-! ### Neiman–Solomon Resource Bounds and Calling Convention -/

/-- Register count (`40`) of the Neiman-Solomon dynamic matching WordRAM machine. -/
abbrev rNS : ℕ := 40

/-- Arena space (`5 * n + 12 * mCap` words) for
`NeimanSolomon` on `WordRAM`: `5 * n` vertex words (`mate`, `deg`, `adjHead`, `freeHead`,
`vFree`), `2 * mCap` active-edge words (`activeEdges`, `edgePos`), and `10 * mCap` half-edge
words (`heTo`, `adjPrev`, `adjNext`, `freePrev`, `freeNext`). -/
@[expose, wram_arith] def neimanSolomonSpace (n mCap : ℕ) : ℕ := 5 * n + 12 * mCap

/-- Per-operation dynamic-edge-count amortized WordRAM instruction charge `O(√(|E| + 1))` for
`insertEdge` / `deleteEdge` (strictly independent of `n`) and `O(1)` worst-case for queries. -/
@[expose] def neimanSolomonCharge {n mCap : ℕ} (s : DynamicMatchingHandleState n mCap) :
    DynamicMatchingOp n mCap → ℕ
  | .insertEdge _ _ => 800 * (Nat.sqrt (2 * s.edgeSet.card + 2) + 4) + 2400
  | .deleteEdge _ => 800 * (Nat.sqrt (2 * s.edgeSet.card + 2) + 4) + 2400
  | .matchedMate _ => 10
  | .matchingSize => 8

/-- Standalone register argument encoding for `DynamicMatchingOp` in `neimanSolomonSubroutine`:
2-bit tag in registers `23..24` and operands in `25..27`. -/
@[expose] def neimanSolomonEncode {n mCap : ℕ} : DynamicMatchingOp n mCap → Fin rNS → ℕ
  | .matchingSize => fun _ => 0
  | .matchedMate u => fun i =>
      if i = ⟨24, by decide⟩ then 1 else if i = ⟨25, by decide⟩ then u.val else 0
  | .insertEdge eid e => fun i =>
      if i = ⟨23, by decide⟩ then 1 else if i = ⟨25, by decide⟩ then eid.val
      else if i = ⟨26, by decide⟩ then e.lo.val else if i = ⟨27, by decide⟩ then e.hi.val else 0
  | .deleteEdge eid => fun i =>
      if i = ⟨23, by decide⟩ then 1 else if i = ⟨24, by decide⟩ then 1
      else if i = ⟨25, by decide⟩ then eid.val else 0

/-- Register argument-matching predicate for inline `neimanSolomonSubroutine` calls. -/
@[expose] def neimanSolomonArgMatch {n mCap : ℕ} :
    DynamicMatchingOp n mCap → (Fin rNS → ℕ) → Prop
  | .matchingSize => fun regs => regs ⟨23, by decide⟩ = 0 ∧ regs ⟨24, by decide⟩ = 0
  | .matchedMate u => fun regs =>
      regs ⟨23, by decide⟩ = 0 ∧ regs ⟨24, by decide⟩ ≠ 0 ∧ regs ⟨25, by decide⟩ = u.val
  | .insertEdge eid e => fun regs =>
      regs ⟨23, by decide⟩ ≠ 0 ∧ regs ⟨24, by decide⟩ = 0 ∧ regs ⟨25, by decide⟩ = eid.val ∧
      regs ⟨26, by decide⟩ = e.lo.val ∧ regs ⟨27, by decide⟩ = e.hi.val
  | .deleteEdge eid => fun regs =>
      regs ⟨23, by decide⟩ ≠ 0 ∧ regs ⟨24, by decide⟩ ≠ 0 ∧ regs ⟨25, by decide⟩ = eid.val

/-- Output register decoder for `neimanSolomonSubroutine`: register `28`
(`neimanSolomonSubroutine.output`) returns the matching cardinality for `matchingSize` and `0` /
`v + 1` for `matchedMate`. -/
@[expose] def neimanSolomonDecode {n mCap : ℕ} :
    (o : DynamicMatchingOp n mCap) → (Fin rNS → ℕ) → Option o.Result
  | .insertEdge _ _, _ => some PUnit.unit
  | .deleteEdge _, _ => some PUnit.unit
  | .matchingSize, regs => some (regs ⟨28, by decide⟩)
  | .matchedMate _, regs =>
      if regs ⟨28, by decide⟩ = 0 then some none
      else if h : regs ⟨28, by decide⟩ - 1 < n then
        some (some ⟨regs ⟨28, by decide⟩ - 1, h⟩)
      else none

end Cslib.DataStructure.DynamicGraph
