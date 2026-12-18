/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmented

/-!
# Prefixes of augmented circuit DAGs

A `PureBuilder` appends nodes without inspecting the existing prefix. Its suffix and
return value depend only on the prefix length. This single invariant both transports
node lookups back through a construction and compares runs with different advice.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Circuits.Boolean.WireExpr

/-! ### Embedding a `DagState` inside a final `AugDag` -/

/-- `s.InDag D` means `D.nodes` extends `s.nodes` as a prefix. -/
def DagState.InDag (s : DagState) (D : AugDag) : Prop :=
  s.nodes.length ≤ D.nodes.length ∧ ∀ i < s.nodes.length, D.nodes[i]? = s.nodes[i]?

theorem DagState.inDag_toDag (s : DagState) (r : ℕ) : s.InDag (s.toDag r) :=
  ⟨le_rfl, fun _ _ => rfl⟩

theorem DagState.Extends.inDag {s₁ s₂ : DagState} {D : AugDag}
    (he : s₁.Extends s₂) (h : s₂.InDag D) : s₁.InDag D :=
  ⟨le_trans he.1 h.1, fun i hi => (h.2 i (lt_of_lt_of_le hi he.1)).trans (he.2 i hi)⟩

theorem DagState.inDag_push_getElem? {s : DagState} {x : AugNode} {D : AugDag}
    (h : (s.push x).1.InDag D) : D.nodes[(s.push x).2]? = some x :=
  (h.2 (s.push x).2 (push_lt s x)).trans (push_getElem?_self s x)

theorem DagState.inDag_push_lt {s : DagState} {x : AugNode} {D : AugDag}
    (h : (s.push x).1.InDag D) : (s.push x).2 < D.nodes.length :=
  lt_of_lt_of_le (push_lt s x) h.1

theorem DagState.inDag_push_prev {s : DagState} {x : AugNode} {D : AugDag}
    (h : (s.push x).1.InDag D) : s.InDag D :=
  (push_extends s x).inDag h

/-- Split a push in the enclosing DAG into its preceding prefix and the new node's lookup. -/
theorem DagState.InDag.of_push {s s' : DagState} {x : AugNode} {D : AugDag} {i : ℕ}
    (h : s'.InDag D) (hp : s.push x = (s', i)) :
    s.InDag D ∧ D.nodes[i]? = some x := by
  have h' : (s.push x).1.InDag D := by
    rw [hp]
    exact h
  refine ⟨inDag_push_prev h', ?_⟩
  simpa only [hp] using inDag_push_getElem? h'

/-- Read an earlier push while retaining the lookups already obtained for later pushes.
Applying `unpush` in program order yields the lookups in the same order. -/
theorem DagState.InDag.unpush {s s' : DagState} {x : AugNode} {D : AugDag} {i : ℕ} {P : Prop}
    (hp : s.push x = (s', i)) (rest : s'.InDag D ∧ P) :
    s.InDag D ∧ D.nodes[i]? = some x ∧ P := by
  obtain ⟨prev, node⟩ := rest.1.of_push hp
  exact ⟨prev, node, rest.2⟩

/-- `dag_pushes h [p₁, ..., pₙ]` combines consecutive push equations in builder order.
From membership `h` of the final state, it yields membership of the original state
and one node lookup per equation, in that order. -/
scoped syntax (name := dagPushes) "dag_pushes " term:max " [" term,+ "]" : term

macro_rules
  | `(dag_pushes $h [$p]) => `(DagState.InDag.of_push $h $p)
  | `(dag_pushes $h [$p, $ps,*]) => `(DagState.InDag.unpush $p (dag_pushes $h [$ps,*]))

/-! ### Pure `DagState` builders (`PureBuilder`) -/

/-- A builder appends a suffix and returns indices determined solely by the length
of the incoming node list. The prefix may contain either advice slice. -/
def PureBuilder {α : Type} (F : DagState → DagState × α) : Prop :=
  ∃ (tail : ℕ → List AugNode) (ret : ℕ → α),
    ∀ s : DagState, F s = (⟨s.nodes ++ tail s.nodes.length⟩, ret s.nodes.length)

theorem PureBuilder.extends {α : Type} {F : DagState → DagState × α}
    (hF : PureBuilder F) (s : DagState) : s.Extends (F s).1 := by
  obtain ⟨tF, rF, hFeq⟩ := hF
  rw [hFeq s]
  exact ⟨by simp, fun i hi => by simp [List.getElem?_append_left hi]⟩

theorem PureBuilder.inDag {α : Type} {F : DagState → DagState × α}
    (hF : PureBuilder F) {s t : DagState} {x : α} {D : AugDag}
    (heq : F s = (t, x)) (ht : t.InDag D) : s.InDag D :=
  (hF.extends s).inDag (by rw [heq]; exact ht)

-- A dummy prefix of the same length gives canonical witnesses for both functions.
theorem PureBuilder.of_eq {α : Type} {F : DagState → DagState × α}
    (h : ∀ s : DagState,
      let dummy : DagState := ⟨List.replicate s.nodes.length (.wire 0 0 idE)⟩
      F s =
      (⟨s.nodes ++ ((F dummy).1.nodes.drop s.nodes.length)⟩,
        (F dummy).2)) :
    PureBuilder F :=
  let dummy (m : ℕ) : DagState := ⟨List.replicate m (.wire 0 0 idE)⟩
  ⟨fun m => (F (dummy m)).1.nodes.drop m, fun m => (F (dummy m)).2, h⟩

private theorem drop_replicate_append (m : ℕ) (x : AugNode) (l : List AugNode) :
    (List.replicate m x ++ l).drop m = l :=
  List.drop_left' (List.length_replicate ..)

section

attribute [local simp] DagState.push drop_replicate_append

theorem PureBuilder.buildLayer (r n cmp : ℕ) :
    PureBuilder (fun s => s.buildLayer r n cmp) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildLayer]

theorem PureBuilder.buildHalves (a b n r l rt : ℕ) :
    PureBuilder (fun s => s.buildHalves a b n r l rt) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildHalves]

theorem PureBuilder.buildChain (inp a b n m r fst snd : ℕ) :
    PureBuilder (fun s => s.buildChain inp a b n m r fst snd) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildChain]

theorem PureBuilder.buildSortTraceAux (r cmpT cmpF : ℕ) :
    ∀ d, PureBuilder (fun s => DagState.buildSortTraceAux r cmpT cmpF d s)
  | 0 => by
    refine PureBuilder.of_eq fun s => ?_
    simp [DagState.buildSortTraceAux]
  | d + 1 => by
    obtain ⟨tail, ret, ih⟩ := PureBuilder.buildSortTraceAux r cmpT cmpF d
    -- Choose the suffix and return functions uniformly in the child indices,
    -- so every level can use the same equations for its layers, halves and chains.
    choose tLayer rLayer hLayer using PureBuilder.buildLayer
    choose tHalves rHalves hHalves using PureBuilder.buildHalves
    choose tChain rChain hChain using PureBuilder.buildChain
    refine PureBuilder.of_eq fun s => ?_
    simp [DagState.buildSortTraceAux, ih, hLayer, hHalves, hChain]

private theorem PureBuilder.buildSortTrace {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    PureBuilder (fun s => s.buildSortTrace key d) := by
  choose tail ret hsort using PureBuilder.buildSortTraceAux
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildSortTrace, hsort]

theorem PureBuilder.buildTraceCheck (d a w : ℕ) :
    PureBuilder (fun s => s.buildTraceCheck d a w) := by
  choose tSort rSort hSort using @PureBuilder.buildSortTrace
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildTraceCheck, DagState.buildBitonicSort, hSort]

theorem PureBuilder.buildUnlayer (r n sw : ℕ) :
    PureBuilder (fun s => s.buildUnlayer r n sw) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildUnlayer]

theorem PureBuilder.buildUnhalves (a b n r l rt : ℕ) :
    PureBuilder (fun s => s.buildUnhalves a b n r l rt) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildUnhalves]

theorem PureBuilder.buildUnchain (a b n r fst snd : ℕ) :
    PureBuilder (fun s => s.buildUnchain a b n r fst snd) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildUnchain]

theorem PureBuilder.buildUnsortAux (r sw : ℕ) :
    ∀ d, PureBuilder (fun s => DagState.buildUnsortAux r sw d s)
  | 0 => by
    refine PureBuilder.of_eq fun s => ?_
    simp [DagState.buildUnsortAux]
  | d + 1 => by
    obtain ⟨tail, ret, ih⟩ := PureBuilder.buildUnsortAux r sw d
    choose tUnlayer rUnlayer hUnlayer using PureBuilder.buildUnlayer
    choose tUnhalves rUnhalves hUnhalves using PureBuilder.buildUnhalves
    choose tUnchain rUnchain hUnchain using PureBuilder.buildUnchain
    refine PureBuilder.of_eq fun s => ?_
    simp [DagState.buildUnsortAux, ih, hUnlayer, hUnhalves, hUnchain]

theorem PureBuilder.buildUnsort (width d : ℕ) :
    PureBuilder (fun s => s.buildUnsort width d) := by
  choose tail ret hsort using PureBuilder.buildUnsortAux
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildUnsort, hsort]

theorem PureBuilder.buildBroadcast (count k width : ℕ) :
    PureBuilder (fun s => s.buildBroadcast count k width) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildBroadcast]

theorem PureBuilder.buildRouteValues (k d width : ℕ) :
    PureBuilder (fun s => s.buildRouteValues k d width) := by
  choose tSort rSort hSort using @PureBuilder.buildSortTrace
  choose tBroadcast rBroadcast hBroadcast using PureBuilder.buildBroadcast
  choose tUnsort rUnsort hUnsort using PureBuilder.buildUnsort
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildRouteValues, hSort, hBroadcast, hUnsort]

private theorem PureBuilder.buildShiftRows (D S t : ℕ) :
    PureBuilder (fun s => s.buildShiftRows D S t) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildShiftRows]

theorem PureBuilder.buildJoin (n t a b l r : ℕ) :
    PureBuilder (fun s => s.buildJoin n t a b l r) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildJoin]

theorem PureBuilder.buildPrepare (r w k t : ℕ) :
    PureBuilder (fun s => s.buildPrepare r w k t) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildPrepare]

theorem PureBuilder.buildFetchRowsRaw (w k ticks : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildFetchRowsRaw w k ticks L) := by
  choose tRoute rRoute hRoute using PureBuilder.buildRouteValues
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildFetchRowsRaw, DagState.buildFetchRaw, DagState.buildCompactLookupRaw,
    DagState.buildInstructionDecoder, hRoute]

theorem PureBuilder.buildJointRaw (r w : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildJointRaw r w L) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildJointRaw]

theorem PureBuilder.buildAfterFetch (a q n t rom c : ℕ) :
    PureBuilder (fun s => s.buildAfterFetch a q n t rom c) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildAfterFetch]

private theorem PureBuilder.buildActionClockRaw (r w k t : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildActionClockRaw r w k t L) := by
  choose tShift rShift hShift using PureBuilder.buildShiftRows
  choose tPrep rPrep hPrep using PureBuilder.buildPrepare
  choose tFetch rFetch hFetch using PureBuilder.buildFetchRowsRaw
  choose tJoint rJoint hJoint using PureBuilder.buildJointRaw
  choose tAfter rAfter hAfter using PureBuilder.buildAfterFetch
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildActionClockRaw, hShift, hPrep, hFetch, hJoint, hAfter]

theorem PureBuilder.buildRowAux (D S t : ℕ) :
    PureBuilder (fun s => s.buildRowAux D S t) := by
  choose tShift rShift hShift using PureBuilder.buildShiftRows
  choose tJoin rJoin hJoin using PureBuilder.buildJoin
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildRowAux, hShift, hJoin]

theorem PureBuilder.buildEventCircuitryRaw (r w k t : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s => s.buildEventCircuitryRaw r w k t L) := by
  choose tClock rClock hClock using PureBuilder.buildActionClockRaw
  choose tRow rRow hRow using PureBuilder.buildRowAux
  choose tJoin rJoin hJoin using PureBuilder.buildJoin
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildEventCircuitryRaw, hClock, hRow, hJoin, DagState.buildComparisonBankRaw,
    DagState.buildEmitRowRaw]

theorem PureBuilder.buildClockOutputs (x y n orig writ : ℕ) :
    PureBuilder (fun s => s.buildClockOutputs x y n orig writ) := by
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildClockOutputs]

theorem PureBuilder.buildAugmentedWriterCheck {a w : ℕ} (d u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (srcE : WireExpr) (base : ℕ) :
    PureBuilder (fun s => s.buildAugmentedWriterCheck d u n advice srcE base) := by
  choose tTrace rTrace hTrace using PureBuilder.buildTraceCheck
  refine PureBuilder.of_eq fun s => ?_
  simp [DagState.buildAugmentedWriterCheck, DagState.buildAugmentedReadCheck,
    DagState.buildAdviceTraceCheck, hTrace]

end

end Cslib.WordRAM.RegisterTrace.Compiler
