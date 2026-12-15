/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmented
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup
import all CslibFrontier.Computability.WordRAM.Trace.BatcherDescriptor

/-!
# Predecessor search and fanout bounds for circuit DAGs

This module proves bounds for `Dag.outPreimagesDesc`, `Dag.argPrevPredDesc` and
`Dag.argPrevDesc` through the sorting, routing, broadcast and trace-checking builders.

* Comparators and switches have distinct gate outputs and read every input wire.
* `buildSortTraceAux_argPrevPred` bounds the search budget by counting the comparator
  leaves that can intersect the support outside a contiguous interval of hits.
* `HitSearch` combines this guarantee with the gate-output invariant. Composition passes
  search through a right child whose outputs are all gates. The same argument covers
  bitonic sort, routing and trace checks without inspecting their gates again.
* The substitution sites use these bounds in `CircuitDagAugmentedDensity`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Circuits.Boolean.WireExpr Circuits.Boolean.Dag
open BitonicSort (arity mergeTraceSize sortTraceSize)
open Jobs PublicCount
open PairSweep.DescriptorRelocation (comparator)

/-- A valid cache records the sum of argument counts of the gates at each node. -/
theorem cacheArity {D : AugDag} {K : DagCache} (h : K.Valid D) (j : ℕ) :
    K.arity j = dagArity (D.code j).1 :=
  (h j).2.2.trans (Circuit.length_argSlots _)

private theorem dagArity_compCode (n : ℕ) (d c : List (Circuits.Boolean.Op × List ℕ) × List ℕ) :
    dagArity (Circuit.compCode n d c).1 = dagArity c.1 + dagArity d.1 := by
  rw [← length_argWires, argWires_compCode]
  simp

private theorem dagArity_replicateCode (n k : ℕ)
    (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ) :
    dagArity (Circuit.replicateCode n k code).1 = k * dagArity code.1 := by
  rw [← length_argWires, argWires_replicateCode]
  simp [List.length_flatMap]

private theorem dagArity_dagParallelCode (n p : ℕ)
    (a b : List (Circuits.Boolean.Op × List ℕ) × List ℕ) :
    dagArity (parallelCode n p a b).1 = dagArity a.1 + dagArity b.1 := by
  rw [← length_argWires, argWires_dagParallelCode]
  simp

private theorem cacheArity_wire {D : AugDag} {K : DagCache} (hD : D.ChildrenEarlier)
    (hK : K.Valid D) {i n m : ℕ} {f : WireExpr} (hx : D.nodes[i]? = some (.wire n m f)) :
    K.arity i = 0 := by
  rw [cacheArity hK i, hD.code_eq hx]
  simp [DagNode.eval, dagArity]

private theorem cacheArity_comp {D : AugDag} {K : DagCache} (hD : D.ChildrenEarlier)
    (hK : K.Valid D) {i n d c : ℕ} (hx : D.nodes[i]? = some (.comp n d c)) :
    K.arity i = K.arity c + K.arity d := by
  rw [cacheArity hK i, hD.code_eq hx, DagNode.eval, dagArity_compCode,
    cacheArity hK c, cacheArity hK d]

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

/-! ### Compositional invariants on a fixed well-formed `AugDag` -/

/-- Node `i` has `allGates = true` (every output wire is a gate wire). -/
def AllGatesTrue (D : AugDag) (i : ℕ) : Prop :=
  D.allGates.getD i false = true

/-- `outPreimagesDesc` on node `i` always returns `some os` with `os.length ≤ B`. -/
def OutPreBound (D : AugDag) (K : DagCache) (i B : ℕ) : Prop :=
  ∀ fuel w, i < fuel → fuel ≤ D.nodes.length →
    ∃ os, D.outPreimagesDesc K D.allGates fuel i w = some os ∧ os.length ≤ B

/-- `outPreimagesDesc` on node `i` returns `some os` with `os.length ≤ B` on input wires. -/
def OutPreInputBound (D : AugDag) (K : DagCache) (i B : ℕ) : Prop :=
  ∀ fuel w, i < fuel → fuel ≤ D.nodes.length → w < D.inputs i →
    ∃ os, D.outPreimagesDesc K D.allGates fuel i w = some os ∧ os.length ≤ B

/-- `argPrevDesc` on node `i` never returns `.unknown` and consumes at most `cost` steps of
`rem`. -/
def ArgPrevOk (D : AugDag) (K : DagCache) (budget i cost : ℕ) : Prop :=
  ∀ fuel rem w k, i < fuel → fuel ≤ D.nodes.length → cost ≤ rem →
    let res := D.argPrevDesc K D.allGates D.nodes.length budget fuel rem i w k
    res.1 ≠ .unknown ∧ rem - cost ≤ res.2

/-- Input-wire specialization of `ArgPrevOk` (holds for `w < D.inputs i`). -/
def InputArgPrevOk (D : AugDag) (K : DagCache) (budget i cost : ℕ) : Prop :=
  ∀ fuel rem w k, i < fuel → fuel ≤ D.nodes.length → w < D.inputs i → cost ≤ rem →
    let res := D.argPrevDesc K D.allGates D.nodes.length budget fuel rem i w k
    res.1 ≠ .unknown ∧ rem - cost ≤ res.2

theorem OutPreBound.mono {D : AugDag} {K : DagCache} {i B₁ B₂ : ℕ}
    (h : OutPreBound D K i B₁) (hle : B₁ ≤ B₂) : OutPreBound D K i B₂ := fun fuel w hf hfn => by
  obtain ⟨os, hos, hlen⟩ := h fuel w hf hfn
  exact ⟨os, hos, le_trans hlen hle⟩

theorem ArgPrevOk.mono {D : AugDag} {K : DagCache} {budget i c₁ c₂ : ℕ}
    (h : ArgPrevOk D K budget i c₁) (hle : c₁ ≤ c₂) : ArgPrevOk D K budget i c₂ :=
  fun fuel rem w k hf hfn hrem => by
    obtain ⟨hne, hge⟩ := h fuel rem w k hf hfn (le_trans hle hrem)
    exact ⟨hne, by omega⟩

theorem ArgPrevOk.toInput {D : AugDag} {K : DagCache} {budget i c : ℕ}
    (h : ArgPrevOk D K budget i c) : InputArgPrevOk D K budget i c :=
  fun fuel rem w k hf hfn _ hrem => h fuel rem w k hf hfn hrem

theorem InputArgPrevOk.mono {D : AugDag} {K : DagCache} {budget i c₁ c₂ : ℕ}
    (h : InputArgPrevOk D K budget i c₁) (hle : c₁ ≤ c₂) : InputArgPrevOk D K budget i c₂ :=
  fun fuel rem w k hf hfn hw hrem => by
    obtain ⟨hne, hge⟩ := h fuel rem w k hf hfn hw (le_trans hle hrem)
    exact ⟨hne, by omega⟩

/-! ### `AllGatesTrue` constructor lemmas -/

private theorem allGates_eval {D : AugDag} (hD : D.ChildrenEarlier) {i : ℕ} {x : AugNode}
    (hx : D.nodes[i]? = some x) :
    D.allGates.getD i false = x.allGatesStep (fun j => D.allGates.getD j false) := by
  rw [allGates_getD_eq_fold]
  rw [D.fold_of_getElem? DagNode.allGatesStep false hx (fun _ => hD.lt hx)
    (fun _ _ h => x.allGatesStep_congr h)]
  exact x.allGatesStep_congr fun j _ => (allGates_getD_eq_fold D j).symm

theorem allGates_leaf {D : AugDag} (hD : D.ChildrenEarlier) {i n : ℕ} {cd : RawCode}
    (hx : D.nodes[i]? = some (.leaf n cd)) (hall : ∀ w ∈ cd.2, n ≤ w) :
    AllGatesTrue D i := by
  unfold AllGatesTrue
  rw [allGates_eval hD hx]
  simp only [DagNode.allGatesStep, List.all_eq_true, decide_eq_true_eq]
  exact hall

theorem allGates_comp_left {D : AugDag} (hD : D.ChildrenEarlier) {i n d c : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hd : AllGatesTrue D d) :
    AllGatesTrue D i := by
  unfold AllGatesTrue at hd ⊢
  rw [allGates_eval hD hx]
  simp only [DagNode.allGatesStep, hd, Bool.true_or]

theorem allGates_comp_right {D : AugDag} (hD : D.ChildrenEarlier) {i n d c : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hc : AllGatesTrue D c) :
    AllGatesTrue D i := by
  unfold AllGatesTrue at hc ⊢
  rw [allGates_eval hD hx]
  simp only [DagNode.allGatesStep, hc, Bool.or_true]

theorem allGates_append {D : AugDag} (hD : D.ChildrenEarlier) {i n c d : ℕ}
    (hx : D.nodes[i]? = some (.append n c d)) (hc : AllGatesTrue D c) (hd : AllGatesTrue D d) :
    AllGatesTrue D i := by
  unfold AllGatesTrue at hc hd ⊢
  rw [allGates_eval hD hx]
  simp only [DagNode.allGatesStep, hc, hd, Bool.and_self]

theorem allGates_parallel {D : AugDag} (hD : D.ChildrenEarlier) {i n p a b : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b)) (ha : AllGatesTrue D a) (hb : AllGatesTrue D b) :
    AllGatesTrue D i := by
  unfold AllGatesTrue at ha hb ⊢
  rw [allGates_eval hD hx]
  simp only [DagNode.allGatesStep, ha, hb, Bool.and_self]

theorem allGates_replicate {D : AugDag} (hD : D.ChildrenEarlier) {i n k c : ℕ}
    (hx : D.nodes[i]? = some (.replicate n k c)) (hc : AllGatesTrue D c) :
    AllGatesTrue D i := by
  unfold AllGatesTrue at hc ⊢
  rw [allGates_eval hD hx]
  simp only [DagNode.allGatesStep, hc]

theorem allGates_propagate {D : AugDag} (hD : D.ChildrenEarlier) {i count : ℕ}
    (hx : D.nodes[i]? = some (.propagate count)) : AllGatesTrue D i := by
  unfold AllGatesTrue
  rw [allGates_eval hD hx]
  rfl

theorem allGates_pi {D : AugDag} (hD : D.ChildrenEarlier) {i n k : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.pi n k fam))
    (h : DagCodeFamilyPrev.outputsAllGates fam n k = true) : AllGatesTrue D i := by
  unfold AllGatesTrue
  rw [allGates_eval hD hx]
  exact h

theorem allGates_balanced {D : AugDag}
    (hD : D.ChildrenEarlier) {i n op unit k : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.balanced n op unit k fam))
    (h0 : k = 0 → AllGatesTrue D unit)
    (h1 : k = 1 → ∀ w ∈ (DagCodeFamily.member fam 0).2, n ≤ w)
    (h2 : 2 ≤ k → AllGatesTrue D op) : AllGatesTrue D i := by
  unfold AllGatesTrue at h0 h2 ⊢
  rw [allGates_eval hD hx]
  simp only [DagNode.allGatesStep]
  split_ifs with hk0 hk1
  · exact h0 hk0
  · simp only [List.all_eq_true, decide_eq_true_eq]
    exact h1 hk1
  · exact h2 (by omega)

/-! ### `OutPreBound` constructor lemmas -/

private theorem length_filter_range_le_one_of_nodup {l : List ℕ} (hnd : l.Nodup) (w : ℕ) :
    ((List.range l.length).filter fun o => l[o]? == some w).length ≤ 1 := by
  set xs := (List.range l.length).filter fun o => l[o]? == some w
  cases hxs : xs with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b rest =>
      have ha : a ∈ xs := by rw [hxs]; simp
      have hb : b ∈ xs := by rw [hxs]; simp
      have hndXs : xs.Nodup := List.nodup_range.filter _
      rw [hxs, List.nodup_cons] at hndXs
      have hne : a ≠ b := fun heq => hndXs.1 (by simp [heq])
      rw [List.mem_filter] at ha hb
      have halt : a < l.length := List.mem_range.1 ha.1
      have hblt : b < l.length := List.mem_range.1 hb.1
      have hae : l[a] = w := by simpa [List.getElem?_eq_getElem halt] using ha.2
      have hbe : l[b] = w := by simpa [List.getElem?_eq_getElem hblt] using hb.2
      have heq := (List.Nodup.getElem_inj_iff hnd).1 (hae.trans hbe.symm)
      exact absurd heq hne

theorem outPreBound_leaf {D : AugDag} {K : DagCache} {i n : ℕ} {cd : RawCode}
    (hx : D.nodes[i]? = some (.leaf n cd)) : OutPreBound D K i cd.2.length := by
  intro fuel w hf _
  cases fuel with
  | zero => omega
  | succ f =>
    refine ⟨(List.range cd.2.length).filter fun o => cd.2[o]? == some w,
      by simp [outPreimagesDesc, hx], ?_⟩
    exact (List.length_filter_le _ _).trans (by simp)

theorem outPreBound_leaf_nodup {D : AugDag} {K : DagCache} {i n : ℕ} {cd : RawCode}
    (hx : D.nodes[i]? = some (.leaf n cd)) (hnd : cd.2.Nodup) : OutPreBound D K i 1 := by
  intro fuel w hf _
  cases fuel with
  | zero => omega
  | succ f =>
    exact ⟨(List.range cd.2.length).filter fun o => cd.2[o]? == some w,
      by simp [outPreimagesDesc, hx], length_filter_range_le_one_of_nodup hnd w⟩

theorem outPreBound_wire {D : AugDag} {K : DagCache} {i n m : ℕ} {f : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m f)) (hnd : f.Nondeg) : OutPreBound D K i f.fanout := by
  intro fuel w hf _
  cases fuel with
  | zero => omega
  | succ f' =>
    exact ⟨f.preimages w m, by simp [outPreimagesDesc, hx], f.length_preimages_le hnd w m⟩

theorem outPreInputBound_subst {D : AugDag} {K : DagCache} {i n m : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) (hnd : ρ.Nondeg) :
    OutPreInputBound D K i ρ.fanout := by
  intro fuel w hf _ hw
  rw [D.inputs_of_getElem? hx, DagNode.inputs] at hw
  cases fuel with
  | zero => omega
  | succ f' =>
    exact ⟨ρ.preimages w m, by simp [outPreimagesDesc, hx, hw], ρ.length_preimages_le hnd w m⟩

theorem outPreBound_propagate {D : AugDag} {K : DagCache} {i count : ℕ}
    (hx : D.nodes[i]? = some (.propagate count)) : OutPreBound D K i 1 := by
  intro fuel w hf _
  cases fuel with
  | zero => omega
  | succ f' =>
    unfold outPreimagesDesc
    rw [hx]; dsimp only
    split_ifs <;> exact ⟨_, rfl, by simp⟩

theorem outPreBound_append_disj {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n c d Bc Bd : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hc : OutPreBound D K c Bc) (hd : OutPreBound D K d Bd)
    (hdisj : ∀ w < n, (∀ o : ℕ, (D.code c).2[o]? ≠ some w) ∨
      (∀ o : ℕ, (D.code d).2[o]? ≠ some w)) :
    OutPreBound D K i (max Bc Bd) := by
  intro fuel w hf hfn
  cases fuel with
  | zero => omega
  | succ f =>
    have hclt : c < f := by have := hD.lt hx (j := c) (by simp [DagNode.children]); omega
    have hdlt : d < f := by have := hD.lt hx (j := d) (by simp [DagNode.children]); omega
    have hfn' : f ≤ D.nodes.length := by omega
    obtain ⟨hcn, _⟩ := hB.2.2.1 i n c d hx
    obtain ⟨osL, hL, hlL⟩ := hc f w hclt hfn'
    have empty {j : ℕ} {os : List ℕ} (hj : j < f)
        (he : D.outPreimagesDesc K D.allGates f j w = some os)
        (hmiss : ∀ o : ℕ, (D.code j).2[o]? ≠ some w) : os = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro o ho
      exact hmiss o ((outPreimagesDesc_spec hD hB hK f j hj w os he o).1 ho).2
    unfold outPreimagesDesc
    rw [hx]; dsimp only; rw [hL]
    split_ifs with h1 h2
    · obtain ⟨osR, hR, hlR⟩ := hd f w hdlt hfn'
      rw [hR]
      rcases hdisj w h1 with hLnone | hRnone
      · rw [empty hclt hL hLnone]
        exact ⟨_, rfl, by simp; omega⟩
      · rw [empty hdlt hR hRnone]
        exact ⟨_, rfl, by simp; omega⟩
    · exact ⟨_, rfl, by simp; omega⟩
    · obtain ⟨osR, hR, hlR⟩ := hd f (w - K.size c) hdlt hfn'
      have hmiss (o : ℕ) (ho : (D.code c).2[o]? = some w) : False := by
        have hcb := (hB.1 c).2 w (List.mem_of_getElem? ho)
        rw [← (hK c).1] at hcb
        omega
      rw [hR, empty hclt hL hmiss]
      exact ⟨_, rfl, by simp; omega⟩

theorem outPreBound_append_allGates {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n c d Bc Bd : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hAGc : AllGatesTrue D c) (hAGd : AllGatesTrue D d)
    (hc : OutPreBound D K c Bc) (hd : OutPreBound D K d Bd) :
    OutPreBound D K i (max Bc Bd) := by
  refine outPreBound_append_disj hD hB hK hx hc hd ?_
  intro w hw
  left
  intro o ho
  have hge := allGates_spec hD hB i (allGates_append hD hx hAGc hAGd) w
  rw [D.inputs_of_getElem? hx, DagNode.inputs, hD.code_eq hx] at hge
  exact hw.not_ge (hge (List.mem_append_left _ (List.mem_of_getElem? ho)))

theorem outPreBound_append {D : AugDag} (hD : D.ChildrenEarlier) {K : DagCache} {i n c d Bc Bd : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hc : OutPreBound D K c Bc) (hd : OutPreBound D K d Bd) :
    OutPreBound D K i (Bc + Bd) := by
  intro fuel w hf hfn
  cases fuel with
  | zero => omega
  | succ f =>
    have hclt : c < f := by have := hD.lt hx (j := c) (by simp [DagNode.children]); omega
    have hdlt : d < f := by have := hD.lt hx (j := d) (by simp [DagNode.children]); omega
    have hfn' : f ≤ D.nodes.length := by omega
    obtain ⟨osL, hL, hlL⟩ := hc f w hclt hfn'
    unfold outPreimagesDesc
    rw [hx]; dsimp only; rw [hL]
    split_ifs with h1 h2
    · obtain ⟨osR, hR, hlR⟩ := hd f w hdlt hfn'
      rw [hR]; exact ⟨_, rfl, by simp; omega⟩
    · exact ⟨_, rfl, by simp; omega⟩
    · obtain ⟨osR, hR, hlR⟩ := hd f (w - K.size c) hdlt hfn'
      rw [hR]; exact ⟨_, rfl, by simp; omega⟩

theorem outPreBound_parallel {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} {i n p a b Ba Bb : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (ha : OutPreBound D K a Ba) (hb : OutPreBound D K b Bb) :
    OutPreBound D K i (max Ba Bb) := by
  intro fuel w hf hfn
  cases fuel with
  | zero => omega
  | succ f =>
    have halt : a < f := by have := hD.lt hx (j := a) (by simp [DagNode.children]); omega
    have hblt : b < f := by have := hD.lt hx (j := b) (by simp [DagNode.children]); omega
    have hfn' : f ≤ D.nodes.length := by omega
    unfold outPreimagesDesc
    rw [hx]; dsimp only
    split_ifs
    · obtain ⟨os, h, hl⟩ := ha f w halt hfn'
      exact ⟨os, h, le_trans hl (le_max_left _ _)⟩
    · obtain ⟨os, h, hl⟩ := hb f (w - n) hblt hfn'
      rw [h]; exact ⟨_, rfl, by simp; omega⟩
    · obtain ⟨os, h, hl⟩ := ha f (w - p) halt hfn'
      exact ⟨os, h, le_trans hl (le_max_left _ _)⟩
    · obtain ⟨os, h, hl⟩ := hb f (w - (n + K.size a)) hblt hfn'
      rw [h]; exact ⟨_, rfl, by simp; omega⟩

theorem outPreBound_replicate {D : AugDag} (hD : D.ChildrenEarlier) {K : DagCache} {i n k c Bc : ℕ}
    (hx : D.nodes[i]? = some (.replicate n k c)) (hc : OutPreBound D K c Bc) :
    OutPreBound D K i Bc := by
  intro fuel w hf hfn
  cases fuel with
  | zero => omega
  | succ f =>
    have hclt : c < f := by have := hD.lt hx (j := c) (by simp [DagNode.children]); omega
    have hfn' : f ≤ D.nodes.length := by omega
    unfold outPreimagesDesc
    rw [hx]; dsimp only
    split_ifs
    · exact ⟨[], rfl, Nat.zero_le _⟩
    · obtain ⟨os, h, hl⟩ := hc f (w % n) hclt hfn'
      rw [h]; exact ⟨_, rfl, by simpa using hl⟩
    · obtain ⟨os, h, hl⟩ := hc f (n + (w - k * n) % K.size c) hclt hfn'
      rw [h]; exact ⟨_, rfl, by simpa using hl⟩
    · exact ⟨[], rfl, Nat.zero_le _⟩

private theorem outPreimagesCollect_bound {f : ℕ → Option (List ℕ)} {B : ℕ}
    (hf : ∀ o, ∃ xs, f o = some xs ∧ xs.length ≤ B) :
    ∀ os : List ℕ, ∃ ys, outPreimagesCollect f os = some ys ∧ ys.length ≤ os.length * B
  | [] => ⟨[], rfl, by simp⟩
  | o :: rest => by
    obtain ⟨xs, hxs, hxl⟩ := hf o
    obtain ⟨ys, hys, hyl⟩ := outPreimagesCollect_bound hf rest
    refine ⟨xs ++ ys, by simp [outPreimagesCollect, hxs, hys], ?_⟩
    simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem outPreBound_comp_allGates {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} {i n d c Bd : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hAG : AllGatesTrue D d) (hd : OutPreBound D K d Bd) :
    OutPreBound D K i Bd := by
  intro fuel w hf hfn
  cases fuel with
  | zero => omega
  | succ f =>
    have hdlt : d < f := by have := hD.lt hx (j := d) (by simp [DagNode.children]); omega
    have hfn' : f ≤ D.nodes.length := by omega
    unfold outPreimagesDesc
    rw [hx]; dsimp only
    split_ifs
    · exact hd f (K.outputCount c + (w - (n + K.size c))) hdlt hfn'
    · exact ⟨[], rfl, Nat.zero_le _⟩
    · exact absurd hAG (by assumption)

theorem outPreBound_comp {D : AugDag} (hD : D.ChildrenEarlier) {K : DagCache} {i n d c Bc Bd : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hc : OutPreBound D K c Bc) (hd : OutPreBound D K d Bd) :
    OutPreBound D K i (max Bd (Bc * Bd)) := by
  intro fuel w hf hfn
  cases fuel with
  | zero => omega
  | succ f =>
    have hdlt : d < f := by have := hD.lt hx (j := d) (by simp [DagNode.children]); omega
    have hclt : c < f := by have := hD.lt hx (j := c) (by simp [DagNode.children]); omega
    have hfn' : f ≤ D.nodes.length := by omega
    unfold outPreimagesDesc
    rw [hx]; dsimp only
    split_ifs
    · obtain ⟨os, h, hl⟩ := hd f (K.outputCount c + (w - (n + K.size c))) hdlt hfn'
      exact ⟨os, h, le_trans hl (le_max_left _ _)⟩
    · exact ⟨[], rfl, Nat.zero_le _⟩
    · obtain ⟨os, hos, hlC⟩ := hc f w hclt hfn'
      rw [hos]; dsimp only
      obtain ⟨ys, hys, hlY⟩ := outPreimagesCollect_bound (fun o => hd f o hdlt hfn') os
      rw [hys]; simp only [Option.map_some]
      refine ⟨ys.dedup, rfl, ?_⟩
      exact (List.dedup_sublist _).length_le.trans
        (hlY.trans ((Nat.mul_le_mul_right Bd hlC).trans (le_max_right _ _)))

private theorem length_flatMap_le_mul {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    omega

theorem outPreBound_pi_one_output {D : AugDag} {K : DagCache} {i n k B : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.pi n k fam))
    (hout : ∀ t, (DagCodeFamily.member fam t).2.length = 1)
    (hin : ∀ w < n, (DagCodeFamilyPrev.inputMembers fam n k w).length ≤ B) :
    OutPreBound D K i (max 1 B) := by
  intro fuel w hf _
  cases fuel with
  | zero => omega
  | succ f =>
    unfold outPreimagesDesc
    rw [hx]; dsimp only
    split_ifs with h1 h2
    · refine ⟨_, rfl, ?_⟩
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans
        (by rw [List.length_range, hout]; exact le_max_left _ _)
    · exact ⟨[], rfl, Nat.zero_le _⟩
    · refine ⟨_, rfl, ?_⟩
      refine (List.dedup_sublist _).length_le.trans ?_
      set ts := (DagCodeFamilyPrev.inputMembers fam n k w).filter (· < k)
      have hlen : (ts.flatMap fun t =>
          let outOff := memberOutputSum fam t
          let outs := (DagCodeFamily.member fam t).2
          ((List.range outs.length).filter fun r => outs[r]? == some w).map (outOff + ·)).length ≤
          ts.length * 1 := by
        refine length_flatMap_le_mul ts _ 1 fun t _ => ?_
        simp only [List.length_map]
        exact (List.length_filter_le _ _).trans (by rw [List.length_range, hout])
      exact hlen.trans (by
        rw [Nat.mul_one]
        exact (List.length_filter_le _ _).trans ((hin w (by omega)).trans (le_max_right _ _)))

theorem outPreBound_pi_allGates_one {D : AugDag} {K : DagCache} {i n k : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.pi n k fam))
    (hAG : DagCodeFamilyPrev.outputsAllGates fam n k = true)
    (hout : ∀ t, (DagCodeFamily.member fam t).2.length = 1) :
    OutPreBound D K i 1 := by
  intro fuel w hf _
  cases fuel with
  | zero => omega
  | succ f =>
    unfold outPreimagesDesc
    rw [hx]; dsimp only
    split_ifs with h1 h2
    · refine ⟨_, rfl, ?_⟩
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_range, hout])
    · exact ⟨[], rfl, Nat.zero_le _⟩
    · refine ⟨_, rfl, ?_⟩
      refine (List.dedup_sublist _).length_le.trans ?_
      set ts := (DagCodeFamilyPrev.inputMembers fam n k w).filter (· < k)
      have hnil : (ts.flatMap fun t =>
          let outOff := memberOutputSum fam t
          let outs := (DagCodeFamily.member fam t).2
          ((List.range outs.length).filter fun r => outs[r]? == some w).map (outOff + ·)) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro t ht
        have htk : t < k := of_decide_eq_true (List.mem_filter.1 ht).2
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro r _
        simp only [beq_iff_eq]
        intro heq
        have hge := DagCodeFamilyPrev.outputsAllGates_spec fam n k hAG t htk w
          (List.mem_of_getElem? heq)
        omega
      rw [hnil]; simp

theorem outPreBound_balanced_pos {D : AugDag} {K : DagCache}
    {i n op unit k : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.balanced n op unit k fam)) (hk : 1 ≤ k)
    (hop : K.outputCount op = 1) (hi : K.outputCount i = 1) :
    OutPreBound D K i 1 := by
  intro fuel w hf _
  cases fuel with
  | zero => omega
  | succ f =>
    unfold outPreimagesDesc
    rw [hx]; dsimp only
    rw [ite_eq_right (by omega)]
    refine ⟨_, rfl, ?_⟩
    refine (List.length_filter_le _ _).trans ?_
    split_ifs <;> simp [hop, hi]

/-! ### `ArgPrevOk` constructor lemmas -/

-- All constructor bounds have positive cost. A zero prefix therefore
-- finishes with a miss, before the machine examines the node.
private theorem argPrevDesc_of_pos {D : AugDag} {K : DagCache}
    {budget i cost fuel rem w k : ℕ} (hcost : 1 ≤ cost)
    (hf : i < fuel) (hfn : fuel ≤ D.nodes.length) (hr : cost ≤ rem)
    (step : ∀ fl r, i ≤ fl → fl + 1 ≤ D.nodes.length → fl ≤ D.nodes.length →
      cost ≤ r + 1 → k ≠ 0 →
      let res := D.argPrevDesc K D.allGates D.nodes.length budget (fl + 1) (r + 1) i w k
      res.1 ≠ .unknown ∧ r + 1 - cost ≤ res.2) :
    let res := D.argPrevDesc K D.allGates D.nodes.length budget fuel rem i w k
    res.1 ≠ .unknown ∧ rem - cost ≤ res.2 := by
  obtain _ | fl := fuel
  · omega
  obtain _ | r := rem
  · omega
  by_cases hk : k = 0
  · simp only [argPrevDesc, hk, ↓reduceIte]
    exact ⟨by simp, by omega⟩
  · exact step fl r (Nat.le_of_lt_succ hf) hfn (by omega) hr hk

private theorem prevResult_ofOption_ne_unknown (o : Option ℕ) :
    PrevResult.ofOption o ≠ .unknown := by
  cases o <;> simp [PrevResult.ofOption]

theorem argPrevOk_leaf {D : AugDag} {K : DagCache} {budget i n : ℕ} {cd : RawCode}
    (hx : D.nodes[i]? = some (.leaf n cd)) : ArgPrevOk D K budget i 1 :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos le_rfl hi hlen hcost fun fl r _ _ _ _ hk => by
      simp only [argPrevDesc, hk, ↓reduceIte, hx]
      exact ⟨prevResult_ofOption_ne_unknown _, le_rfl⟩

theorem argPrevOk_wire {D : AugDag} {K : DagCache} {budget i n m : ℕ} {f : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m f)) : ArgPrevOk D K budget i 1 :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos le_rfl hi hlen hcost fun fl r _ _ _ _ hk => by
      simp [argPrevDesc, hk, hx]

theorem argPrevOk_subst {D : AugDag} {K : DagCache} {budget i n m : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) : ArgPrevOk D K budget i 1 :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos le_rfl hi hlen hcost fun fl r _ _ _ _ hk => by
      simp [argPrevDesc, hk, hx]

theorem argPrevOk_propagate {D : AugDag} {K : DagCache} {budget i count : ℕ}
    (hx : D.nodes[i]? = some (.propagate count)) : ArgPrevOk D K budget i 1 :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos le_rfl hi hlen hcost fun fl r _ _ _ _ hk => by
      simp only [argPrevDesc, hk, ↓reduceIte, hx]
      exact ⟨prevResult_ofOption_ne_unknown _, le_rfl⟩

theorem argPrevOk_pi {D : AugDag} {K : DagCache} {budget i n m : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.pi n m fam)) : ArgPrevOk D K budget i 1 :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos le_rfl hi hlen hcost fun fl r _ _ _ _ hk => by
      simp only [argPrevDesc, hk, ↓reduceIte, hx]
      split_ifs <;> exact ⟨by simp [prevResult_ofOption_ne_unknown], le_rfl⟩

private theorem prevResult_shift_ne_unknown {r : PrevResult} (off : ℕ) (h : r ≠ .unknown) :
    r.shift off ≠ .unknown := by
  cases r with
  | hit _ => simp [PrevResult.shift]
  | miss => simp [PrevResult.shift]
  | unknown => exact absurd rfl h

theorem argPrevOk_append {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} {budget i n c d Cc Cd : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hc : ArgPrevOk D K budget c Cc) (hd : ArgPrevOk D K budget d Cd) :
    ArgPrevOk D K budget i (1 + Cc + Cd) :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      have hclt : c < fl := (hD.lt hx (j := c) (by simp [DagNode.children])).trans_le hf
      have hdlt : d < fl := (hD.lt hx (j := d) (by simp [DagNode.children])).trans_le hf
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx]
        split_ifs with h1 h2 hk1 hk2
        · obtain ⟨hne, hge⟩ := hc fl r w (min k (K.arity c)) hclt hfn' (by omega)
          exact ⟨hne, by omega⟩
        · exact ⟨by simp, by omega⟩
        · obtain ⟨hne, hge⟩ := hd fl r (w - K.size c) (k - K.arity c) hdlt hfn' (by omega)
          exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩
        · obtain ⟨hne, hge⟩ := hc fl r w k hclt hfn' (by omega)
          exact ⟨hne, by omega⟩
        · have hDres := hd fl r w (k - K.arity c) hdlt hfn' (by omega)
          cases hres : D.argPrevDesc K D.allGates D.nodes.length budget fl r d w (k - K.arity c)
          with
          | mk rD rem1 =>
            rw [hres] at hDres
            cases rD with
            | hit j => dsimp only; exact ⟨by simp, by omega⟩
            | unknown => exact absurd rfl hDres.1
            | miss =>
              dsimp only
              obtain ⟨hneC, hgeC⟩ := hc fl rem1 w (K.arity c) hclt hfn' (by omega)
              exact ⟨hneC, by omega⟩

theorem argPrevOk_parallel {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} {budget i n p a b Ca Cb : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (ha : ArgPrevOk D K budget a Ca) (hb : ArgPrevOk D K budget b Cb) :
    ArgPrevOk D K budget i (1 + max Ca Cb) :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      have halt : a < fl := (hD.lt hx (j := a) (by simp [DagNode.children])).trans_le hf
      have hblt : b < fl := (hD.lt hx (j := b) (by simp [DagNode.children])).trans_le hf
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx]
        split_ifs
        · obtain ⟨hne, hge⟩ := ha fl r w (min k (K.arity a)) halt hfn' (by omega)
          exact ⟨hne, by omega⟩
        · exact ⟨by simp, by omega⟩
        · obtain ⟨hne, hge⟩ := hb fl r (w - n) (k - K.arity a) hblt hfn' (by omega)
          exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩
        · obtain ⟨hne, hge⟩ := ha fl r (w - p) (min k (K.arity a)) halt hfn' (by omega)
          exact ⟨hne, by omega⟩
        · exact ⟨by simp, by omega⟩
        · obtain ⟨hne, hge⟩ := hb fl r (w - n - K.size a) (k - K.arity a) hblt hfn' (by omega)
          exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩

theorem inputArgPrevOk_parallel {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} {budget i n p a b Ca Cb : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (haIn : D.inputs a = n) (hbIn : D.inputs b = p)
    (ha : InputArgPrevOk D K budget a Ca) (hb : InputArgPrevOk D K budget b Cb) :
    InputArgPrevOk D K budget i (1 + max Ca Cb) :=
  fun fuel rem w k hi hlen hw hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      rw [D.inputs_of_getElem? hx, DagNode.inputs] at hw
      have halt : a < fl := (hD.lt hx (j := a) (by simp [DagNode.children])).trans_le hf
      have hblt : b < fl := (hD.lt hx (j := b) (by simp [DagNode.children])).trans_le hf
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx]
        by_cases h1 : w < n
        · rw [ite_eq_left h1]
          obtain ⟨hne, hge⟩ := ha fl r w (min k (K.arity a)) halt hfn' (by omega) (by omega)
          exact ⟨hne, by omega⟩
        · rw [ite_eq_right h1, ite_eq_left hw]
          by_cases hk : k ≤ K.arity a
          · rw [ite_eq_left hk]; exact ⟨by simp, by omega⟩
          · rw [ite_eq_right hk]
            obtain ⟨hne, hge⟩ :=
              hb fl r (w - n) (k - K.arity a) hblt hfn' (by omega) (by omega)
            exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩

theorem argPrevOk_replicate {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} {budget i n m c Cc : ℕ}
    (hx : D.nodes[i]? = some (.replicate n m c)) (hc : ArgPrevOk D K budget c Cc) :
    ArgPrevOk D K budget i (1 + Cc) :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      have hclt : c < fl := (hD.lt hx (j := c) (by simp [DagNode.children])).trans_le hf
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx]
        split_ifs
        · exact ⟨by simp, by omega⟩
        · exact ⟨by simp, by omega⟩
        · exact ⟨by simp, by omega⟩
        · obtain ⟨hne, hge⟩ := hc fl r (w % n) _ hclt hfn' (by omega)
          exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩
        · exact ⟨by simp, by omega⟩
        · exact ⟨by simp, by omega⟩
        · obtain ⟨hne, hge⟩ := hc fl r (n + (w - m * n) % K.size c) _ hclt hfn' (by omega)
          exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩

theorem inputArgPrevOk_replicate {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} {budget i n m c Cc : ℕ}
    (hx : D.nodes[i]? = some (.replicate n m c)) (hcIn : D.inputs c = n)
    (hc : InputArgPrevOk D K budget c Cc) :
    InputArgPrevOk D K budget i (1 + Cc) :=
  fun fuel rem w k hi hlen hw hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      rw [D.inputs_of_getElem? hx, DagNode.inputs] at hw
      have hclt : c < fl := (hD.lt hx (j := c) (by simp [DagNode.children])).trans_le hf
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx]
        by_cases h0 : K.arity c = 0 ∨ m = 0
        · rw [ite_eq_left h0]; exact ⟨by simp, by omega⟩
        · rw [ite_eq_right h0, ite_eq_left hw]
          by_cases hn0 : n = 0
          · rw [ite_eq_left hn0]; exact ⟨by simp, by omega⟩
          · rw [ite_eq_right hn0]
            by_cases hkq : k ≤ w / n * K.arity c
            · rw [ite_eq_left hkq]; exact ⟨by simp, by omega⟩
            · rw [ite_eq_right hkq]
              have hmod : w % n < D.inputs c := hcIn ▸ Nat.mod_lt w (by omega)
              obtain ⟨hne, hge⟩ := hc fl r (w % n) _ hclt hfn' hmod (by omega)
              exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩

-- The search step only needs to be correct on the wires it visits.
private theorem argPrevList_ok_of_mem {step : ℕ → ℕ → PrevResult × ℕ} {C : ℕ}
    (os : List ℕ) (rem : ℕ)
    (hstep : ∀ r o, o ∈ os → C ≤ r → (step r o).1 ≠ .unknown ∧ r - C ≤ (step r o).2)
    (hrem : os.length * C ≤ rem) :
    (argPrevList step rem os).1 ≠ .unknown ∧ rem - os.length * C ≤ (argPrevList step rem os).2 := by
  induction os generalizing rem with
  | nil => simp [argPrevList]
  | cons o rest ih =>
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hrem ⊢
    obtain ⟨ho, hcost⟩ := hstep rem o List.mem_cons_self (by omega)
    obtain ⟨ht, hrest⟩ := ih (step rem o).2
      (fun r x hx => hstep r x (List.mem_cons_of_mem _ hx)) (by omega)
    have hmax {a b : PrevResult} (ha : a ≠ .unknown) (hb : b ≠ .unknown) :
        a.max b ≠ .unknown := by
      cases a <;> cases b <;> simp_all [PrevResult.max]
    exact ⟨hmax ho ht, le_trans (by omega) hrest⟩

private theorem argPrevList_ok {step : ℕ → ℕ → PrevResult × ℕ} {C : ℕ}
    (hstep : ∀ r o, C ≤ r → (step r o).1 ≠ .unknown ∧ r - C ≤ (step r o).2) :
    ∀ (os : List ℕ) (rem : ℕ), os.length * C ≤ rem →
      (argPrevList step rem os).1 ≠ .unknown ∧ rem - os.length * C ≤ (argPrevList step rem os).2 :=
  fun os rem => argPrevList_ok_of_mem os rem (fun r o _ => hstep r o)

theorem argPrevOk_comp_outPre {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache}
    (hK : K.Valid D) {budget i n d c Bc Cc Cd CdIn : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hPre : OutPreBound D K c Bc)
    (hc : ArgPrevOk D K budget c Cc)
    (hd : ArgPrevOk D K budget d Cd)
    (hdIn : InputArgPrevOk D K budget d CdIn) :
    ArgPrevOk D K budget i (1 + max Cd (Bc * CdIn + Cc)) :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      have hclt : c < fl := (hD.lt hx (j := c) (by simp [DagNode.children])).trans_le hf
      have hdlt : d < fl := (hD.lt hx (j := d) (by simp [DagNode.children])).trans_le hf
      have hdInputs : D.inputs d = (D.code c).2.length := (hB.2.1 i n d c hx).2
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx]
        split_ifs with h1 hk1 hk2
        · exact ⟨by simp, by omega⟩
        · obtain ⟨hne, hge⟩ := hd fl r (K.outputCount c + (w - (n + K.size c))) (k - K.arity c)
            hdlt hfn' (by omega)
          exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩
        · obtain ⟨hne, hge⟩ := hc fl r w k hclt hfn' (by omega)
          exact ⟨hne, by omega⟩
        · obtain ⟨os, hos, hlen⟩ := hPre fl w hclt hfn'
          have hspec := outPreimagesDesc_spec hD hB hK fl c hclt w os hos
          rw [hos]
          cases os with
          | nil =>
            dsimp only
            obtain ⟨hne, hge⟩ := hc fl r w (K.arity c) hclt hfn' (by omega)
            exact ⟨hne, by omega⟩
          | cons o os' =>
            dsimp only
            have hstep : ∀ (r' o' : ℕ), o' ∈ o :: os' → CdIn ≤ r' →
                (D.argPrevDesc K D.allGates D.nodes.length budget fl r' d o' (k - K.arity c)).1 ≠
                  .unknown ∧
                r' - CdIn ≤
                  (D.argPrevDesc K D.allGates D.nodes.length budget fl r' d o' (k - K.arity c)).2 :=
              fun r' o' ho' hr' => by
                have holt : o' < D.inputs d := by rw [hdInputs]; exact ((hspec o').1 ho').1
                exact hdIn fl r' o' (k - K.arity c) hdlt hfn' holt hr'
            have hmul : (o :: os').length * CdIn ≤ Bc * CdIn := Nat.mul_le_mul_right CdIn hlen
            have hL := argPrevList_ok_of_mem (o :: os') r hstep (by omega)
            cases hlres : argPrevList _ r (o :: os') with
            | mk rL rem1 =>
              rw [hlres] at hL
              cases rL with
              | hit j => dsimp only; exact ⟨by simp, by omega⟩
              | unknown => exact absurd rfl hL.1
              | miss =>
                dsimp only
                obtain ⟨hneC, hgeC⟩ := hc fl rem1 w (K.arity c) hclt hfn' (by omega)
                exact ⟨hneC, by omega⟩

theorem inputArgPrevOk_comp_allGates {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget i n d c CcIn : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hAGc : AllGatesTrue D c) (hPreC : OutPreBound D K c 1)
    (hcIn : InputArgPrevOk D K budget c CcIn) :
    InputArgPrevOk D K budget i (1 + CcIn) :=
  fun fuel rem w k hi hlen hw hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      rw [D.inputs_of_getElem? hx, DagNode.inputs] at hw
      have hcn : D.inputs c = n := (hB.2.1 i n d c hx).1
      have hclt : c < fl := (hD.lt hx (j := c) (by simp [DagNode.children])).trans_le hf
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx]
        have hnotge : ¬ n + K.size c ≤ w := by omega
        rw [ite_eq_right hnotge]
        by_cases hk : k ≤ K.arity c
        · rw [ite_eq_left hk]
          obtain ⟨hne, hge⟩ := hcIn fl r w k hclt hfn' (hcn ▸ hw) (by omega)
          exact ⟨hne, by omega⟩
        · rw [ite_eq_right hk]
          obtain ⟨os, hos, _⟩ := hPreC fl w hclt hfn'
          have hspec := outPreimagesDesc_spec hD hB hK fl c hclt w os hos
          have hnil : os = [] := by
            cases os with
            | nil => rfl
            | cons o rest =>
              have hmem := (hspec o).1 List.mem_cons_self
              have hge := allGates_spec hD hB c hAGc w (List.mem_of_getElem? hmem.2)
              omega
          rw [hos, hnil]; dsimp only
          obtain ⟨hne, hge⟩ := hcIn fl r w (K.arity c) hclt hfn' (hcn ▸ hw) (by omega)
          exact ⟨hne, by omega⟩

theorem argPrevOk_comp_subst {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache}
    (hK : K.Valid D) {budget i n m d c Cd CdIn : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hxc : D.nodes[c]? = some (.subst n m ρ)) (hnd : ρ.Nondeg)
    (hd : ArgPrevOk D K budget d Cd)
    (hdIn : InputArgPrevOk D K budget d CdIn)
    (hPred : ∀ fuel w k, i < fuel → fuel ≤ D.nodes.length → n ≤ w → w < n + 2 →
      let sup := D.outSupportDesc K (fuel - 1) c w
      D.argPrevPredDesc K D.allGates D.nodes.length (fuel - 1) budget d [.out c none] w
        sup.1 sup.2 k ≠ .unknown) :
    ArgPrevOk D K budget i (1 + max Cd (ρ.fanout * CdIn + 1)) :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      have hclt : c < fl := (hD.lt hx (j := c) (by simp [DagNode.children])).trans_le hf
      have hdlt : d < fl := (hD.lt hx (j := d) (by simp [DagNode.children])).trans_le hf
      have hsc : K.size c = 2 := by
        rw [(hK c).1, hD.code_eq hxc]; simp [DagNode.eval]
      have hAc : K.arity c = 0 := by
        rw [cacheArity hK c, hD.code_eq hxc]; simp [DagNode.eval, dagArity]
      have hdInputs : D.inputs d = (D.code c).2.length := (hB.2.1 i n d c hx).2
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx, hsc, hAc]
        by_cases hge : n + 2 ≤ w
        · rw [ite_eq_left hge, ite_eq_right (by omega)]
          obtain ⟨hne, hge'⟩ := hd fl r (K.outputCount c + (w - (n + 2))) (k - 0)
            hdlt hfn' (by omega)
          exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩
        · rw [ite_eq_right hge, ite_eq_right (by omega)]
          by_cases hwn : w < n
          · have hpre : D.outPreimagesDesc K D.allGates fl c w = some (ρ.preimages w m) := by
              cases fl with
              | zero => omega
              | succ fl' => simp [outPreimagesDesc, hxc, hwn]
            have hlen : (ρ.preimages w m).length ≤ ρ.fanout := ρ.length_preimages_le hnd w m
            have hspec := outPreimagesDesc_spec hD hB hK fl c hclt w
              (ρ.preimages w m) hpre
            rw [hpre]
            cases hos : ρ.preimages w m with
            | nil =>
              dsimp only
              have hc1 := argPrevOk_subst (K := K) (budget := budget) hxc fl r w 0 hclt hfn'
                (by omega)
              exact ⟨hc1.1, by omega⟩
            | cons o os' =>
              dsimp only
              have hlen' : (o :: os').length ≤ ρ.fanout := hos ▸ hlen
              have hstep : ∀ (r' o' : ℕ), o' ∈ o :: os' → CdIn ≤ r' →
                  (D.argPrevDesc K D.allGates D.nodes.length budget fl r' d o' (k - 0)).1 ≠
                    .unknown ∧
                  r' - CdIn ≤
                    (D.argPrevDesc K D.allGates D.nodes.length budget fl r' d o' (k - 0)).2 :=
                fun r' o' ho' hr' => by
                  have holt : o' < D.inputs d := by
                    rw [hdInputs]; exact ((hspec o').1 (hos ▸ ho')).1
                  exact hdIn fl r' o' (k - 0) hdlt hfn' holt hr'
              have hmul : (o :: os').length * CdIn ≤ ρ.fanout * CdIn :=
                Nat.mul_le_mul_right CdIn hlen'
              have hL := argPrevList_ok_of_mem (o :: os') r hstep (by omega)
              cases hlres : argPrevList _ r (o :: os') with
              | mk rL rem1 =>
                rw [hlres] at hL
                cases rL with
                | hit j => dsimp only; exact ⟨by simp, by omega⟩
                | unknown => exact absurd rfl hL.1
                | miss =>
                  dsimp only
                  have hc1 := argPrevOk_subst (K := K) (budget := budget) hxc fl rem1 w 0 hclt hfn'
                    (by omega)
                  exact ⟨hc1.1, by omega⟩
          · have hpre : D.outPreimagesDesc K D.allGates fl c w = none := by
              cases fl with
              | zero => omega
              | succ fl' => simp [outPreimagesDesc, hxc, hwn]
            rw [hpre]; dsimp only
            have hP := hPred (fl + 1) w (k - 0) (by omega) hfn (by omega) (by omega)
            dsimp only [Nat.add_sub_cancel] at hP
            cases hpr : D.argPrevPredDesc K D.allGates D.nodes.length fl budget d [.out c none] w
                (D.outSupportDesc K fl c w).1 (D.outSupportDesc K fl c w).2 (k - 0) with
            | hit j => dsimp only; exact ⟨by simp, by omega⟩
            | unknown => exact absurd hpr hP
            | miss =>
              dsimp only
              have hc1 := argPrevOk_subst (K := K) (budget := budget) hxc fl r w 0 hclt hfn'
                (by omega)
              exact ⟨hc1.1, by omega⟩

private theorem filter_interval_split (ts : List ℕ) (lo len : ℕ) :
    (ts.filter fun t => decide (lo ≤ t ∧ t < lo + len)).length =
      (ts.filter fun t => decide (lo ≤ t ∧ t < lo + len / 2)).length +
      (ts.filter fun t =>
        decide (lo + len / 2 ≤ t ∧ t < lo + len / 2 + (len - len / 2))).length := by
  rw [List.length_eq_length_filter_add (fun t => decide (t < lo + len / 2)),
    List.filter_filter, List.filter_filter]
  congr 1 <;> apply congrArg List.length <;> apply List.filter_congr <;> intro t _
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega

private theorem any_eq_false_iff_filter_length_zero (ts : List ℕ) (p : ℕ → Bool) :
    ts.any p = false ↔ (ts.filter p).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.any_eq_false]

private def balCost (cnt fuel Cop : ℕ) : ℕ :=
  if cnt = 0 then 1 else (3 * cnt - 1) * (fuel + 1) * (2 * Cop + 2)

private theorem balCost_pos (cnt fuel Cop : ℕ) : 1 ≤ balCost cnt fuel Cop := by
  unfold balCost
  split_ifs with h
  · omega
  · have h1 : 1 ≤ 3 * cnt - 1 := by omega
    have h2 : 1 ≤ fuel + 1 := by omega
    have h3 : 1 ≤ 2 * Cop + 2 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

private theorem dagBalArgPrev_ok {n sOp aOp : ℕ} {fam : AugFamily}
    {outOp : ℕ → Option ℕ} {prevOp : ℕ → ℕ → ℕ → PrevResult × ℕ} {Cop : ℕ}
    (hPrev : ∀ r u lim, Cop ≤ r → (prevOp r u lim).1 ≠ .unknown ∧ r - Cop ≤ (prevOp r u lim).2)
    (hMemOut : ∀ t, (DagCodeFamily.member fam t).2.length = 1)
    (ts : List ℕ) :
    ∀ balFuel rem lo len w k,
      0 < len → 2 * len ≤ 2 ^ balFuel →
      let cnt := (ts.filter fun t => decide (lo ≤ t ∧ t < lo + len)).length
      let cost := if n ≤ w then (balFuel + 1) * (2 * Cop + 2) else balCost cnt balFuel Cop
      cost ≤ rem →
      let res := dagBalArgPrev n fam sOp 1 aOp outOp prevOp ts balFuel rem lo len w k
      res.1 ≠ .unknown ∧ rem - cost ≤ res.2
  | 0, _, _, len, _, _, hlen, hpow, _ => absurd hpow (by rw [pow_zero]; omega)
  | balFuel + 1, 0, lo, len, w, k, _, _, hrem => by
    exfalso
    split_ifs at hrem
    · have : 0 < (balFuel + 1 + 1) * (2 * Cop + 2) := Nat.mul_pos (by omega) (by omega)
      omega
    · have := balCost_pos (ts.filter fun t => decide (lo ≤ t ∧ t < lo + len)).length
        (balFuel + 1) Cop
      omega
  | balFuel + 1, rem + 1, lo, len, w, k, hlen, hpow, hrem => by
    dsimp only at hrem ⊢
    set cnt := (ts.filter fun t => decide (lo ≤ t ∧ t < lo + len)).length
    set cost := if n ≤ w then (balFuel + 1 + 1) * (2 * Cop + 2) else balCost cnt (balFuel + 1) Cop
    have hcostPos : 1 ≤ cost := by
      dsimp only [cost]
      split_ifs
      · exact Nat.mul_pos (by omega) (by omega)
      · exact balCost_pos cnt (balFuel + 1) Cop
    have hmulNw : 2 * Cop + 2 ≤ (balFuel + 1 + 1) * (2 * Cop + 2) := by
      have : 1 ≤ balFuel + 1 + 1 := by omega
      have h := Nat.mul_le_mul_right (2 * Cop + 2) this
      simp only [Nat.one_mul] at h; exact h
    have hstepNw :
        (balFuel + 1) * (2 * Cop + 2) + (Cop + 1) ≤ (balFuel + 1 + 1) * (2 * Cop + 2) := by
      have h := Nat.add_mul (balFuel + 1) 1 (2 * Cop + 2)
      simp only [Nat.one_mul] at h
      omega
    unfold dagBalArgPrev
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]; exact ⟨by simp, by omega⟩
    · rw [ite_eq_right hk0]
      by_cases hle1 : len ≤ 1
      · rw [ite_eq_left hle1]
        exact ⟨prevResult_ofOption_ne_unknown _, by omega⟩
      · rw [ite_eq_right hle1]
        have hge2 : 2 ≤ len := by omega
        have hmidPos : 0 < len / 2 := by omega
        have hlenRPos : 0 < len - len / 2 := by omega
        have hhalves := dag_halves_le hge2 hpow
        set mid := len / 2
        set lenR := len - mid
        set sL := dagBalSize sOp fam lo mid
        set sR := dagBalSize sOp fam (lo + mid) lenR
        set oL := dagBalOutputs 1 fam lo mid
        set oR := dagBalOutputs 1 fam (lo + mid) lenR
        set aL := dagBalArity aOp fam lo mid
        set aR := dagBalArity aOp fam (lo + mid) lenR
        have outputs (p m : ℕ) : dagBalOutputs 1 fam p m = 1 := by
          unfold dagBalOutputs
          split
          · rw [DagCodeFamilySums.memberOutputSum_eq, DagCodeFamilySums.memberOutputSum_eq,
              dagPrefix_succ, hMemOut p, Nat.add_sub_cancel_left]
          · rfl
        have hoL : oL = 1 := outputs _ _
        have hoR : oR = 1 := outputs _ _
        have opBound (os : List ℕ) {m : ℕ} (hos : os.length ≤ m) (hr : m * Cop ≤ rem) :
            let res := if k ≤ aL + aR then (.miss, rem)
              else argPrevList (fun r u => prevOp r u (k - (aL + aR))) rem os
            res.1 ≠ .unknown ∧ rem - m * Cop ≤ res.2 := by
          dsimp only
          split
          · simp
          · have hmul := Nat.mul_le_mul_right Cop hos
            obtain ⟨hne, hge⟩ := argPrevList_ok (fun r u => hPrev r u (k - (aL + aR)))
              os rem (hmul.trans hr)
            exact ⟨hne, le_trans (Nat.sub_le_sub_left hmul rem) hge⟩
        by_cases h1 : n + sL + sR ≤ w
        · rw [ite_eq_left h1]
          have hnw : n ≤ w := by omega
          simp only [cost, ite_eq_left hnw] at hrem ⊢
          by_cases hk : k ≤ aL + aR
          · rw [ite_eq_left hk]; exact ⟨by simp, by omega⟩
          · rw [ite_eq_right hk]
            have hstep := hPrev rem (oL + oR + (w - (n + sL + sR))) (k - (aL + aR)) (by omega)
            exact ⟨prevResult_shift_ne_unknown _ hstep.1, le_trans (by omega) hstep.2⟩
        · rw [ite_eq_right h1]
          by_cases h2 : n + sL ≤ w
          · rw [ite_eq_left h2]
            have hnw : n ≤ w := by omega
            simp only [cost, ite_eq_left hnw] at hrem ⊢
            set os := ((List.range oR).filter fun o =>
              dagBalOut n fam sOp 1 outOp balFuel (lo + mid) lenR o == some (w - sL)).map (oL + ·)
            have hosLen : os.length ≤ 1 := by
              simp only [os, List.length_map]
              exact (List.length_filter_le _ _).trans (by simp [hoR])
            have hopRes := opBound os hosLen (by omega)
            cases hop : (if k ≤ aL + aR then (.miss, rem)
                else argPrevList (fun r u => prevOp r u (k - (aL + aR))) rem os) with
            | mk rOp rem1 =>
              rw [hop] at hopRes
              cases rOp with
              | hit j => dsimp only; exact ⟨by simp, by omega⟩
              | unknown => exact absurd rfl hopRes.1
              | miss =>
                dsimp only
                by_cases hkL : k ≤ aL
                · rw [ite_eq_left hkL]; exact ⟨by simp, by omega⟩
                · rw [ite_eq_right hkL]
                  have hnw' : n ≤ w - sL := by omega
                  have hih := dagBalArgPrev_ok (n := n) (sOp := sOp) (aOp := aOp) (outOp := outOp)
                    hPrev hMemOut ts balFuel rem1 (lo + mid) lenR (w - sL) (min aR (k - aL))
                    hlenRPos hhalves.2
                  dsimp only at hih
                  rw [ite_eq_left hnw'] at hih
                  have hrec := hih (by omega)
                  exact ⟨prevResult_shift_ne_unknown _ hrec.1, le_trans (by omega) hrec.2⟩
          · rw [ite_eq_right h2]
            by_cases h3 : n ≤ w
            · rw [ite_eq_left h3]
              simp only [cost, ite_eq_left h3] at hrem ⊢
              set os := (List.range oL).filter fun o =>
                dagBalOut n fam sOp 1 outOp balFuel lo mid o == some w
              have hosLen : os.length ≤ 1 :=
                (List.length_filter_le _ _).trans (by simp [hoL])
              have hopRes := opBound os hosLen (by omega)
              cases hop : (if k ≤ aL + aR then (.miss, rem)
                  else argPrevList (fun r u => prevOp r u (k - (aL + aR))) rem os) with
              | mk rOp rem1 =>
                rw [hop] at hopRes
                cases rOp with
                | hit j => dsimp only; exact ⟨by simp, by omega⟩
                | unknown => exact absurd rfl hopRes.1
                | miss =>
                  dsimp only
                  have hih := dagBalArgPrev_ok (n := n) (sOp := sOp) (aOp := aOp) (outOp := outOp)
                    hPrev hMemOut ts balFuel rem1 lo mid w (min k aL) hmidPos hhalves.1
                  dsimp only at hih
                  rw [ite_eq_left h3] at hih
                  have hrec := hih (by omega)
                  exact ⟨hrec.1, le_trans (by omega) hrec.2⟩
            · rw [ite_eq_right h3]
              simp only [cost, ite_eq_right h3] at hrem ⊢
              by_cases hcnt0 : cnt = 0
              · have hanyF : (ts.any fun t => decide (lo ≤ t ∧ t < lo + len)) = false :=
                  (any_eq_false_iff_filter_length_zero ts _).2 hcnt0
                rw [hanyF]; simp only [Bool.not_false, ↓reduceIte, balCost, hcnt0]
                exact ⟨by simp, by omega⟩
              · have hanyT : (ts.any fun t => decide (lo ≤ t ∧ t < lo + len)) = true := by
                  cases h : ts.any fun t => decide (lo ≤ t ∧ t < lo + len)
                  · exfalso; exact hcnt0 ((any_eq_false_iff_filter_length_zero ts _).1 h)
                  · rfl
                rw [hanyT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                set osL := (List.range oL).filter fun o =>
                  dagBalOut n fam sOp 1 outOp balFuel lo mid o == some w
                set osR := ((List.range oR).filter fun o =>
                  dagBalOut n fam sOp 1 outOp balFuel (lo + mid) lenR o == some w).map (oL + ·)
                have hosLen : (osL ++ osR).length ≤ 2 := by
                  have hL : osL.length ≤ 1 := (List.length_filter_le _ _).trans (by simp [hoL])
                  have hR : osR.length ≤ 1 := by
                    simp only [osR, List.length_map]
                    exact (List.length_filter_le _ _).trans (by simp [hoR])
                  rw [List.length_append]; omega
                set cntL := (ts.filter fun t => decide (lo ≤ t ∧ t < lo + mid)).length
                set cntR := (ts.filter fun t => decide (lo + mid ≤ t ∧ t < lo + mid + lenR)).length
                have hsplit : cnt = cntL + cntR := filter_interval_split ts lo len
                have hsumBound : balCost cntL balFuel Cop + balCost cntR balFuel Cop +
                    (2 * Cop + 1) ≤ balCost cnt (balFuel + 1) Cop := by
                  -- Budget one extra step per child to cover empty intervals.
                  -- A nonempty parent pays at least two units for this level.
                  have child (x : ℕ) : balCost x balFuel Cop ≤
                      (3 * x - 1) * (balFuel + 1) * (2 * Cop + 2) + 1 := by
                    unfold balCost
                    split <;> omega
                  have hmass : 3 * cntL - 1 + (3 * cntR - 1) ≤ 3 * cnt - 1 := by omega
                  have hscaled := Nat.mul_le_mul_right (2 * Cop + 2)
                    (Nat.mul_le_mul_right (balFuel + 1) hmass)
                  rw [Nat.add_mul, Nat.add_mul] at hscaled
                  have htail := Nat.mul_le_mul_right (2 * Cop + 2) (show 2 ≤ 3 * cnt - 1 by omega)
                  have hL := child cntL
                  have hR := child cntR
                  conv_rhs =>
                    rw [balCost, ite_eq_right hcnt0, Nat.mul_succ (3 * cnt - 1) (balFuel + 1),
                      Nat.add_mul]
                  omega
                have hopRes := opBound (osL ++ osR) hosLen (by omega)
                cases hop : (if k ≤ aL + aR then (.miss, rem)
                    else argPrevList (fun r u => prevOp r u (k - (aL + aR))) rem (osL ++ osR)) with
                | mk rOp rem1 =>
                  rw [hop] at hopRes
                  cases rOp with
                  | hit j => dsimp only; exact ⟨by simp, by omega⟩
                  | unknown => exact absurd rfl hopRes.1
                  | miss =>
                    dsimp only
                    dsimp only [cntL, cntR] at hsumBound
                    by_cases hkL : k ≤ aL
                    · rw [ite_eq_left hkL]
                      have hihL := dagBalArgPrev_ok (n := n) (sOp := sOp) (aOp := aOp)
                        (outOp := outOp) hPrev hMemOut ts balFuel rem1 lo mid w k hmidPos hhalves.1
                      dsimp only at hihL
                      rw [ite_eq_right h3] at hihL
                      have hrecL := hihL (by omega)
                      exact ⟨hrecL.1, le_trans (by omega) hrecL.2⟩
                    · rw [ite_eq_right hkL]
                      have hihR := dagBalArgPrev_ok (n := n) (sOp := sOp) (aOp := aOp)
                        (outOp := outOp) hPrev hMemOut ts balFuel rem1 (lo + mid) lenR w
                        (min aR (k - aL)) hlenRPos hhalves.2
                      dsimp only at hihR
                      rw [ite_eq_right h3] at hihR
                      have hrecR := hihR (by omega)
                      cases hRres : dagBalArgPrev n fam sOp 1 aOp outOp prevOp ts balFuel rem1
                          (lo + mid) lenR w (min aR (k - aL)) with
                      | mk rR rem2 =>
                        rw [hRres] at hrecR
                        cases rR with
                        | hit j => dsimp only; exact ⟨by simp, by omega⟩
                        | unknown => exact absurd rfl hrecR.1
                        | miss =>
                          dsimp only
                          have hihL := dagBalArgPrev_ok (n := n) (sOp := sOp) (aOp := aOp)
                            (outOp := outOp) hPrev hMemOut ts balFuel rem2 lo mid w aL
                            hmidPos hhalves.1
                          dsimp only at hihL
                          rw [ite_eq_right h3] at hihL
                          have hrecL := hihL (by omega)
                          exact ⟨hrecL.1, le_trans (by omega) hrecL.2⟩

theorem argPrevOk_balanced_one {D : AugDag} (hD : D.ChildrenEarlier) {K : DagCache}
    {budget i n op unit m B Cop : ℕ} {fam : AugFamily}
    (hx : D.nodes[i]? = some (.balanced n op unit m fam))
    (hm : 1 ≤ m) (hopOut : K.outputCount op = 1)
    (hMemOut : ∀ t, (DagCodeFamily.member fam t).2.length = 1)
    (hInB : ∀ w < n, (DagCodeFamilyPrev.inputMembers fam n m w).length ≤ B)
    (hop : ArgPrevOk D K budget op Cop) :
    ArgPrevOk D K budget i (1 + max 1 (3 * B) * (dagBalFuel m + 1) * (2 * Cop + 2)) :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      have hoplt : op < fl := (hD.lt hx (j := op) (by simp [DagNode.children])).trans_le hf
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx, ite_eq_right (show m ≠ 0 by omega), hopOut]
        set ts := if w < n then (DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m) else []
        have htsLen : ts.length ≤ B := by
          dsimp only [ts]
          split_ifs with hwn
          · exact (List.length_filter_le _ _).trans (hInB w hwn)
          · simp
        have hcntLe : (ts.filter fun t => decide (0 ≤ t ∧ t < 0 + m)).length ≤ B :=
          (List.length_filter_le _ _).trans htsLen
        have hprev : ∀ r' u lim, Cop ≤ r' →
            (D.argPrevDesc K D.allGates D.nodes.length budget fl r' op u lim).1 ≠ .unknown ∧
            r' - Cop ≤ (D.argPrevDesc K D.allGates D.nodes.length budget fl r' op u lim).2 :=
          fun r' u lim hr' => hop fl r' u lim hoplt hfn' hr'
        have hbal := dagBalArgPrev_ok (n := n) (sOp := K.size op) (aOp := K.arity op)
          (fam := fam) (outOp := D.outDesc K D.nodes.length op)
          (prevOp := fun r u lim => D.argPrevDesc K D.allGates D.nodes.length budget fl r op u lim)
          hprev hMemOut ts (dagBalFuel m) r 0 m w k (by omega) (two_mul_le_two_pow_dagBalFuel m)
        dsimp only at hbal
        have hcostLe : (if n ≤ w then (dagBalFuel m + 1) * (2 * Cop + 2)
            else balCost (ts.filter fun t => decide (0 ≤ t ∧ t < 0 + m)).length
              (dagBalFuel m) Cop) ≤ max 1 (3 * B) * (dagBalFuel m + 1) * (2 * Cop + 2) := by
          split_ifs with hnw
          · have h1 : 1 ≤ max 1 (3 * B) := le_max_left _ _
            have := Nat.mul_le_mul_right ((dagBalFuel m + 1) * (2 * Cop + 2)) h1
            simp only [Nat.one_mul, Nat.mul_assoc] at this ⊢
            exact this
          · unfold balCost
            split_ifs with hc0
            · have h1 : 1 ≤ max 1 (3 * B) := le_max_left _ _
              have h2 : 1 ≤ dagBalFuel m + 1 := by omega
              have h3 : 1 ≤ 2 * Cop + 2 := by omega
              exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
            · have h1 : 3 * (ts.filter fun t => decide (0 ≤ t ∧ t < 0 + m)).length - 1 ≤
                  max 1 (3 * B) := by omega
              exact Nat.mul_le_mul_right (2 * Cop + 2) (Nat.mul_le_mul_right (dagBalFuel m + 1) h1)
        have hres := hbal (by omega)
        exact ⟨hres.1, le_trans (by omega) hres.2⟩

/-! ### Comparator and switch structural lemmas -/

private theorem code_and_inputs {n : ℕ} (a b : Fin n) :
    ((Formula.input a).and (Formula.input b)).toCircuit.code = ([(.and, [a.val, b.val])], [n]) := by
  rw [Formula.and, Formula.toCircuit, Circuit.code_comp, Circuit.code_oneGate, Circuit.code_pi]
  simp [Formula.toCircuit, Circuit.code_wiring, Circuit.appendCodes, Circuit.appendCode,
    Circuit.compCode, Circuit.compCodeWire, Circuit.shiftCodeWire, List.ofFn_succ, List.ofFn_zero]

private theorem code_selectBit_props {n : ℕ} (left right : Fin n) :
    let cd := (compareSwapCircuit.selectBit left right).toCircuit.code
    cd.1.length = 3 ∧ cd.2 = [2 + n + 2] ∧
      (2 + left.val) ∈ argWires cd ∧ (2 + right.val) ∈ argWires cd := by
  have hcode : (compareSwapCircuit.selectBit left right).toCircuit.code =
      ([(.and, [0, 2 + right.val]), (.and, [1, 2 + left.val]), (.or, [2 + n, 2 + n + 1])],
        [2 + n + 2]) := by
    rw [compareSwapCircuit.selectBit, Formula.or, Formula.toCircuit, Circuit.code_comp,
      Circuit.code_oneGate, Circuit.code_pi]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, code_and_inputs, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero,
      Fin.val_one]
    simp [Circuit.appendCodes, Circuit.appendCode, Circuit.compCode, Circuit.compCodeWire,
      Circuit.shiftCodeWire]
    omega
  rw [hcode]
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [argWires]

private theorem switch_outputs_eq (r : ℕ) :
    (compareSwapCircuit.switch r).code.2 =
      (List.range (r + r)).map fun j => 2 + (r + r) + 3 * j + 2 := by
  have hcode : (compareSwapCircuit.switch r).code =
      Circuit.appendCodes (2 + (r + r)) (List.ofFn fun j : Fin (r + r) =>
        (compareSwapCircuit.selectBit j (compareSwapCircuit.swapInput r j)).toCircuit.code) := by
    simp [compareSwapCircuit.switch, Circuit.code_pi]
  rw [hcode]
  have haux : ∀ k (f : ℕ → RawCode),
      (∀ j < k, (f j).1.length = 3 ∧ (f j).2 = [2 + (r + r) + 2]) →
      (Circuit.appendCodes (2 + (r + r)) ((List.range k).map f)).2 =
        (List.range k).map fun j => 2 + (r + r) + 3 * j + 2 := by
    intro k f hf
    induction k with
    | zero => simp [Circuit.appendCodes]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton,
        Circuit.appendCodes_append_singleton]
      simp only [Circuit.appendCode, ih (fun j hj => hf j (by omega))]
      have hlen1 : (Circuit.appendCodes (2 + (r + r)) ((List.range k).map f)).1.length = 3 * k := by
        have : ∀ m, (∀ j < m, (f j).1.length = 3) →
            (Circuit.appendCodes (2 + (r + r)) ((List.range m).map f)).1.length = 3 * m := by
          intro m hm
          induction m with
          | zero => simp [Circuit.appendCodes]
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.map_singleton,
              Circuit.appendCodes_append_singleton]
            simp only [Circuit.appendCode, List.length_append, List.length_map,
              ihm (fun j hj => hm j (by omega)), hm m (Nat.lt_succ_self m)]
            omega
        exact this k fun j hj => (hf j (by omega)).1
      rw [List.map_append, List.map_singleton]
      congr 1
      simp only [hlen1, (hf k (Nat.lt_succ_self k)).2, List.map_cons, List.map_nil,
        Circuit.shiftCodeWire]
      rw [ite_eq_right (by omega)]
      congr 1; omega
  have hofFn : (List.ofFn fun j : Fin (r + r) =>
      (compareSwapCircuit.selectBit j (compareSwapCircuit.swapInput r j)).toCircuit.code) =
      (List.range (r + r)).map fun j =>
        if h : j < r + r then
          (compareSwapCircuit.selectBit ⟨j, h⟩
            (compareSwapCircuit.swapInput r ⟨j, h⟩)).toCircuit.code
        else ([], []) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [dite_eq_left (by simpa using hi1)]
  rw [hofFn]
  exact haux (r + r) _ fun j hj => by
    rw [dite_eq_left hj]
    exact ⟨(code_selectBit_props ⟨j, hj⟩ _).1, (code_selectBit_props ⟨j, hj⟩ _).2.1⟩

theorem switch_allGates (r : ℕ) :
    ∀ w ∈ (compareSwapCircuit.switch r).code.2, 2 + (r + r) ≤ w := by
  intro w hw
  rw [switch_outputs_eq, List.mem_map] at hw
  obtain ⟨j, _, rfl⟩ := hw
  omega

theorem switch_outputs_nodup (r : ℕ) : (compareSwapCircuit.switch r).code.2.Nodup := by
  rw [switch_outputs_eq]
  exact List.nodup_range.map fun a b h => by omega

private theorem switch_reads_data (r : ℕ) {u : ℕ} (hu : u < r + r) :
    (2 + u) ∈ argWires (compareSwapCircuit.switch r).code := by
  have hcode : (compareSwapCircuit.switch r).code =
      Circuit.appendCodes (2 + (r + r)) (List.ofFn fun j : Fin (r + r) =>
        (compareSwapCircuit.selectBit j (compareSwapCircuit.swapInput r j)).toCircuit.code) := by
    simp [compareSwapCircuit.switch, Circuit.code_pi]
  rw [hcode]
  have hmem : ∀ (n : ℕ) (cs : List RawCode) (i : ℕ) (hi : i < cs.length) {v : ℕ},
      v < n → v ∈ argWires cs[i] → v ∈ argWires (Circuit.appendCodes n cs) := by
    intro n cs
    induction cs using List.reverseRecOn with
    | nil => intro _ hi; simp at hi
    | append_singleton cs c ih =>
      intro i hi v hvn hv
      rw [Circuit.appendCodes_append_singleton, argWires_appendCode, List.mem_append, List.mem_map]
      by_cases hlt : i < cs.length
      · rw [List.getElem_append_left hlt] at hv
        exact Or.inl (ih i hlt hvn hv)
      · have hieq : i = cs.length := by simp at hi; omega
        subst hieq
        rw [List.getElem_append_right le_rfl] at hv
        simp only [Nat.sub_self, List.getElem_singleton] at hv
        exact Or.inr ⟨v, hv, by simp [Circuit.shiftCodeWire, hvn]⟩
  have hu' : u < (List.ofFn fun j : Fin (r + r) =>
      (compareSwapCircuit.selectBit j
        (compareSwapCircuit.swapInput r j)).toCircuit.code).length := by
    simpa using hu
  refine hmem (2 + (r + r)) _ u hu' (by omega) ?_
  rw [List.getElem_ofFn]
  exact (code_selectBit_props ⟨u, hu⟩ _).2.2.1

private theorem gate_toCircuit_output_ge {n : ℕ} (op : signature.Op)
    (args : Fin (signature.Arity op) → Formula signature n) :
    ∀ w ∈ (Formula.gate op args).toCircuit.code.2, n ≤ w := by
  intro w hw
  rw [Formula.toCircuit, Circuit.code_comp, Circuit.code_oneGate] at hw
  set base := (Circuit.pi fun a => (args a).toCircuit).code
  have hblen : base.2.length = signature.Arity op := by simp [base, Circuit.code]
  simp only [Circuit.compCode, List.mem_map, List.mem_singleton] at hw
  obtain ⟨_, rfl, rfl⟩ := hw
  simp only [Circuit.compCodeWire, hblen, lt_self_iff_false, ↓reduceIte]
  omega

private theorem lexLt_output_ge {n k : ℕ} (left right : Fin k → Fin n) :
    ∀ w ∈ (Formula.lexLt left right).toCircuit.code.2, n ≤ w := by
  cases k with
  | zero => exact gate_toCircuit_output_ge (.const false) Fin.elim0
  | succ k => exact gate_toCircuit_output_ge .or _

theorem comparator_props {k r : ℕ} (key : Fin k → Fin r) (ascending : Bool) :
    let cd := (comparator key ascending).code
    (∀ w ∈ cd.2, r + r ≤ w) ∧ cd.2.Nodup ∧ (∀ u < r + r, u ∈ argWires cd) := by
  set flag := (Formula.lexLt (Fin.natAdd r ∘ key) (Fin.castAdd r ∘ key)).toCircuit
  have hflagOut : ∀ w ∈ flag.code.2, r + r ≤ w := lexLt_output_ge _ _
  have hflagLen : flag.code.2.length = 1 := by simp [Circuit.code]
  obtain ⟨fout, hfout⟩ : ∃ fout, flag.code.2 = [fout] := by
    cases h : flag.code.2 with
    | nil => simp [h] at hflagLen
    | cons a tl =>
      cases tl with
      | nil => exact ⟨a, rfl⟩
      | cons _ _ => simp [h] at hflagLen
  have hfoutGe : r + r ≤ fout := hflagOut fout (by simp [hfout])
  have hfoutLt : fout < r + r + flag.code.1.length := by
    have hcb := codeBounded_circuit flag
    exact hcb.2 fout (by simp [hfout])
  have hfpCode : (compareSwapCircuit.flagPair.comp flag).code.1.length = flag.code.1.length + 1 ∧
      (compareSwapCircuit.flagPair.comp flag).code.2 = [fout, r + r + flag.code.1.length] := by
    have hfp : compareSwapCircuit.flagPair.code = ([(.not, [0])], [0, 1]) := by
      rw [compareSwapCircuit.flagPair, Circuit.code_append, Circuit.id, Circuit.code_wiring,
        Formula.not, Formula.toCircuit, Circuit.code_comp, Circuit.code_oneGate, Circuit.code_pi]
      simp [Formula.toCircuit, Circuit.code_wiring, Circuit.appendCodes, Circuit.appendCode,
        Circuit.compCode, Circuit.compCodeWire, Circuit.shiftCodeWire, List.ofFn_succ,
        List.ofFn_zero]
    rw [Circuit.code_comp, hfp]
    simp [Circuit.compCode, Circuit.compCodeWire, hfout]
  have hbaseCode :
      ((compareSwapCircuit.flagPair.comp flag).append
        (Circuit.id signature (r + r))).code.1.length =
        flag.code.1.length + 1 ∧
      ((compareSwapCircuit.flagPair.comp flag).append (Circuit.id signature (r + r))).code.2 =
        [fout, r + r + flag.code.1.length] ++ List.range (r + r) := by
    rw [Circuit.code_append, Circuit.id, Circuit.code_wiring]
    simp only [Circuit.appendCode, List.length_append, List.length_map, List.length_nil,
      Nat.add_zero,
      hfpCode.1, hfpCode.2, true_and]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, id_eq,
        Circuit.shiftCodeWire]
      rw [ite_eq_left (by simp at hi2; omega)]
  have hrecCode :
      (∀ w ∈ (compareSwapCircuit.record flag).code.2, r + r ≤ w) ∧
      (compareSwapCircuit.record flag).code.2.Nodup ∧
      (∀ u < r + r, u ∈ argWires (compareSwapCircuit.record flag).code) := by
    unfold compareSwapCircuit.record
    rw [Circuit.code_comp, Circuit.code_append, Circuit.code_wiring]
    set base := ((compareSwapCircuit.flagPair.comp flag).append (Circuit.id signature (r + r))).code
    have hbaseLen : base.2.length = 2 + (r + r) := by simp [base, hbaseCode.2]; omega
    have hbaseSize : base.1.length = flag.code.1.length + 1 := hbaseCode.1
    have hbaseGet : ∀ u < 2 + (r + r),
        base.2[u]? =
          some (if u = 0 then fout else if u = 1 then r + r + flag.code.1.length else u - 2) := by
      intro u hu
      rw [show base.2 = [fout, r + r + flag.code.1.length] ++ List.range (r + r) from hbaseCode.2]
      cases u with
      | zero => simp
      | succ u =>
        cases u with
        | zero => simp
        | succ u =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            show u + 1 + 1 ≠ 1 by omega, show u + 1 + 1 - 2 = u by omega]
          rw [List.getElem?_append_right (by simp)]
          simp only [List.length_cons, List.length_nil, Nat.zero_add,
            show u + 1 + 1 - (1 + 1) = u by omega]
          exact List.getElem?_range (by omega)
    have hswAll := switch_allGates r
    have hswNodup := switch_outputs_nodup r
    set top := Circuit.appendCode (2 + (r + r))
      ([], List.ofFn fun i : Fin 2 => (Fin.castAdd (r + r) i).val)
      (compareSwapCircuit.switch r).code
    have htop2 : top.2 = [0, 1] ++ (compareSwapCircuit.switch r).code.2 := by
      have hsh : Circuit.shiftCodeWire (2 + (r + r)) 0 = id := funext fun x => by
        unfold Circuit.shiftCodeWire; simp only [id_eq]; split_ifs <;> omega
      simp [top, Circuit.appendCode, List.ofFn_succ, List.ofFn_zero, hsh]
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      simp only [Circuit.compCode, List.mem_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [htop2, List.mem_append] at hv
      rcases hv with hv | hv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · simp only [Circuit.compCodeWire, show 0 < base.2.length by omega, ↓reduceIte,
            List.getD_eq_getElem?_getD, hbaseGet 0 (by omega), Option.getD_some]
          exact hfoutGe
        · simp only [Circuit.compCodeWire, show 1 < base.2.length by omega, ↓reduceIte,
            List.getD_eq_getElem?_getD, hbaseGet 1 (by omega), Option.getD_some,
            one_ne_zero, ↓reduceIte]
          omega
      · have hvge := hswAll v hv
        simp only [Circuit.compCodeWire, show ¬ v < base.2.length by omega, ↓reduceIte]
        omega
    · simp only [Circuit.compCode, htop2, List.map_append, List.map_cons, List.map_nil]
      have h0 : Circuit.compCodeWire (r + r) base 0 = fout := by
        unfold Circuit.compCodeWire
        rw [ite_eq_left (show 0 < base.2.length by omega), List.getD_eq_getElem?_getD,
          hbaseGet 0 (by omega)]
        simp
      have h1 : Circuit.compCodeWire (r + r) base 1 = r + r + flag.code.1.length := by
        unfold Circuit.compCodeWire
        rw [ite_eq_left (show 1 < base.2.length by omega), List.getD_eq_getElem?_getD,
          hbaseGet 1 (by omega)]
        simp
      have hswMap : ∀ v ∈ (compareSwapCircuit.switch r).code.2,
          Circuit.compCodeWire (r + r) base v =
            (r + r) + base.1.length + (v - (2 + (r + r))) := fun v hv => by
        have hvge := hswAll v hv
        unfold Circuit.compCodeWire
        rw [ite_eq_right (show ¬ v < base.2.length by omega), hbaseLen]
      rw [h0, h1, List.nodup_append]
      refine ⟨by simp [show fout ≠ r + r + flag.code.1.length by omega], ?_, ?_⟩
      · refine hswNodup.map_on fun a ha b hb heq => ?_
        rw [hswMap a ha, hswMap b hb] at heq
        have ha' := hswAll a ha; have hb' := hswAll b hb; omega
      · intro x hx y hy
        rw [List.mem_map] at hy; obtain ⟨v, hv, rfl⟩ := hy
        rw [hswMap v hv]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
    · intro u hu
      rw [argWires_compCode, List.mem_append]
      right
      rw [List.mem_map]
      refine ⟨2 + u, ?_, ?_⟩
      · rw [show top = Circuit.appendCode (2 + (r + r))
            ([], List.ofFn fun i : Fin 2 => (Fin.castAdd (r + r) i).val)
            (compareSwapCircuit.switch r).code from rfl, argWires_appendCode]
        simp only [argWires, List.flatMap_nil, List.nil_append, List.length_nil, List.mem_map]
        refine ⟨2 + u, switch_reads_data r hu, ?_⟩
        unfold Circuit.shiftCodeWire; split_ifs <;> omega
      · unfold Circuit.compCodeWire
        rw [ite_eq_left (show 2 + u < base.2.length by omega), List.getD_eq_getElem?_getD,
          hbaseGet (2 + u) (by omega)]
        simp only [Option.getD_some, show 2 + u ≠ 0 by omega, show 2 + u ≠ 1 by omega, ↓reduceIte]
        omega
  unfold comparator bitonicSortTraceCircuit.pair
  cases ascending
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.code_comp, Circuit.code_wiring]
    let perm : Fin (2 + (r + r)) → Fin (2 + (r + r)) :=
      Fin.addCases (Fin.castAdd (r + r) ∘ Fin.rev) (Fin.natAdd 2 ∘ compareSwapCircuit.swapInput r)
    have hperm : Function.Injective perm := by
      intro a b hab
      revert hab
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
        refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
        intro hab <;>
        simp only [perm, Fin.addCases_left, Fin.addCases_right, Function.comp_apply] at hab ⊢
      · congr 1; exact Fin.rev_injective (Fin.castAdd_injective _ _ hab)
      · exact absurd (congrArg Fin.val hab) (by simp; omega)
      · exact absurd (congrArg Fin.val hab) (by simp; omega)
      · congr 1
        have hsw := Fin.natAdd_injective _ _ hab
        revert hsw
        refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
          refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
          intro hsw <;>
          simp only [compareSwapCircuit.swapInput, Fin.addCases_left, Fin.addCases_right] at hsw ⊢
        · congr 1; exact Fin.natAdd_injective _ _ hsw
        · exact absurd (congrArg Fin.val hsw) (by simp; omega)
        · exact absurd (congrArg Fin.val hsw) (by simp; omega)
        · congr 1; exact Fin.castAdd_injective _ _ hsw
    have hrcLen : (compareSwapCircuit.record flag).code.2.length = 2 + (r + r) := by
      simp [Circuit.code]
    change (∀ w ∈ (Circuit.compCode (r + r) ([], List.ofFn fun i => (perm i).val)
        (compareSwapCircuit.record flag).code).2, r + r ≤ w) ∧
      (Circuit.compCode (r + r) ([], List.ofFn fun i => (perm i).val)
        (compareSwapCircuit.record flag).code).2.Nodup ∧
      ∀ u < r + r, u ∈ argWires (Circuit.compCode (r + r) ([], List.ofFn fun i => (perm i).val)
        (compareSwapCircuit.record flag).code)
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      simp only [Circuit.compCode, List.mem_map, List.mem_ofFn] at hw
      obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hw
      have hi : (perm i).val < (compareSwapCircuit.record flag).code.2.length := by
        rw [hrcLen]; exact (perm i).isLt
      simp only [Circuit.compCodeWire, hi, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
      exact hrecCode.1 _ (List.getElem_mem hi)
    · simp only [Circuit.compCode]
      rw [List.nodup_map_iff_inj_on (List.nodup_ofFn.2 (fun a b h => hperm (Fin.ext h)))]
      intro x hx y hy heq
      rw [List.mem_ofFn] at hx hy
      obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
      have hi : (perm i).val < (compareSwapCircuit.record flag).code.2.length := by
        rw [hrcLen]; exact (perm i).isLt
      have hj : (perm j).val < (compareSwapCircuit.record flag).code.2.length := by
        rw [hrcLen]; exact (perm j).isLt
      simp only [Circuit.compCodeWire, hi, hj, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] at heq
      exact (List.Nodup.getElem_inj_iff hrecCode.2.1).1 heq
    · intro u hu
      rw [argWires_compCode, List.mem_append]
      exact Or.inl (hrecCode.2.2 u hu)
  · simpa using hrecCode

/-! ### Sorter, reversal, broadcast, and router compositional invariants -/

private theorem outPreBound_of_bij_wire {D : AugDag} {K : DagCache} {i n m : ℕ}
    {f : WireExpr} (hx : D.nodes[i]? = some (.wire n m f))
    (hinj : ∀ a < m, ∀ b < m, f.eval a = f.eval b → a = b) :
    OutPreBound D K i 1 := by
  intro fuel w hf _
  cases fuel with
  | zero => omega
  | succ fl =>
    refine ⟨f.preimages w m, by simp [outPreimagesDesc, hx], ?_⟩
    cases h : f.preimages w m with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b rest =>
        have hnd := f.nodup_preimages w m
        rw [h, List.nodup_cons] at hnd
        have hne : a ≠ b := fun heq => hnd.1 (by simp [heq])
        have ha := (f.mem_preimages (y := w) (n := m) (j := a)).1 (by simp [h])
        have hb := (f.mem_preimages (y := w) (n := m) (j := b)).1 (by simp [h])
        exact absurd (hinj a ha.1 b hb.1 (ha.2.trans hb.2.symm)) hne

/-- A left inverse for the finite wiring suffices. The wire expression need only agree
with the wiring on its declared outputs. -/
private theorem outPreBound_of_inverse {D : AugDag} {K : DagCache} {i n m : ℕ}
    {f : WireExpr} (hx : D.nodes[i]? = some (.wire n m f)) {wire : Fin m → Fin n}
    (eval : ∀ j : Fin m, f.eval j = (wire j).val)
    (undo : Fin n → Fin m) (hinv : Function.LeftInverse undo wire) :
    OutPreBound D K i 1 := by
  refine outPreBound_of_bij_wire hx fun a ha b hb hab => ?_
  have h : wire ⟨a, ha⟩ = wire ⟨b, hb⟩ :=
    Fin.ext ((eval ⟨a, ha⟩).symm.trans (hab.trans (eval ⟨b, hb⟩)))
  exact congrArg Fin.val (hinv.injective h)

theorem buildLayer_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache}
    (hK : K.Valid D) {budget r n cmp : ℕ} {st : DagState}
    (hIn : (st.buildLayer r n cmp).1.InDag D)
    (hAGcmp : AllGatesTrue D cmp) (hPreCmp : OutPreBound D K cmp 1)
    (hArgCmp : ArgPrevOk D K budget cmp 1) :
    let idx := (st.buildLayer r n cmp).2
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx 8 ∧ InputArgPrevOk D K budget idx 5 := by
  dsimp only [DagState.buildLayer] at hIn ⊢
  rcases hr1 : st.push (.wire ((n + n) * r) (n * (r + r)) (DagSort.gatherExpr n r)) with ⟨s1, g⟩
  rcases hr2 : s1.push (.replicate (r + r) n cmp) with ⟨s2, rep⟩
  rcases hr3 : s2.push (.comp ((n + n) * r) rep g) with ⟨s3, inner⟩
  rcases hr4 : s3.push (.wire (n * (2 + (r + r))) (n * 2 + (n + n) * r)
    (DagSort.layerScatterExpr n r)) with ⟨s4, w⟩
  rcases hr5 : s4.push (.comp ((n + n) * r) w inner) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hAGrep : AllGatesTrue D rep := allGates_replicate hD h2x hAGcmp
  have hAGinner : AllGatesTrue D inner := allGates_comp_left hD h3x hAGrep
  have hAGres : AllGatesTrue D idx := allGates_comp_right hD h5x hAGinner
  have hPreG : OutPreBound D K g 1 := by
    refine outPreBound_of_inverse h1x (DagSort.eval_gatherExpr n r)
      (bitonicLayerCircuit.scatter n r) ?_
    intro i
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
      simp only [bitonicLayerCircuit.gather, bitonicLayerCircuit.pairInput,
        bitonicLayerCircuit.scatter, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
  have hPreW : OutPreBound D K w 1 := by
    refine outPreBound_of_inverse h4x (DagSort.eval_layerScatterExpr n r)
      (bitonicSortTraceCircuit.unlayerGather n r) ?_
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      simp only [bitonicSortTraceCircuit.layerScatter, bitonicSortTraceCircuit.unlayerGather,
        Equiv.symm_apply_apply, Fin.addCases_left]
    · obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [bitonicSortTraceCircuit.layerScatter, bitonicSortTraceCircuit.unlayerGather,
          Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
  have hPreRep : OutPreBound D K rep 1 := outPreBound_replicate hD h2x hPreCmp
  have hPreInner : OutPreBound D K inner 1 := outPreBound_comp_allGates hD h3x hAGrep hPreRep
  have hPreRes : OutPreBound D K idx 1 := by
    simpa using outPreBound_comp hD h5x hPreInner hPreW
  have hArgG : ArgPrevOk D K budget g 1 := argPrevOk_wire h1x
  have hArgRep : ArgPrevOk D K budget rep 2 := argPrevOk_replicate hD h2x hArgCmp
  have hArgInner : ArgPrevOk D K budget inner 4 :=
    (argPrevOk_comp_outPre hD hB hK h3x hPreG hArgG hArgRep hArgRep.toInput).mono (by omega)
  have hArgW : ArgPrevOk D K budget w 1 := argPrevOk_wire h4x
  have hArgRes : ArgPrevOk D K budget idx 8 :=
    (argPrevOk_comp_outPre hD hB hK h5x hPreInner hArgInner hArgW hArgW.toInput).mono (by omega)
  have hInRes : InputArgPrevOk D K budget idx 5 :=
    inputArgPrevOk_comp_allGates hD hB hK h5x hAGinner hPreInner hArgInner.toInput
  exact ⟨hAGres, hPreRes, hArgRes, hInRes⟩

private theorem buildHalves_invariants_noAG {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget a b n r l rt Cl Crt : ℕ} {st : DagState}
    (hIn : (st.buildHalves a b n r l rt).1.InDag D)
    (hPrel : OutPreBound D K l 1) (hPrer : OutPreBound D K rt 1)
    (hArgl : ArgPrevOk D K budget l Cl) (hArgr : ArgPrevOk D K budget rt Crt) :
    let idx := (st.buildHalves a b n r l rt).2
    OutPreBound D K idx 1 ∧ ArgPrevOk D K budget idx (3 + max Cl Crt) := by
  dsimp only [DagState.buildHalves] at hIn ⊢
  rcases hr1 : st.push (.parallel (n * r) (n * r) l rt) with ⟨s1, par⟩
  rcases hr2 : s1.push (.wire (a * 2 + n * r + (b * 2 + n * r)) ((a + b) * 2 + (n + n) * r)
    (DagSort.collectExpr a b n r)) with ⟨s2, w⟩
  rcases hr3 : s2.push (.comp ((n + n) * r) w par) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x⟩ := dag_pushes hIn [hr1, hr2, hr3]
  have hPrePar : OutPreBound D K par 1 := by
    simpa using outPreBound_parallel hD h1x hPrel hPrer
  have hPreW : OutPreBound D K w 1 := by
    refine outPreBound_of_bij_wire h2x fun x hx y hy hxy => ?_
    simp only [DagSort.collectExpr, WireExpr.eval, Nat.mod_zero, one_mul] at hxy
    split_ifs at hxy <;> omega
  have hPreRes : OutPreBound D K idx 1 := by
    simpa using outPreBound_comp hD h3x hPrePar hPreW
  have hArgPar : ArgPrevOk D K budget par (1 + max Cl Crt) :=
    argPrevOk_parallel hD h1x hArgl hArgr
  have hArgW : ArgPrevOk D K budget w 1 := argPrevOk_wire h2x
  have hArgRes : ArgPrevOk D K budget idx (3 + max Cl Crt) :=
    (argPrevOk_comp_outPre hD hB hK h3x hPrePar hArgPar hArgW hArgW.toInput).mono (by omega)
  exact ⟨hPreRes, hArgRes⟩

theorem buildHalves_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache}
    (hK : K.Valid D) {budget a b n r l rt Cl Crt ClIn CrtIn : ℕ} {st : DagState}
    (hIn : (st.buildHalves a b n r l rt).1.InDag D)
    (hAGl : AllGatesTrue D l) (hAGr : AllGatesTrue D rt)
    (hPrel : OutPreBound D K l 1) (hPrer : OutPreBound D K rt 1)
    (hArgl : ArgPrevOk D K budget l Cl) (hArgr : ArgPrevOk D K budget rt Crt)
    (hInl : InputArgPrevOk D K budget l ClIn) (hInr : InputArgPrevOk D K budget rt CrtIn) :
    let idx := (st.buildHalves a b n r l rt).2
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (3 + max Cl Crt) ∧
      InputArgPrevOk D K budget idx (2 + max ClIn CrtIn) := by
  obtain ⟨hPreRes, hArgRes⟩ := buildHalves_invariants_noAG hD hB hK hIn hPrel hPrer hArgl hArgr
  dsimp only [DagState.buildHalves] at hIn ⊢
  have h3x := DagState.inDag_push_getElem? hIn
  have h2In := DagState.inDag_push_prev hIn
  have h1x := DagState.inDag_push_getElem? (DagState.inDag_push_prev h2In)
  obtain ⟨hlIn, hrIn⟩ := hB.2.2.2.2.1 _ _ _ _ _ h1x
  have hAGpar := allGates_parallel hD h1x hAGl hAGr
  have hPrePar := outPreBound_parallel hD h1x hPrel hPrer
  have hInPar := inputArgPrevOk_parallel hD h1x hlIn hrIn hInl hInr
  refine ⟨allGates_comp_right hD h3x hAGpar, hPreRes, hArgRes, ?_⟩
  exact (inputArgPrevOk_comp_allGates hD hB hK h3x hAGpar hPrePar hInPar).mono (by omega)

/-- Both chains have the same preimage and predecessor budgets. A nonempty left
block needs the gate guarantee from the first circuit. With an empty block the
second circuit can supply it instead. The input bound uses the first guarantee. -/
private theorem buildChain_bounds {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache}
    (hK : K.Valid D) {budget input a b n m r fst snd Cf Cs CsIn : ℕ} {st : DagState}
    (hIn : (st.buildChain input a b n m r fst snd).1.InDag D)
    (hAG : AllGatesTrue D fst ∨ a = 0 ∧ AllGatesTrue D snd)
    (hPref : OutPreBound D K fst 1) (hPres : OutPreBound D K snd 1)
    (hArgf : ArgPrevOk D K budget fst Cf) (hArgs : ArgPrevOk D K budget snd Cs)
    (hIns : InputArgPrevOk D K budget snd CsIn) :
    let idx := (st.buildChain input a b n m r fst snd).2
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (4 + max (1 + max 1 Cs) (1 + max 1 CsIn + Cf)) ∧
      (AllGatesTrue D fst → ∀ {CfIn}, InputArgPrevOk D K budget fst CfIn →
        InputArgPrevOk D K budget idx (2 + CfIn)) := by
  dsimp only [DagState.buildChain] at hIn ⊢
  rcases hr1 : st.push (.wire (a * 2) (a * 2) idE) with ⟨s1, idn⟩
  rcases hr2 : s1.push (.parallel (a * 2) (n * r) idn snd) with ⟨s2, par⟩
  rcases hr3 : s2.push (.comp input par fst) with ⟨s3, inner⟩
  rcases hr4 : s3.push (.wire (a * 2 + (b * 2 + m * r)) ((a + b) * 2 + m * r) idE) with ⟨s4, w⟩
  rcases hr5 : s4.push (.comp input w inner) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  obtain ⟨hidIn, hsndIn⟩ := hB.2.2.2.2.1 par (a * 2) (n * r) idn snd h2x
  have hAGinner : AllGatesTrue D inner := by
    rcases hAG with hAGf | ⟨ha, hAGs⟩
    · exact allGates_comp_right hD h3x hAGf
    · refine allGates_comp_left hD h3x (allGates_parallel hD h2x ?_ hAGs)
      unfold AllGatesTrue
      rw [allGates_eval hD h1x]
      simp [DagNode.allGatesStep, ha]
  have hPreId : OutPreBound D K idn 1 := by
    simpa [WireExpr.fanout] using outPreBound_wire (K := K) h1x (by simp [WireExpr.Nondeg])
  have hPrePar : OutPreBound D K par 1 := by
    simpa using outPreBound_parallel hD h2x hPreId hPres
  have hPreInner : OutPreBound D K inner 1 := by
    simpa using outPreBound_comp hD h3x hPref hPrePar
  have hPreW : OutPreBound D K w 1 := by
    simpa [WireExpr.fanout] using outPreBound_wire (K := K) h4x (by simp [WireExpr.Nondeg])
  have hArgId := argPrevOk_wire (K := K) (budget := budget) h1x
  have hArgPar := argPrevOk_parallel hD h2x hArgId hArgs
  have hInPar := inputArgPrevOk_parallel hD h2x hidIn hsndIn hArgId.toInput hIns
  have hArgInner := argPrevOk_comp_outPre hD hB hK h3x hPref hArgf hArgPar hInPar
  have hArgW := argPrevOk_wire (K := K) (budget := budget) h4x
  refine ⟨allGates_comp_right hD h5x hAGinner, ?_, ?_, ?_⟩
  · simpa using outPreBound_comp hD h5x hPreInner hPreW
  · exact (argPrevOk_comp_outPre hD hB hK h5x hPreInner hArgInner hArgW hArgW.toInput).mono
      (by simp only [Nat.one_mul]; omega)
  · intro hAGf CfIn hInf
    have hInInner := inputArgPrevOk_comp_allGates hD hB hK h3x hAGf hPref hInf
    exact (inputArgPrevOk_comp_allGates hD hB hK h5x hAGinner hPreInner hInInner).mono (by omega)

theorem buildChain_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache}
    (hK : K.Valid D) {budget input a b n m r fst snd Cf Cs CfIn CsIn : ℕ} {st : DagState}
    (hIn : (st.buildChain input a b n m r fst snd).1.InDag D)
    (hAGf : AllGatesTrue D fst) (hPref : OutPreBound D K fst 1) (hPres : OutPreBound D K snd 1)
    (hArgf : ArgPrevOk D K budget fst Cf) (hArgs : ArgPrevOk D K budget snd Cs)
    (hInf : InputArgPrevOk D K budget fst CfIn) (hIns : InputArgPrevOk D K budget snd CsIn) :
    let idx := (st.buildChain input a b n m r fst snd).2
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (4 + max (1 + max 1 Cs) (1 + max 1 CsIn + Cf)) ∧
      InputArgPrevOk D K budget idx (2 + CfIn) := by
  obtain ⟨hAG, hPre, hArg, hInput⟩ :=
    buildChain_bounds hD hB hK hIn (.inl hAGf) hPref hPres hArgf hArgs hIns
  exact ⟨hAG, hPre, hArg, hInput hAGf hInf⟩

/-! ### Exact binary-tree `argPrevPredDesc` budget theorem on `buildSortTraceAux` -/

/-- Count how many leaf comparator pairs `q < 2 ^ (d - 1)` in `[loQ, hiQ)` intersect `[lo, hi)`. -/
def leafOverlapCount (r lo hi loQ hiQ : ℕ) : ℕ :=
  ((List.range' loQ (hiQ - loQ)).filter fun q =>
    decide (lo < (2 * q + 2) * r ∧ 2 * q * r < hi)).length

private theorem leafOverlapCount_zero_of_disj {r lo hi loQ hiQ : ℕ}
    (h : hi ≤ 2 * loQ * r ∨ 2 * hiQ * r ≤ lo) :
    leafOverlapCount r lo hi loQ hiQ = 0 := by
  unfold leafOverlapCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_range'] at hq
  simp only [decide_eq_true_eq]
  rcases h with h1 | h2
  · have : 2 * loQ * r ≤ 2 * q * r := Nat.mul_le_mul_right r (by omega)
    omega
  · have : (2 * q + 2) * r ≤ 2 * hiQ * r := Nat.mul_le_mul_right r (by omega)
    omega

private theorem leafOverlapCount_split {r lo hi loQ mid hiQ : ℕ}
    (h1 : loQ ≤ mid) (h2 : mid ≤ hiQ) :
    leafOverlapCount r lo hi loQ hiQ =
      leafOverlapCount r lo hi loQ mid + leafOverlapCount r lo hi mid hiQ := by
  unfold leafOverlapCount
  have hrange : List.range' loQ (hiQ - loQ) =
      List.range' loQ (mid - loQ) ++ List.range' mid (hiQ - mid) := by
    have h := List.range'_append (s := loQ) (m := mid - loQ) (n := hiQ - mid) (step := 1)
    simp only [Nat.one_mul, show loQ + (mid - loQ) = mid by omega,
      show mid - loQ + (hiQ - mid) = hiQ - loQ by omega] at h
    exact h.symm
  rw [hrange, List.filter_append, List.length_append]

private theorem range'_add_left (off loQ len : ℕ) :
    List.range' (off + loQ) len = (List.range' loQ len).map (off + ·) := by
  simp only [List.range'_eq_map_range, List.map_map, Function.comp_def, Nat.add_assoc]

private theorem leafOverlapCount_shift {r lo hi loQ hiQ off : ℕ} :
    leafOverlapCount r (lo - 2 * off * r) (hi - 2 * off * r) loQ hiQ =
      leafOverlapCount r lo hi (off + loQ) (off + hiQ) := by
  by_cases hr0 : r = 0
  · rw [leafOverlapCount_zero_of_disj (Or.inr (by simp [hr0])),
      leafOverlapCount_zero_of_disj (Or.inr (by simp [hr0]))]
  unfold leafOverlapCount
  rw [Nat.add_sub_add_left, range'_add_left, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun q _ => ?_
  have hpos : 0 < (2 * q + 2) * r := Nat.mul_pos (by omega) (by omega)
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, decide_eq_true_eq,
    show 2 * (off + q) * r = 2 * off * r + 2 * q * r by ring,
    show (2 * (off + q) + 2) * r = 2 * off * r + (2 * q + 2) * r by ring]
  omega

private theorem buildHalves_id_props {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {r id0 : ℕ} (hr : 0 < r)
    (hid0x : D.nodes[id0]? = some (.wire r r idE))
    {sc : DagState} (hHIn : (sc.buildHalves 0 0 1 r id0 id0).1.InDag D) :
    let h := (sc.buildHalves 0 0 1 r id0 id0).2
    (∃ a b, D.nodes[h]? = some (.comp ((1 + 1) * r) a b)) ∧
    K.arity h = 0 ∧ K.outputCount h = (1 + 1) * r ∧ D.allGates.getD h false = false ∧
    ∀ u < r + r, D.outDesc K D.nodes.length h u = some u := by
  have hid0_AG : D.allGates.getD id0 false = false := by
    rw [allGates_eval hD hid0x]; simp only [DagNode.allGatesStep, beq_eq_false_iff_ne]; omega
  dsimp only [DagState.buildHalves] at hHIn ⊢
  rcases hr1 : sc.push (.parallel (1 * r) (1 * r) id0 id0) with ⟨sc1, par⟩
  rcases hr2 : sc1.push (.wire (0 * 2 + 1 * r + (0 * 2 + 1 * r)) ((0 + 0) * 2 + (1 + 1) * r)
    (DagSort.collectExpr 0 0 1 r)) with ⟨sc2, w⟩
  simp only [hr1, hr2] at hHIn ⊢
  have h3x := DagState.inDag_push_getElem? hHIn
  have h3lt := DagState.inDag_push_lt hHIn
  have h2In : sc2.InDag D := DagState.inDag_push_prev hHIn
  obtain ⟨-, h1x, h2x⟩ := dag_pushes h2In [hr1, hr2]
  have h0 : (D.code id0).1 = [] := by rw [hD.code_eq hid0x]; rfl
  have hpar1 : (D.code par).1 = [] := by
    rw [hD.code_eq h1x]
    rcases hc0 : D.code id0 with ⟨g0, o0⟩
    rw [hc0] at h0; dsimp only at h0; subst h0
    simp [DagNode.eval, parallelCode, Circuit.appendCode, Circuit.compCode, hc0]
  have hw1 : (D.code w).1 = [] := by rw [hD.code_eq h2x]; rfl
  have hres_A : K.arity (sc2.push (.comp ((1 + 1) * r) w par)).2 = 0 := by
    rw [cacheArity hK _, hD.code_eq h3x]
    simp [DagNode.eval, Circuit.compCode, hpar1, hw1, dagArity]
  have hres_O : K.outputCount (sc2.push (.comp ((1 + 1) * r) w par)).2 = (1 + 1) * r := by
    rw [(hK _).2.1, hD.code_eq h3x, DagNode.eval, length_compCode_outputs, hD.code_eq h2x]
    simp [DagNode.eval]
  have hpar_AG : D.allGates.getD par false = false := by
    rw [allGates_eval hD h1x]; simp only [DagNode.allGatesStep, hid0_AG, Bool.and_self]
  have hw_AG : D.allGates.getD w false = false := by
    rw [allGates_eval hD h2x]; simp only [DagNode.allGatesStep, beq_eq_false_iff_ne]; omega
  have hres_AG : D.allGates.getD (sc2.push (.comp ((1 + 1) * r) w par)).2 false = false := by
    rw [allGates_eval hD h3x]; simp only [DagNode.allGatesStep, hw_AG, hpar_AG, Bool.or_self]
  refine ⟨⟨w, par, h3x⟩, hres_A, hres_O, hres_AG, fun u hu => ?_⟩
  rw [D.outDesc_eq hD hK D.nodes.length _ h3lt u, hD.code_eq h3x]
  have hid0Code : D.code id0 = ([], List.range r) := by
    rw [hD.code_eq hid0x]
    simp only [DagNode.eval, Prod.mk.injEq, true_and]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [WireExpr.wire_eq_eval, idE, WireExpr.eval]
  have hparCode : D.code par = ([], List.range (r + r)) := by
    rw [hD.code_eq h1x]
    dsimp only [DagNode.eval]
    rw [hid0Code]
    simp only [parallelCode, Circuit.appendCode, Circuit.compCode, List.nil_append, List.map_nil,
      List.length_nil, Nat.one_mul, Prod.mk.injEq, true_and]
    have hL : List.map (Circuit.compCodeWire (r + r)
        (([] : List (Circuits.Boolean.Op × List ℕ)), List.range r)) (List.range r) =
        List.range r := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hir : i < r := by simpa using hi2
        simp [Circuit.compCodeWire, hir]
    have hR : List.map (Circuit.shiftCodeWire (r + r) 0)
        (List.map (Circuit.compCodeWire (r + r)
          (([] : List (Circuits.Boolean.Op × List ℕ)), (List.range r).map (r + ·)))
          (List.range r)) =
        (List.range r).map (r + ·) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hir : i < r := by simpa using hi2
        simp [Circuit.compCodeWire, Circuit.shiftCodeWire, hir, show r + i < r + r by omega]
    rw [hL, hR, List.range_add]
  have hwEval : ∀ v < r + r, (DagSort.collectExpr 0 0 1 r).eval v = v := by
    intro v hv
    unfold DagSort.collectExpr
    simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.one_mul, WireExpr.eval,
      Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    by_cases hvr : v < r
    · simp [hvr]
    · simp [hvr]; omega
  simp only [DagNode.eval, Circuit.getElem?_compCode_snd, hD.code_eq h2x, getElem?_map_range,
    show u < (0 + 0) * 2 + (1 + 1) * r by omega, ↓reduceIte, WireExpr.wire_eq_eval,
    hwEval u hu, Option.map_some, hparCode, Circuit.compCodeWire, List.length_range, hu,
    List.getD_eq_getElem?_getD, List.getElem?_range hu, Option.getD_some]

private theorem buildLayer_one_argPrevPred {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {k r cmp : ℕ} {key : Fin k → Fin r} {asc : Bool}
    (hr : 0 < r) {sc : DagState}
    (hLIn : (sc.buildLayer r 1 cmp).1.InDag D)
    (hcmpL : D.nodes[cmp]? = some (.leaf (r + r) (comparator key asc).code)) :
    let l := (sc.buildLayer r 1 cmp).2
    AllGatesTrue D l ∧ K.arity l = K.arity cmp ∧ 0 < K.arity cmp ∧
    ∀ fl bg stps tgt lim',
      l < fl → fl ≤ D.nodes.length →
      D.argPrevPredDesc K D.allGates D.nodes.length fl bg l stps tgt 0 ((1 + 1) * r) lim' ≠
        .unknown ∧
      (K.arity l ≤ lim' →
        (∃ u < r + r, D.evalPred K D.nodes.length stps tgt u = true) →
        ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fl bg l stps tgt 0 ((1 + 1) * r) lim' =
          .hit j) := by
  have hAcPos : 0 < K.arity cmp := by
    rw [cacheArity hK cmp, hD.code_eq hcmpL, DagNode.eval, ← length_argWires]
    exact List.length_pos_of_mem ((comparator_props key asc).2.2 0 (by omega))
  dsimp only [DagState.buildLayer] at hLIn ⊢
  rcases hr1 : sc.push (.wire ((1 + 1) * r) (1 * (r + r)) (DagSort.gatherExpr 1 r)) with ⟨sc1, g⟩
  rcases hr2 : sc1.push (.replicate (r + r) 1 cmp) with ⟨sc2, rep⟩
  rcases hr3 : sc2.push (.comp ((1 + 1) * r) rep g) with ⟨sc3, inner⟩
  rcases hr4 : sc3.push (.wire (1 * (2 + (r + r))) (1 * 2 + (1 + 1) * r)
    (DagSort.layerScatterExpr 1 r)) with ⟨sc4, w⟩
  rcases hr5 : sc4.push (.comp ((1 + 1) * r) w inner) with ⟨sc5, l⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hLIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hLIn [hr1, hr2, hr3, hr4, hr5]
  have h1lt : g < D.nodes.length := (List.getElem?_eq_some_iff.mp h1x).choose
  have hAGrep : AllGatesTrue D rep :=
    allGates_replicate hD h2x (allGates_leaf hD hcmpL (comparator_props key asc).1)
  have hAGinner : AllGatesTrue D inner := allGates_comp_left hD h3x hAGrep
  have hAGl : AllGatesTrue D l := allGates_comp_right hD h5x hAGinner
  have hAGg : D.allGates.getD g false = false := by
    rw [allGates_eval hD h1x]; simp only [DagNode.allGatesStep, beq_eq_false_iff_ne]; omega
  have hAg := cacheArity_wire hD hK h1x
  have hArep : K.arity rep = K.arity cmp := by
    rw [cacheArity hK rep, hD.code_eq h2x, cacheArity hK cmp]
    simp [DagNode.eval, dagArity_replicateCode]
  have hAinner : K.arity inner = K.arity cmp := by
    rw [cacheArity_comp hD hK h3x, hArep, hAg, Nat.zero_add]
  have hAl : K.arity l = K.arity cmp := by
    rw [cacheArity_comp hD hK h5x, cacheArity_wire hD hK h4x, hAinner, Nat.add_zero]
  have hgOut : ∀ u < r + r, D.outDesc K D.nodes.length g u = some u := by
    intro u hu
    rw [D.outDesc_eq hD hK D.nodes.length g h1lt u, hD.code_eq h1x]
    have hev := DagSort.eval_gatherExpr 1 r ⟨u, by omega⟩
    have hga : (bitonicLayerCircuit.gather 1 r ⟨u, by omega⟩).val = u := by
      unfold bitonicLayerCircuit.gather
      have hsym : finProdFinEquiv.symm (⟨u, by omega⟩ : Fin (1 * (r + r))) =
          ((0 : Fin 1), (⟨u, hu⟩ : Fin (r + r))) := by
        apply finProdFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp [finProdFinEquiv_apply_val]
      rw [hsym]
      by_cases hur : u < r
      · have hca : (⟨u, hu⟩ : Fin (r + r)) = Fin.castAdd r ⟨u, hur⟩ := Fin.ext rfl
        rw [hca, bitonicLayerCircuit.pairInput, Fin.addCases_left]
        simp [finProdFinEquiv_apply_val]
      · have hna : (⟨u, hu⟩ : Fin (r + r)) = Fin.natAdd r ⟨u - r, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hna, bitonicLayerCircuit.pairInput, Fin.addCases_right]
        simp [finProdFinEquiv_apply_val]; omega
    simp only [DagNode.eval, getElem?_map_range, show u < 1 * (r + r) by omega, ↓reduceIte,
      WireExpr.wire_eq_eval, Option.some.injEq]
    exact hev.trans hga
  have hsupG : (D.childSupportImage K g 0 ((1 + 1) * r)).1 = 0 ∧
      0 < (D.childSupportImage K g 0 ((1 + 1) * r)).2 := by
    have h0 : (D.code g).2[0]? = some 0 := by
      rw [← D.outDesc_eq hD hK D.nodes.length g h1lt 0]; exact hgOut 0 (by omega)
    have hspec := childSupportImage_spec hD hK (c := g) (lo := 0) (hi := (1 + 1) * r) (o := 0)
      (u := 0) (by rw [hD.code_eq h1x]; simp [DagNode.eval]; omega) h0
      (by rw [D.inputs_of_getElem? h1x]; simp [DagNode.inputs]; omega) le_rfl (by omega)
    omega
  have hlt5 : inner < l := hD.lt h5x (by simp [DagNode.children])
  have hlt3 : rep < inner := hD.lt h3x (by simp [DagNode.children])
  have hlt2 : cmp < rep := hD.lt h2x (by simp [DagNode.children])
  refine ⟨hAGl, hAl, hAcPos, fun fl bg stps tgt lim' hfl hfln => ?_⟩
  cases fl with
  | zero => omega
  | succ fl1 =>
    unfold argPrevPredDesc
    by_cases hlim0 : lim' = 0
    · simp only [hlim0, true_or, ↓reduceIte]
      exact ⟨by simp, fun hge _ => by omega⟩
    · have hnt1 : ¬ (lim' = 0 ∨ (1 + 1) * r ≤ 0) := by omega
      have hAGin' : D.allGates.getD inner false = true := hAGinner
      simp only [hnt1, ↓reduceIte, h5x, hAGin', or_true]
      cases fl1 with
      | zero => omega
      | succ fl2 =>
        unfold argPrevPredDesc
        have hminPos : 0 < min lim' (K.arity inner) := by rw [hAinner]; omega
        have hnt2 : ¬ (min lim' (K.arity inner) = 0 ∨ (1 + 1) * r ≤ 0) := by omega
        simp only [hnt2, ↓reduceIte, h3x, hAg, hAGg, Nat.sub_zero]
        have hnotle : ¬ (min lim' (K.arity inner) ≤ 0 ∨ false = true) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        cases fl2 with
        | zero => omega
        | succ fl3 =>
          unfold argPrevPredDesc
          set sup := D.childSupportImage K g 0 ((1 + 1) * r)
          have hnt3 : ¬ (min lim' (K.arity inner) = 0 ∨ sup.2 ≤ sup.1) := by omega
          simp only [hnt3, ↓reduceIte, h2x]
          have hnot3 : ¬ (K.arity cmp = 0 ∨ 1 = 0 ∨ r + r = 0) := by omega
          have hqLo : sup.1 / (r + r) = 0 := by rw [hsupG.1]; simp
          have hqHi : min 1 ((sup.2 + (r + r) - 1) / (r + r)) = 1 := by
            have : 1 ≤ (sup.2 + (r + r) - 1) / (r + r) :=
              (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
            omega
          have hqMax : min (1 - 1) ((min lim' (K.arity inner) - 1) / K.arity cmp) = 0 := by simp
          have hlimRep : min (K.arity cmp) (min lim' (K.arity inner) - 0 * K.arity cmp) =
              min lim' (K.arity cmp) := by rw [hAinner]; omega
          simp only [hnot3, ↓reduceIte, hqLo, hqHi, show ¬ (1 ≤ 0) by omega, hqMax,
            show ¬ (0 < 0) by omega, hlimRep]
          unfold replicatePrevLoop
          simp only [↓reduceIte, Nat.zero_mul, Nat.sub_zero, le_rfl]
          cases fl3 with
          | zero => omega
          | succ fl4 =>
            unfold argPrevPredDesc
            have hnt4 : ¬ (min lim' (K.arity cmp) = 0 ∨ min (r + r) sup.2 ≤ 0) := by omega
            simp only [hsupG.1, hnt4, ↓reduceIte, hcmpL]
            set Q := fun u => decide (u < r + r) &&
              D.evalPred K D.nodes.length (.shift 0 :: .out g (some ((1 + 1) * r)) :: stps) tgt u
            cases hopt : listPrevIdx (argWires (comparator key asc).code) Q
                (min lim' (K.arity cmp)) with
            | none =>
              simp only [PrevResult.ofOption]
              refine ⟨by simp, fun hge ⟨u, hu, hev⟩ => ?_⟩
              exfalso
              have hminEq : min lim' (K.arity cmp) =
                  (argWires (comparator key asc).code).length := by
                have hcA : K.arity cmp = (argWires (comparator key asc).code).length := by
                  rw [cacheArity hK cmp, hD.code_eq hcmpL, DagNode.eval, ← length_argWires]
                rw [hAl] at hge; omega
              rw [hminEq] at hopt
              have hmem : u ∈ argWires (comparator key asc).code :=
                (comparator_props key asc).2.2 u hu
              have hQu : Q u = true := by
                simp only [Q, decide_eq_true hu, Bool.true_and, evalPred_shift, Nat.zero_add,
                  evalPred_out_some, hgOut u hu, decide_eq_true (show u < (1 + 1) * r by omega),
                  Bool.true_and, hev]
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
              have hF := (listPrevIdx_eq_none_iff.1 hopt) idx (by omega) u
                (by rw [List.getElem?_eq_getElem hidx, hget])
              rw [hQu] at hF; cases hF
            | some j =>
              simp only [PrevResult.ofOption, Nat.zero_add]
              exact ⟨by simp, fun _ _ => ⟨j, rfl⟩⟩

private theorem buildChain_merge_one {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} (hK : K.Valid D)
    {r l hm cmp : ℕ} (hr : 0 < r) {sc : DagState}
    (hMIn : (sc.buildChain ((1 + 1) * r) 1 (0 + 0) (1 + 1) (1 + 1) r l hm).1.InDag D)
    (hAGl : AllGatesTrue D l) (hAl : K.arity l = K.arity cmp) (hAcPos : 0 < K.arity cmp)
    (hAhm : K.arity hm = 0)
    (hLP : ∀ fl bg stps tgt lim', l < fl → fl ≤ D.nodes.length →
      D.argPrevPredDesc K D.allGates D.nodes.length fl bg l stps tgt 0 ((1 + 1) * r) lim' ≠
        .unknown ∧
      (K.arity l ≤ lim' →
        (∃ u < r + r, D.evalPred K D.nodes.length stps tgt u = true) →
        ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fl bg l stps tgt 0 ((1 + 1) * r) lim' =
          .hit j)) :
    let m := (sc.buildChain ((1 + 1) * r) 1 (0 + 0) (1 + 1) (1 + 1) r l hm).2
    AllGatesTrue D m ∧ K.arity m = K.arity cmp ∧
    ∀ fl bg stps tgt lim', m < fl → fl ≤ D.nodes.length →
      D.argPrevPredDesc K D.allGates D.nodes.length fl bg m stps tgt 0 ((1 + 1) * r) lim' ≠
        .unknown ∧
      (K.arity m ≤ lim' →
        (∃ u < r + r, D.evalPred K D.nodes.length stps tgt u = true) →
        ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fl bg m stps tgt 0 ((1 + 1) * r) lim' =
          .hit j) := by
  dsimp only [DagState.buildChain] at hMIn ⊢
  rcases hr1 : sc.push (.wire (1 * 2) (1 * 2) idE) with ⟨sc1, idn⟩
  rcases hr2 : sc1.push (.parallel (1 * 2) ((1 + 1) * r) idn hm) with ⟨sc2, par⟩
  rcases hr3 : sc2.push (.comp ((1 + 1) * r) par l) with ⟨sc3, inner⟩
  rcases hr4 : sc3.push (.wire (1 * 2 + ((0 + 0) * 2 + (1 + 1) * r))
    ((1 + (0 + 0)) * 2 + (1 + 1) * r) idE) with ⟨sc4, w⟩
  rcases hr5 : sc4.push (.comp ((1 + 1) * r) w inner) with ⟨sc5, m⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hMIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hMIn [hr1, hr2, hr3, hr4, hr5]
  have hAGinner : AllGatesTrue D inner := allGates_comp_right hD h3x hAGl
  have hAGm : AllGatesTrue D m := allGates_comp_right hD h5x hAGinner
  have hAidn := cacheArity_wire hD hK h1x
  have hApar : K.arity par = 0 := by
    rw [cacheArity hK par, hD.code_eq h2x, DagNode.eval, dagArity_dagParallelCode,
      ← cacheArity hK idn, ← cacheArity hK hm, hAidn, hAhm]
  have hAinner : K.arity inner = K.arity cmp := by
    rw [cacheArity_comp hD hK h3x, hApar, hAl, Nat.add_zero]
  have hAm : K.arity m = K.arity cmp := by
    rw [cacheArity_comp hD hK h5x, cacheArity_wire hD hK h4x, hAinner, Nat.add_zero]
  have hlt5 : inner < m := hD.lt h5x (by simp [DagNode.children])
  have hlt3 : l < inner := hD.lt h3x (by simp [DagNode.children])
  refine ⟨hAGm, hAm, fun fl bg stps tgt lim' hfl hfln => ?_⟩
  cases fl with
  | zero => omega
  | succ fl1 =>
    unfold argPrevPredDesc
    by_cases hlim0 : lim' = 0
    · simp only [hlim0, true_or, ↓reduceIte]
      exact ⟨by simp, fun hge _ => by omega⟩
    · have hnt1 : ¬ (lim' = 0 ∨ (1 + 1) * r ≤ 0) := by omega
      have hAGin' : D.allGates.getD inner false = true := hAGinner
      simp only [hnt1, ↓reduceIte, h5x, hAGin', or_true]
      cases fl1 with
      | zero => omega
      | succ fl2 =>
        unfold argPrevPredDesc
        have hminPos : 0 < min lim' (K.arity inner) := by rw [hAinner]; omega
        have hnt2 : ¬ (min lim' (K.arity inner) = 0 ∨ (1 + 1) * r ≤ 0) := by omega
        have hAGl' : D.allGates.getD l false = true := hAGl
        simp only [hnt2, ↓reduceIte, h3x, hAGl', or_true]
        have hminEq : min (min lim' (K.arity inner)) (K.arity l) = min lim' (K.arity l) := by
          rw [hAinner, hAl]; omega
        rw [hminEq]
        have hLres := hLP fl2 bg stps tgt (min lim' (K.arity l)) (by omega) (by omega)
        exact ⟨hLres.1, fun hge hex => hLres.2 (by rw [hAm] at hge; rw [hAl]; omega) hex⟩

private theorem buildChain_sort_one {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} (hK : K.Valid D)
    {r hs m cmp : ℕ} (hr : 0 < r) {sc : DagState}
    (hSIn : (sc.buildChain ((1 + 1) * r) (0 + 0) 1 (1 + 1) (1 + 1) r hs m).1.InDag D)
    (hhsx : ∃ a b, D.nodes[hs]? = some (.comp ((1 + 1) * r) a b))
    (hAhs : K.arity hs = 0) (hOhs : K.outputCount hs = (1 + 1) * r)
    (hAGhs : D.allGates.getD hs false = false)
    (hhsOut : ∀ u < r + r, D.outDesc K D.nodes.length hs u = some u)
    (hAGm : AllGatesTrue D m) (hAm : K.arity m = K.arity cmp) (hAcPos : 0 < K.arity cmp)
    (hMP : ∀ fl bg stps tgt lim', m < fl → fl ≤ D.nodes.length →
      D.argPrevPredDesc K D.allGates D.nodes.length fl bg m stps tgt 0 ((1 + 1) * r) lim' ≠
        .unknown ∧
      (K.arity m ≤ lim' →
        (∃ u < r + r, D.evalPred K D.nodes.length stps tgt u = true) →
        ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fl bg m stps tgt 0 ((1 + 1) * r) lim' =
          .hit j)) :
    let sN := (sc.buildChain ((1 + 1) * r) (0 + 0) 1 (1 + 1) (1 + 1) r hs m).2
    0 < K.arity sN ∧
    ∀ fl bg stps tgt lo' hi' lim', sN < fl → fl ≤ D.nodes.length →
      D.argPrevPredDesc K D.allGates D.nodes.length fl bg sN stps tgt lo' hi' lim' ≠ .unknown ∧
      (K.arity sN ≤ lim' →
        (∃ u < r + r, lo' ≤ u ∧ u < hi' ∧ D.evalPred K D.nodes.length stps tgt u = true) →
        ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fl bg sN stps tgt lo' hi' lim' =
          .hit j) := by
  dsimp only [DagState.buildChain] at hSIn ⊢
  rcases hr1 : sc.push (.wire ((0 + 0) * 2) ((0 + 0) * 2) idE) with ⟨sc1, idn⟩
  rcases hr2 : sc1.push (.parallel ((0 + 0) * 2) ((1 + 1) * r) idn m) with ⟨sc2, par⟩
  rcases hr3 : sc2.push (.comp ((1 + 1) * r) par hs) with ⟨sc3, inner⟩
  rcases hr4 : sc3.push (.wire ((0 + 0) * 2 + (1 * 2 + (1 + 1) * r))
    (((0 + 0) + 1) * 2 + (1 + 1) * r) idE) with ⟨sc4, w⟩
  rcases hr5 : sc4.push (.comp ((1 + 1) * r) w inner) with ⟨sc5, sN⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hSIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hSIn [hr1, hr2, hr3, hr4, hr5]
  have hAGidn : AllGatesTrue D idn := by
    unfold AllGatesTrue; rw [allGates_eval hD h1x]; simp [DagNode.allGatesStep]
  have hAGpar : AllGatesTrue D par := allGates_parallel hD h2x hAGidn hAGm
  have hAGinner : AllGatesTrue D inner := allGates_comp_left hD h3x hAGpar
  have hAidn := cacheArity_wire hD hK h1x
  have hApar : K.arity par = K.arity cmp := by
    rw [cacheArity hK par, hD.code_eq h2x, DagNode.eval, dagArity_dagParallelCode,
      ← cacheArity hK idn, ← cacheArity hK m, hAidn, hAm, Nat.zero_add]
  have hAinner : K.arity inner = K.arity cmp := by
    rw [cacheArity_comp hD hK h3x, hApar, hAhs, Nat.zero_add]
  have hAsN : K.arity sN = K.arity cmp := by
    rw [cacheArity_comp hD hK h5x, cacheArity_wire hD hK h4x, hAinner, Nat.add_zero]
  obtain ⟨ha, hb, hhsx'⟩ := hhsx
  have hlt5 : inner < sN := hD.lt h5x (by simp [DagNode.children])
  have hlt3 : par < inner := hD.lt h3x (by simp [DagNode.children])
  have hlt2 : m < par := hD.lt h2x (by simp [DagNode.children])
  refine ⟨by omega, fun fl bg stps tgt lo' hi' lim' hfl hfln => ?_⟩
  cases fl with
  | zero => omega
  | succ fl1 =>
    unfold argPrevPredDesc
    by_cases htriv : lim' = 0 ∨ hi' ≤ lo'
    · simp only [htriv, ↓reduceIte]
      refine ⟨by simp, fun hge ⟨u, _, hlo, hhi, _⟩ => ?_⟩
      rcases htriv with rfl | hle <;> omega
    · have hAGin' : D.allGates.getD inner false = true := hAGinner
      simp only [htriv, ↓reduceIte, h5x, hAGin', or_true]
      cases fl1 with
      | zero => omega
      | succ fl2 =>
        unfold argPrevPredDesc
        have hminPos : 0 < min lim' (K.arity inner) := by rw [hAinner]; omega
        have hnt2 : ¬ (min lim' (K.arity inner) = 0 ∨ hi' ≤ lo') := by omega
        simp only [hnt2, ↓reduceIte, h3x, hAhs, hAGhs, Nat.sub_zero]
        have hnotle : ¬ (min lim' (K.arity inner) ≤ 0 ∨ false = true) := by simp; omega
        simp only [hnotle, ↓reduceIte]
        have hsupHs' : D.childSupportImage K hs lo' hi' = (0, (1 + 1) * r) := by
          simp [childSupportImage, hhsx', hOhs]
        rw [hsupHs']
        cases fl2 with
        | zero => omega
        | succ fl3 =>
          unfold argPrevPredDesc
          have hnt3 : ¬ (min lim' (K.arity inner) = 0 ∨ (1 + 1) * r ≤ 0) := by omega
          simp only [hnt3, ↓reduceIte, h2x, hAidn, Nat.zero_add, Nat.zero_mul, Nat.sub_zero]
          have hnotle2 : ¬ (min lim' (K.arity inner) ≤ 0 ∨ (1 + 1) * r ≤ 0) := by omega
          simp only [hnotle2, ↓reduceIte]
          have hMres := hMP fl3 bg (.shift 0 :: .out hs (some ((1 + 1) * r)) :: stps) tgt
            (min lim' (K.arity inner)) (by omega) (by omega)
          cases hmr : D.argPrevPredDesc K D.allGates D.nodes.length fl3 bg m
              (.shift 0 :: .out hs (some ((1 + 1) * r)) :: stps) tgt 0 ((1 + 1) * r)
              (min lim' (K.arity inner)) with
          | hit j =>
            exact ⟨by simp, fun _ _ => ⟨j, rfl⟩⟩
          | unknown => exact absurd hmr hMres.1
          | miss =>
            simp only [le_rfl, ↓reduceIte]
            refine ⟨by simp, fun hge ⟨u, hu, _, _, hev⟩ => ?_⟩
            have hhit := hMres.2 (by rw [hAm, ← hAinner]; rw [hAsN] at hge; omega) ⟨u, hu, by
              simp only [evalPred_shift, Nat.zero_add, evalPred_out_some, hhsOut u hu,
                decide_eq_true (show u < (1 + 1) * r by omega), Bool.true_and, hev]⟩
            obtain ⟨j, hj⟩ := hhit
            rw [hmr] at hj; cases hj

private theorem buildLayer_extends (s : DagState) (r n cmp : ℕ) :
    s.Extends (s.buildLayer r n cmp).1 := by
  dsimp only [DagState.buildLayer]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

private theorem buildHalves_extends (s : DagState) (a b n r l rt : ℕ) :
    s.Extends (s.buildHalves a b n r l rt).1 := by
  dsimp only [DagState.buildHalves]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

private theorem buildChain_extends (s : DagState) (input a b n m r fst snd : ℕ) :
    s.Extends (s.buildChain input a b n m r fst snd).1 := by
  dsimp only [DagState.buildChain]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

/-- The two sorting roots, for the true and false comparator directions respectively.
The preceding two indices in the builder result are the merge roots. -/
abbrev sortTraceRoots (result : DagState × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ := result.2.2.2

/-- Decompose a nonempty sorting trace in a fixed DAG. The recursive trace, the two
comparator layers, the three paired halves and the four chains all lie in that DAG.
Carry their defining equations alongside the intermediate membership proofs. -/
theorem buildSortTraceAux_succ_cases {D : AugDag} {r cmpT cmpF d : ℕ} {st : DagState}
    (hIn : (DagState.buildSortTraceAux r cmpT cmpF (d + 1) st).1.InDag D) {P : Prop}
    (step :
      let n := arity d
      let mt := mergeTraceSize d
      let stz := sortTraceSize d
      ∀ s₀ mT mF sT sF, DagState.buildSortTraceAux r cmpT cmpF d st = (s₀, mT, mF, sT, sF) →
        s₀.InDag D →
      ∀ s₁ lT, s₀.buildLayer r n cmpT = (s₁, lT) → s₁.InDag D →
      ∀ s₂ lF, s₁.buildLayer r n cmpF = (s₂, lF) → s₂.InDag D →
      ∀ s₃ hmT, s₂.buildHalves mt mt n r mT mT = (s₃, hmT) → s₃.InDag D →
      ∀ s₄ hmF, s₃.buildHalves mt mt n r mF mF = (s₄, hmF) → s₄.InDag D →
      ∀ s₅ mT', s₄.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lT hmT = (s₅, mT') →
        s₅.InDag D →
      ∀ s₆ mF', s₅.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lF hmF = (s₆, mF') →
        s₆.InDag D →
      ∀ s₇ hs, s₆.buildHalves stz stz n r sT sF = (s₇, hs) → s₇.InDag D →
      ∀ s₈ sT', s₇.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1)) (n + n) (n + n) r
        hs mT' = (s₈, sT') → s₈.InDag D →
      ∀ s₉ sF', s₈.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1)) (n + n) (n + n) r
        hs mF' = (s₉, sF') → s₉.InDag D →
      DagState.buildSortTraceAux r cmpT cmpF (d + 1) st = (s₉, mT', mF', sT', sF') → P) : P := by
  dsimp only [DagState.buildSortTraceAux] at hIn
  rcases hr0 : DagState.buildSortTraceAux r cmpT cmpF d st with ⟨s0, mT, mF, sT, sF⟩
  rw [hr0] at hIn
  dsimp only at hIn
  set n := arity d
  set mt := mergeTraceSize d
  set stz := sortTraceSize d
  rcases hr1 : s0.buildLayer r n cmpT with ⟨s1, lT⟩
  rcases hr2 : s1.buildLayer r n cmpF with ⟨s2, lF⟩
  rcases hr3 : s2.buildHalves mt mt n r mT mT with ⟨s3, hmT⟩
  rcases hr4 : s3.buildHalves mt mt n r mF mF with ⟨s4, hmF⟩
  rcases hr5 : s4.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lT hmT with ⟨s5, mT'⟩
  rcases hr6 : s5.buildChain ((n + n) * r) n (mt + mt) (n + n) (n + n) r lF hmF with ⟨s6, mF'⟩
  rcases hr7 : s6.buildHalves stz stz n r sT sF with ⟨s7, hs⟩
  rcases hr8 : s7.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1)) (n + n) (n + n) r
    hs mT' with ⟨s8, sT'⟩
  rcases hr9 : s8.buildChain ((n + n) * r) (stz + stz) (mergeTraceSize (d + 1)) (n + n) (n + n) r
    hs mF' with ⟨s9, sF'⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9] at hIn
  have hIn8 : s8.InDag D := (buildChain_extends ..).inDag (by rw [hr9]; exact hIn)
  have hIn7 : s7.InDag D := (buildChain_extends ..).inDag (by rw [hr8]; exact hIn8)
  have hIn6 : s6.InDag D := (buildHalves_extends ..).inDag (by rw [hr7]; exact hIn7)
  have hIn5 : s5.InDag D := (buildChain_extends ..).inDag (by rw [hr6]; exact hIn6)
  have hIn4 : s4.InDag D := (buildChain_extends ..).inDag (by rw [hr5]; exact hIn5)
  have hIn3 : s3.InDag D := (buildHalves_extends ..).inDag (by rw [hr4]; exact hIn4)
  have hIn2 : s2.InDag D := (buildHalves_extends ..).inDag (by rw [hr3]; exact hIn3)
  have hIn1 : s1.InDag D := (buildLayer_extends ..).inDag (by rw [hr2]; exact hIn2)
  have hIn0 : s0.InDag D := (buildLayer_extends ..).inDag (by rw [hr1]; exact hIn1)
  refine step s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
    s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
    s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn ?_
  rw [DagState.buildSortTraceAux, hr0]
  simp only [n, mt, stz] at hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]

private theorem buildSortTraceAux_one_argPrevPred {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {k r cmpT cmpF : ℕ} {key : Fin k → Fin r}
    {st : DagState} (hr : 0 < r)
    (hIn : (DagState.buildSortTraceAux r cmpT cmpF 1 st).1.InDag D)
    (hcmpT : D.nodes[cmpT]? = some (.leaf (r + r) (comparator key true).code))
    (hcmpF : D.nodes[cmpF]? = some (.leaf (r + r) (comparator key false).code)) :
    let roots := sortTraceRoots (DagState.buildSortTraceAux r cmpT cmpF 1 st)
    ∀ (b : Bool),
      let idx := if b then roots.1 else roots.2
      0 < K.arity idx ∧
      ∀ fuel budget steps target lo hi lim,
        idx < fuel → fuel ≤ D.nodes.length →
        D.argPrevPredDesc K D.allGates D.nodes.length fuel budget idx steps target lo hi lim ≠
          .unknown ∧
        (K.arity idx ≤ lim →
          (∃ u < r + r, lo ≤ u ∧ u < hi ∧
            D.evalPred K D.nodes.length steps target u = true) →
          ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fuel budget idx
            steps target lo hi lim = .hit j) := by
  refine buildSortTraceAux_succ_cases hIn ?_
  clear hIn
  intro n mt stz s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
    s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
    s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn hres
  rw [hres]
  dsimp only
  rcases hp : st.push (.wire r r idE) with ⟨s, id0⟩
  simp only [DagState.buildSortTraceAux, hp, Prod.mk.injEq] at hr0
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr0
  simp only [n, mt, stz, arity, mergeTraceSize, sortTraceSize]
    at hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
  obtain ⟨-, hid0x⟩ := hIn0.of_push hp
  have hLT := buildLayer_one_argPrevPred hD hK hr (by rw [hr1]; exact hIn1) hcmpT
  rw [hr1] at hLT; obtain ⟨hAGlT, hAlT, hAcT, hLP_T⟩ := hLT
  have hLF := buildLayer_one_argPrevPred hD hK hr (by rw [hr2]; exact hIn2) hcmpF
  rw [hr2] at hLF; obtain ⟨hAGlF, hAlF, hAcF, hLP_F⟩ := hLF
  have hHMT := buildHalves_id_props hD hK hr hid0x (by rw [hr3]; exact hIn3); rw [hr3] at hHMT
  have hHMF := buildHalves_id_props hD hK hr hid0x (by rw [hr4]; exact hIn4); rw [hr4] at hHMF
  have hHS := buildHalves_id_props hD hK hr hid0x (by rw [hr7]; exact hIn7); rw [hr7] at hHS
  have hMT := buildChain_merge_one hD hK hr (by rw [hr5]; exact hIn5) hAGlT hAlT hAcT hHMT.2.1 hLP_T
  rw [hr5] at hMT; obtain ⟨hAGmT, hAmT, hMP_T⟩ := hMT
  have hMF := buildChain_merge_one hD hK hr (by rw [hr6]; exact hIn6) hAGlF hAlF hAcF hHMF.2.1 hLP_F
  rw [hr6] at hMF; obtain ⟨hAGmF, hAmF, hMP_F⟩ := hMF
  intro b
  cases b
  · have hSF := buildChain_sort_one hD hK hr (by rw [hr9]; exact hIn) hHS.1 hHS.2.1 hHS.2.2.1
      hHS.2.2.2.1 hHS.2.2.2.2 hAGmF hAmF hAcF hMP_F
    simpa [hr9] using hSF
  · have hST := buildChain_sort_one hD hK hr (by rw [hr8]; exact hIn8) hHS.1 hHS.2.1 hHS.2.2.1
      hHS.2.2.2.1 hHS.2.2.2.2 hAGmT hAmT hAcT hMP_T
    simpa [hr8] using hST

/-! ### Complete `buildSortTraceAux`, `buildSortTrace`, and `buildBitonicSort` bounds -/

private theorem buildChain_invariants_zeroA {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget input b n m r fst snd Cf Cs CsIn : ℕ} {st : DagState}
    (hIn : (st.buildChain input 0 b n m r fst snd).1.InDag D)
    (hAGs : AllGatesTrue D snd) (hPref : OutPreBound D K fst 1) (hPres : OutPreBound D K snd 1)
    (hArgf : ArgPrevOk D K budget fst Cf) (hArgs : ArgPrevOk D K budget snd Cs)
    (hIns : InputArgPrevOk D K budget snd CsIn) :
    let idx := (st.buildChain input 0 b n m r fst snd).2
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (4 + max (1 + max 1 Cs) (1 + max 1 CsIn + Cf)) := by
  obtain ⟨hAG, hPre, hArg, -⟩ :=
    buildChain_bounds hD hB hK hIn (.inr ⟨rfl, hAGs⟩) hPref hPres hArgf hArgs hIns
  exact ⟨hAG, hPre, hArg⟩

theorem buildSortTraceAux_extends (r cmpT cmpF : ℕ) :
    ∀ d (s : DagState), s.Extends (DagState.buildSortTraceAux r cmpT cmpF d s).1
  | 0, s => DagState.push_extends s _
  | d + 1, s => by
    dsimp only [DagState.buildSortTraceAux]
    rcases hr0 : DagState.buildSortTraceAux r cmpT cmpF d s with ⟨s0, mT, mF, sT, sF⟩
    dsimp only
    have e0 : s.Extends s0 := by
      have := buildSortTraceAux_extends r cmpT cmpF d s; rwa [hr0] at this
    exact e0.trans ((buildLayer_extends _ _ _ _).trans ((buildLayer_extends _ _ _ _).trans
      ((buildHalves_extends _ _ _ _ _ _ _).trans ((buildHalves_extends _ _ _ _ _ _ _).trans
        ((buildChain_extends _ _ _ _ _ _ _ _ _).trans ((buildChain_extends _ _ _ _ _ _ _ _ _).trans
          ((buildHalves_extends _ _ _ _ _ _ _).trans ((buildChain_extends _ _ _ _ _ _ _ _ _).trans
            (buildChain_extends _ _ _ _ _ _ _ _ _)))))))))

/-- Merge root for the true direction in a sorting trace. -/
abbrev mergeTraceTrue (result : DagState × ℕ × ℕ × ℕ × ℕ) : ℕ := result.2.1

/-- Merge root for the false direction in a sorting trace. -/
abbrev mergeTraceFalse (result : DagState × ℕ × ℕ × ℕ × ℕ) : ℕ := result.2.2.1

theorem buildSortTraceAux_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget r cmpT cmpF : ℕ}
    (hAGcT : AllGatesTrue D cmpT) (hAGcF : AllGatesTrue D cmpF)
    (hPrecT : OutPreBound D K cmpT 1) (hPrecF : OutPreBound D K cmpF 1)
    (hArgcT : ArgPrevOk D K budget cmpT 1) (hArgcF : ArgPrevOk D K budget cmpF 1) :
    ∀ d (st : DagState), (DagState.buildSortTraceAux r cmpT cmpF d st).1.InDag D →
      let result := DagState.buildSortTraceAux r cmpT cmpF d st
      let mergeT := mergeTraceTrue result
      let mergeF := mergeTraceFalse result
      let sortT := (sortTraceRoots result).1
      let sortF := (sortTraceRoots result).2
      (d = 0 →
        OutPreBound D K mergeT 1 ∧ OutPreBound D K mergeF 1 ∧
        OutPreBound D K sortT 1 ∧ OutPreBound D K sortF 1 ∧
        ArgPrevOk D K budget mergeT 1 ∧ ArgPrevOk D K budget mergeF 1 ∧
        ArgPrevOk D K budget sortT 1 ∧ ArgPrevOk D K budget sortF 1) ∧
      (1 ≤ d →
        AllGatesTrue D mergeT ∧ AllGatesTrue D mergeF ∧
        AllGatesTrue D sortT ∧ AllGatesTrue D sortF ∧
        OutPreBound D K mergeT 1 ∧ OutPreBound D K mergeF 1 ∧
        OutPreBound D K sortT 1 ∧ OutPreBound D K sortF 1 ∧
        ArgPrevOk D K budget mergeT (17 * d) ∧ ArgPrevOk D K budget mergeF (17 * d) ∧
        InputArgPrevOk D K budget mergeT 7 ∧ InputArgPrevOk D K budget mergeF 7 ∧
        ArgPrevOk D K budget sortT (25 * d) ∧ ArgPrevOk D K budget sortF (25 * d) ∧
        InputArgPrevOk D K budget sortT (18 + 4 * d) ∧
        InputArgPrevOk D K budget sortF (18 + 4 * d))
  | 0, st, hIn => by
    dsimp only [DagState.buildSortTraceAux] at hIn ⊢
    rcases hr0 : st.push (.wire r r idE) with ⟨s0, id0⟩
    rw [hr0] at hIn; dsimp only at hIn ⊢
    obtain ⟨-, h0x⟩ := hIn.of_push hr0
    have hPre0 : OutPreBound D K id0 1 := by
      simpa [WireExpr.fanout] using outPreBound_wire (K := K) h0x (by simp [WireExpr.Nondeg])
    have hArg0 : ArgPrevOk D K budget id0 1 := argPrevOk_wire h0x
    exact ⟨fun _ => ⟨hPre0, hPre0, hPre0, hPre0, hArg0, hArg0, hArg0, hArg0⟩, fun h => by omega⟩
  | d + 1, st, hIn => by
    refine buildSortTraceAux_succ_cases hIn ?_
    clear hIn
    intro n mt stz s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
      s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
      s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn hres
    rw [hres]
    clear hres
    dsimp only
    have hLT := buildLayer_invariants hD hB hK (by rw [hr1]; exact hIn1) hAGcT hPrecT hArgcT
    rw [hr1] at hLT; obtain ⟨hAGlT, hPrelT, hArglT, hInlT⟩ := hLT
    have hLF := buildLayer_invariants hD hB hK (by rw [hr2]; exact hIn2) hAGcF hPrecF hArgcF
    rw [hr2] at hLF; obtain ⟨hAGlF, hPrelF, hArglF, hInlF⟩ := hLF
    have hIH := buildSortTraceAux_invariants hD hB hK hAGcT hAGcF hPrecT hPrecF hArgcT hArgcF d st
      (by rw [hr0]; exact hIn0)
    rw [hr0] at hIH
    refine ⟨fun h => by omega, fun _ => ?_⟩
    cases d with
    | zero =>
      obtain ⟨hPmT, hPmF, hPsT, hPsF, hAmT, hAmF, hAsT, hAsF⟩ := hIH.1 rfl
      have hHMT :=
        buildHalves_invariants_noAG hD hB hK (by rw [hr3]; exact hIn3) hPmT hPmT hAmT hAmT
      rw [hr3] at hHMT
      have hHMF :=
        buildHalves_invariants_noAG hD hB hK (by rw [hr4]; exact hIn4) hPmF hPmF hAmF hAmF
      rw [hr4] at hHMF
      have hMT' := buildChain_invariants hD hB hK (by rw [hr5]; exact hIn5) hAGlT hPrelT hHMT.1
        hArglT hHMT.2 hInlT hHMT.2.toInput
      rw [hr5] at hMT'
      have hMF' := buildChain_invariants hD hB hK (by rw [hr6]; exact hIn6) hAGlF hPrelF hHMF.1
        hArglF hHMF.2 hInlF hHMF.2.toInput
      rw [hr6] at hMF'
      have hHS := buildHalves_invariants_noAG hD hB hK (by rw [hr7]; exact hIn7) hPsT hPsF hAsT hAsF
      rw [hr7] at hHS
      have hstz0 : stz + stz = 0 := by simp [stz, sortTraceSize]
      have hr8' : s7.buildChain ((n + n) * r) 0 (mergeTraceSize (0 + 1)) (n + n) (n + n) r hs mT' =
          (s8, sT') := by simpa [hstz0] using hr8
      have hr9' : s8.buildChain ((n + n) * r) 0 (mergeTraceSize (0 + 1)) (n + n) (n + n) r hs mF' =
          (s9, sF') := by simpa [hstz0] using hr9
      have hST' := buildChain_invariants_zeroA hD hB hK (by rw [hr8']; exact hIn8)
        hMT'.1 hHS.1 hMT'.2.1 hHS.2 hMT'.2.2.1 hMT'.2.2.2
      rw [hr8'] at hST'
      have hSF' := buildChain_invariants_zeroA hD hB hK (by rw [hr9']; exact hIn)
        hMF'.1 hHS.1 hMF'.2.1 hHS.2 hMF'.2.2.1 hMF'.2.2.2
      rw [hr9'] at hSF'
      exact ⟨hMT'.1, hMF'.1, hST'.1, hSF'.1, hMT'.2.1, hMF'.2.1, hST'.2.1, hSF'.2.1,
        hMT'.2.2.1.mono (by omega), hMF'.2.2.1.mono (by omega),
        hMT'.2.2.2.mono (by omega), hMF'.2.2.2.mono (by omega),
        hST'.2.2.mono (by omega), hSF'.2.2.mono (by omega),
        hST'.2.2.toInput.mono (by omega), hSF'.2.2.toInput.mono (by omega)⟩
    | succ d' =>
      obtain ⟨hAGmT, hAGmF, hAGsT, hAGsF, hPmT, hPmF, hPsT, hPsF,
        hAmT, hAmF, hImT, hImF, hAsT, hAsF, hIsT, hIsF⟩ := hIH.2 (by omega)
      have hHMT := buildHalves_invariants hD hB hK (by rw [hr3]; exact hIn3)
        hAGmT hAGmT hPmT hPmT hAmT hAmT hImT hImT
      rw [hr3] at hHMT
      have hHMF := buildHalves_invariants hD hB hK (by rw [hr4]; exact hIn4)
        hAGmF hAGmF hPmF hPmF hAmF hAmF hImF hImF
      rw [hr4] at hHMF
      have hMT' := buildChain_invariants hD hB hK (by rw [hr5]; exact hIn5)
        hAGlT hPrelT hHMT.2.1 hArglT hHMT.2.2.1 hInlT hHMT.2.2.2
      rw [hr5] at hMT'
      have hMF' := buildChain_invariants hD hB hK (by rw [hr6]; exact hIn6)
        hAGlF hPrelF hHMF.2.1 hArglF hHMF.2.2.1 hInlF hHMF.2.2.2
      rw [hr6] at hMF'
      have hHS := buildHalves_invariants hD hB hK (by rw [hr7]; exact hIn7)
        hAGsT hAGsF hPsT hPsF hAsT hAsF hIsT hIsF
      rw [hr7] at hHS
      have hST' := buildChain_invariants hD hB hK (by rw [hr8]; exact hIn8)
        hHS.1 hHS.2.1 hMT'.2.1 hHS.2.2.1 hMT'.2.2.1 hHS.2.2.2 hMT'.2.2.2
      rw [hr8] at hST'
      have hSF' := buildChain_invariants hD hB hK (by rw [hr9]; exact hIn)
        hHS.1 hHS.2.1 hMF'.2.1 hHS.2.2.1 hMF'.2.2.1 hHS.2.2.2 hMF'.2.2.2
      rw [hr9] at hSF'
      exact ⟨hMT'.1, hMF'.1, hST'.1, hSF'.1, hMT'.2.1, hMF'.2.1, hST'.2.1, hSF'.2.1,
        hMT'.2.2.1.mono (by omega), hMF'.2.2.1.mono (by omega),
        hMT'.2.2.2.mono (by omega), hMF'.2.2.2.mono (by omega),
        hST'.2.2.1.mono (by omega), hSF'.2.2.1.mono (by omega),
        hST'.2.2.2.mono (by omega), hSF'.2.2.2.mono (by omega)⟩

private theorem leafOverlapCount_min_hi {r lo hi loQ hiQ off : ℕ} (h : hiQ ≤ off) :
    leafOverlapCount r lo (min hi (2 * off * r)) loQ hiQ = leafOverlapCount r lo hi loQ hiQ := by
  unfold leafOverlapCount
  congr 1
  refine List.filter_congr fun q hq => ?_
  rw [List.mem_range'] at hq
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  by_cases hr : r = 0
  · simp [hr]
  have hlt := Nat.mul_lt_mul_of_pos_right (show 2 * q < 2 * off by omega)
    (show 0 < r by omega)
  omega

private theorem leafOverlapCount_pos_of_mem {r lo hi loQ hiQ q : ℕ}
    (h1 : loQ ≤ q) (h2 : q < hiQ) (h3 : lo < (2 * q + 2) * r) (h4 : 2 * q * r < hi) :
    1 ≤ leafOverlapCount r lo hi loQ hiQ := by
  unfold leafOverlapCount
  have hmem : q ∈ (List.range' loQ (hiQ - loQ)).filter fun q =>
      decide (lo < (2 * q + 2) * r ∧ 2 * q * r < hi) := by
    rw [List.mem_filter, List.mem_range'_1]
    exact ⟨⟨h1, by omega⟩, by simp [h3, h4]⟩
  exact List.length_pos_of_mem hmem

private theorem leafOverlapCount_mono {r lo hi loQ₁ loQ₂ hiQ₁ hiQ₂ : ℕ}
    (h1 : loQ₁ ≤ loQ₂) (h2 : hiQ₂ ≤ hiQ₁) :
    leafOverlapCount r lo hi loQ₂ hiQ₂ ≤ leafOverlapCount r lo hi loQ₁ hiQ₁ := by
  by_cases hle : loQ₂ ≤ hiQ₂
  · rw [leafOverlapCount_split h1 (le_trans hle h2), leafOverlapCount_split hle h2]; omega
  · have : leafOverlapCount r lo hi loQ₂ hiQ₂ = 0 := by
      unfold leafOverlapCount; simp [show hiQ₂ - loQ₂ = 0 by omega]
    omega

private abbrev SortPeel (D : AugDag) (K : DagCache) (n r sT sF sN : ℕ) : Prop :=
  K.arity sT + K.arity sF ≤ K.arity sN ∧
  ∃ par, D.nodes[par]? = some (.parallel (n * r) (n * r) sT sF) ∧
    K.arity par = K.arity sT + K.arity sF ∧
    ∀ fl bg stps tgt lo hi lim, sN < fl → fl ≤ D.nodes.length →
      ∃ fl', par < fl' ∧ fl' ≤ D.nodes.length ∧
        D.argPrevPredDesc K D.allGates D.nodes.length fl bg sN stps tgt lo hi lim =
          if lim = 0 ∨ hi ≤ lo then .miss
          else D.argPrevPredDesc K D.allGates D.nodes.length fl' bg par stps tgt lo hi
            (min lim (K.arity sT + K.arity sF))

/-- Both sort directions use the same parallel pair. The second chain can start in a
later state, so we use the two membership proofs separately. -/
private theorem peel_sort_chain {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {n stz mt' r sT sF m' hs sN : ℕ}
    {start after before finish : DagState} (hAGsT : AllGatesTrue D sT) (hAGsF : AllGatesTrue D sF)
    (hPos : 0 < K.arity sT + K.arity sF)
    (halves : start.buildHalves stz stz n r sT sF = (after, hs)) (halvesIn : after.InDag D)
    (chain : before.buildChain ((n + n) * r) (stz + stz) mt' (n + n) (n + n) r hs m' =
      (finish, sN))
    (hIn : finish.InDag D) : SortPeel D K n r sT sF sN := by
  dsimp only [DagState.buildHalves] at halves
  rcases ha1 : start.push (.parallel (n * r) (n * r) sT sF) with ⟨sa1, par⟩
  rcases ha2 : sa1.push (.wire (stz * 2 + n * r + (stz * 2 + n * r))
    ((stz + stz) * 2 + (n + n) * r) (DagSort.collectExpr stz stz n r)) with ⟨sa2, wH⟩
  simp only [ha1, ha2] at halves
  obtain ⟨-, hparx, hwHx, hhsx⟩ := dag_pushes halvesIn [ha1, ha2, halves]
  dsimp only [DagState.buildChain] at chain
  rcases hb1 : before.push (.wire ((stz + stz) * 2) ((stz + stz) * 2) idE) with ⟨sb1, idn⟩
  rcases hb2 : sb1.push (.parallel ((stz + stz) * 2) ((n + n) * r) idn m') with ⟨sb2, parC⟩
  rcases hb3 : sb2.push (.comp ((n + n) * r) parC hs) with ⟨sb3, inner⟩
  rcases hb4 : sb3.push (.wire ((stz + stz) * 2 + (mt' * 2 + (n + n) * r))
    (((stz + stz) + mt') * 2 + (n + n) * r) idE) with ⟨sb4, wC⟩
  simp only [hb1, hb2, hb3, hb4] at chain
  obtain ⟨-, hinx, -, hNx⟩ := dag_pushes hIn [hb3, hb4, chain]
  have hAGpar : D.allGates.getD par false = true := allGates_parallel hD hparx hAGsT hAGsF
  have hAGhs : D.allGates.getD hs false = true := allGates_comp_right hD hhsx hAGpar
  have hAGin : D.allGates.getD inner false = true := allGates_comp_right hD hinx hAGhs
  have hApar : K.arity par = K.arity sT + K.arity sF := by
    rw [cacheArity hK par, hD.code_eq hparx, DagNode.eval, dagArity_dagParallelCode,
      ← cacheArity hK sT, ← cacheArity hK sF]
  have hAhs : K.arity hs = K.arity sT + K.arity sF := by
    rw [cacheArity_comp hD hK hhsx, cacheArity_wire hD hK hwHx, hApar, Nat.add_zero]
  have hAin := cacheArity_comp hD hK hinx
  have hAsN := cacheArity_comp hD hK hNx
  have hlt1 : inner < sN := hD.lt hNx (by simp [DagNode.children])
  have hlt2 : hs < inner := hD.lt hinx (by simp [DagNode.children])
  have hlt3 : par < hs := hD.lt hhsx (by simp [DagNode.children])
  refine ⟨by omega, par, hparx, hApar, ?_⟩
  intro fl bg stps tgt lo hi lim hfl hfln
  obtain ⟨fl3, rfl⟩ : ∃ fl3, fl = fl3 + 3 := ⟨fl - 3, by omega⟩
  refine ⟨fl3, by omega, by omega, ?_⟩
  by_cases htriv : lim = 0 ∨ hi ≤ lo
  · simp [argPrevPredDesc, htriv]
  · have hnt2 : ¬ (min lim (K.arity inner) = 0 ∨ hi ≤ lo) := by omega
    have hnt3 : ¬ (min (min lim (K.arity inner)) (K.arity hs) = 0 ∨ hi ≤ lo) := by omega
    have hmin3 : min (min (min lim (K.arity inner)) (K.arity hs)) (K.arity par) =
        min lim (K.arity sT + K.arity sF) := by omega
    simp only [argPrevPredDesc, htriv, hnt2, hnt3, hNx, hinx, hhsx, hAGin, hAGhs, hAGpar,
      or_true, ↓reduceIte, hmin3]

/-- Each comparator leaf in the half-open interval contains a live input matching the query. -/
abbrev LeafHits (D : AugDag) (K : DagCache) (r : ℕ) (stps : List PredStep)
    (tgt lo hi first last : ℕ) : Prop :=
  ∀ q, first ≤ q → q < last →
    ∃ u, 2 * q * r ≤ u ∧ u < (2 * q + 2) * r ∧ lo ≤ u ∧ u < hi ∧
      D.evalPred K D.nodes.length stps tgt u = true

private theorem LeafHits.left {D : AugDag} {K : DagCache} {r : ℕ} {stps : List PredStep}
    {tgt lo hi first last : ℕ} (hits : LeafHits D K r stps tgt lo hi first last) (mid : ℕ) :
    LeafHits D K r stps tgt lo (min hi (2 * mid * r)) first (min last mid) := by
  intro q hq₁ hq₂
  obtain ⟨u, hu₁, hu₂, hlo, hhi, hev⟩ := hits q hq₁ (lt_of_lt_of_le hq₂ (min_le_left ..))
  have hmid : q + 1 ≤ mid := lt_of_lt_of_le hq₂ (min_le_right ..)
  have endLe : (2 * q + 2) * r ≤ 2 * mid * r :=
    Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hmid)
  exact ⟨u, hu₁, hu₂, hlo, lt_min hhi (hu₂.trans_le endLe), hev⟩

private theorem LeafHits.right {D : AugDag} {K : DagCache} {r : ℕ} {stps : List PredStep}
    {tgt lo hi first last : ℕ} (hits : LeafHits D K r stps tgt lo hi first last) (mid : ℕ) :
    let n := 2 * mid * r
    LeafHits D K r (.shift n :: stps) tgt (lo - n) (hi - n) (max first mid - mid) (last - mid) := by
  intro n q hq₁ hq₂
  obtain ⟨u, hu₁, hu₂, hlo, hhi, hev⟩ := hits (mid + q) (by omega) (by omega)
  have startEq : 2 * (mid + q) * r = n + 2 * q * r := by dsimp only [n]; ring
  have endEq : (2 * (mid + q) + 2) * r = n + (2 * q + 2) * r := by dsimp only [n]; ring
  refine ⟨u - n, by omega, by omega, by omega, by omega, ?_⟩
  rw [evalPred_shift, Nat.add_sub_of_le (show n ≤ u by omega)]
  exact hev

/-- The bound that survives composition allows an arbitrary truncation of the search. -/
abbrev SearchComplete (D : AugDag) (K : DagCache) (idx r leaves : ℕ) : Prop :=
  ∀ fl bg stps tgt lo hi lim qHitLo qHitHi, idx < fl → fl ≤ D.nodes.length →
    qHitLo < qHitHi → qHitHi ≤ leaves →
    LeafHits D K r stps tgt lo hi qHitLo qHitHi →
    max 1 (max (leafOverlapCount r lo hi 0 qHitLo) (leafOverlapCount r lo hi qHitHi leaves)) ≤ bg →
    D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim ≠ .unknown

/-- The induction tracks three ways to pay for predecessor search on a group of leaves.
An unrestricted search charges the overlap of the whole group. A full search with
guaranteed hits pays for the suffix. A truncated one also accounts for the prefix. -/
private structure SortSearch (D : AugDag) (K : DagCache) (idx r leaves : ℕ) : Prop where
  unrestricted : ∀ fl bg stps tgt lo hi lim, idx < fl → fl ≤ D.nodes.length →
    leafOverlapCount r lo hi 0 leaves - 1 ≤ bg →
    D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim ≠ .unknown
  full : ∀ fl bg stps tgt lo hi lim qHitLo qHitHi, idx < fl → fl ≤ D.nodes.length →
    qHitLo < qHitHi → qHitHi ≤ leaves → K.arity idx ≤ lim →
    LeafHits D K r stps tgt lo hi qHitLo qHitHi →
    leafOverlapCount r lo hi qHitHi leaves ≤ bg →
    ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim = .hit j
  truncated : SearchComplete D K idx r leaves

/-- Combine the three search guarantees across a parallel split. -/
private theorem SortSearch.parallel {D : AugDag} (hD : D.ChildrenEarlier) {K : DagCache}
    {r midQ par sT sF : ℕ} (hr : 0 < r) (hmidPos : 0 < midQ)
    (hparx : D.nodes[par]? = some (.parallel (2 * midQ * r) (2 * midQ * r) sT sF))
    (arity : K.arity par = K.arity sT + K.arity sF)
    (hTsPos : 0 < K.arity sT) (hFsPos : 0 < K.arity sF)
    (left : SortSearch D K sT r midQ) (right : SortSearch D K sF r midQ) :
    SortSearch D K par r (2 * midQ) := by
  have hltT : sT < par := hD.lt hparx (by simp [DagNode.children])
  have hltF : sF < par := hD.lt hparx (by simp [DagNode.children])
  set n := 2 * midQ * r
  have hmid2 : midQ + midQ = 2 * midQ := by omega
  have hsplitAll : ∀ lo hi, leafOverlapCount r lo hi 0 (2 * midQ) =
      leafOverlapCount r lo hi 0 midQ + leafOverlapCount r lo hi midQ (2 * midQ) := fun lo hi =>
    leafOverlapCount_split (Nat.zero_le midQ) (by omega)
  have hshiftR : ∀ lo hi loQ hiQ,
      leafOverlapCount r (lo - n) (hi - n) loQ hiQ =
        leafOverlapCount r lo hi (midQ + loQ) (midQ + hiQ) := fun lo hi loQ hiQ =>
    leafOverlapCount_shift
  have hR_pos : ∀ lo hi, lo < n → n < hi → 1 ≤ leafOverlapCount r lo hi midQ (2 * midQ) := by
    intro lo hi hlo hhi
    exact leafOverlapCount_pos_of_mem (q := midQ) le_rfl (by omega)
      (hlo.trans (Nat.mul_lt_mul_of_pos_right (by omega) hr)) hhi
  have hL_pos : ∀ lo hi, lo < n → n < hi → 1 ≤ leafOverlapCount r lo hi 0 midQ := by
    intro lo hi hlo hhi
    refine leafOverlapCount_pos_of_mem (q := midQ - 1) (Nat.zero_le _) (by omega) ?_
      (lt_of_le_of_lt (Nat.mul_le_mul_right r (by omega)) hhi)
    rwa [show 2 * (midQ - 1) + 2 = 2 * midQ by omega]
  have hLeft (lo hi first : ℕ) :
      leafOverlapCount r lo (min hi n) first midQ = leafOverlapCount r lo hi first midQ :=
    leafOverlapCount_min_hi le_rfl
  have hRight (lo hi : ℕ) : leafOverlapCount r (lo - n) (hi - n) 0 midQ =
      leafOverlapCount r lo hi midQ (2 * midQ) := by
    simpa [hmid2] using hshiftR lo hi 0 midQ
  refine ⟨?_, ?_, ?_⟩
  · intro fl bg stps tgt lo hi lim hfl hfln hbg
    cases fl with
    | zero => omega
    | succ fl1 =>
      unfold argPrevPredDesc
      by_cases htriv : lim = 0 ∨ hi ≤ lo
      · simp [htriv]
      · simp only [htriv, ↓reduceIte, hparx]
        by_cases hle : lim ≤ K.arity sT ∨ hi ≤ n
        · rw [ite_eq_left hle]
          have hL := hLeft lo hi 0
          have hsp := hsplitAll lo hi
          exact left.unrestricted fl1 bg stps tgt lo (min hi n) (min lim (K.arity sT))
            (by omega) (by omega) (by omega)
        · rw [ite_eq_right hle]
          have hR := hRight lo hi
          have hsp := hsplitAll lo hi
          have hFne := right.unrestricted fl1 bg (.shift n :: stps) tgt (lo - n) (hi - n)
            (lim - K.arity sT) (by omega) (by omega) (by omega)
          cases hrF : D.argPrevPredDesc K D.allGates D.nodes.length fl1 bg sF
              (.shift n :: stps) tgt (lo - n) (hi - n) (lim - K.arity sT) with
          | hit j => simp
          | unknown => exact absurd hrF hFne
          | miss =>
            dsimp only
            by_cases hnl : n ≤ lo
            · simp [hnl]
            · rw [ite_eq_right hnl]
              have hR1 := hR_pos lo hi (by omega) (by omega)
              have hL1 := hL_pos lo hi (by omega) (by omega)
              cases bg with
              | zero => omega
              | succ b' =>
                dsimp only
                have hL := hLeft lo hi 0
                exact left.unrestricted fl1 b' stps tgt lo (min hi n) (K.arity sT)
                  (by omega) (by omega) (by omega)
  · intro fl bg stps tgt lo hi lim qHitLo qHitHi hfl hfln hqlt hqle hlim hhit hbg
    rw [arity] at hlim
    cases fl with
    | zero => omega
    | succ fl1 =>
      have hloLtHi : lo < hi := by
        obtain ⟨u, _, _, hlo, hhi, _⟩ := hhit qHitLo le_rfl hqlt; omega
      have hnt : ¬ (lim = 0 ∨ hi ≤ lo) := by omega
      unfold argPrevPredDesc
      simp only [hnt, ↓reduceIte, hparx]
      by_cases hhiN : hi ≤ n
      · have hle : lim ≤ K.arity sT ∨ hi ≤ n := Or.inr hhiN
        rw [ite_eq_left hle]
        have hqHiLe : qHitHi ≤ midQ := by
          by_contra hgt
          obtain ⟨u, hu1, _, _, hhi, _⟩ := hhit (qHitHi - 1) (by omega) (by omega)
          have hle1 : n ≤ 2 * (qHitHi - 1) * r := Nat.mul_le_mul_right r (by omega)
          omega
        have hL := hLeft lo hi qHitHi
        have hmo := leafOverlapCount_mono (r := r) (lo := lo) (hi := hi) le_rfl
          (show midQ ≤ 2 * midQ by omega) (loQ₁ := qHitHi) (loQ₂ := qHitHi)
        have hminT : K.arity sT ≤ min lim (K.arity sT) := by omega
        exact left.full fl1 bg stps tgt lo (min hi n) (min lim (K.arity sT)) qHitLo qHitHi
          (by omega) (by omega) hqlt hqHiLe hminT
          (fun q h1 h2 => hhit.left midQ q h1 (by omega))
          (by omega)
      · have hnotle : ¬ (lim ≤ K.arity sT ∨ hi ≤ n) := by omega
        rw [ite_eq_right hnotle]
        by_cases hmidLt : midQ < qHitHi
        · have hRhi : leafOverlapCount r (lo - n) (hi - n) (qHitHi - midQ) midQ =
              leafOverlapCount r lo hi qHitHi (2 * midQ) := by
            rw [hshiftR, Nat.add_sub_of_le hmidLt.le, hmid2]
          obtain ⟨j, hj⟩ := right.full fl1 bg (.shift n :: stps) tgt (lo - n) (hi - n)
            (lim - K.arity sT) (max qHitLo midQ - midQ) (qHitHi - midQ)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (hhit.right midQ) (by omega)
          rw [hj]; exact ⟨K.arity sT + j, rfl⟩
        · have hqHiLe : qHitHi ≤ midQ := by omega
          have hloLtN : lo < n := by
            obtain ⟨u, _, hu2, hlo, _, _⟩ := hhit qHitLo le_rfl hqlt
            have : (2 * qHitLo + 2) * r ≤ n := Nat.mul_le_mul_right r (by omega)
            omega
          have hR_eq := hRight lo hi
          have hsp := leafOverlapCount_split (r := r) (lo := lo) (hi := hi) (hiQ := 2 * midQ)
            hqHiLe (by omega)
          have hR1 := hR_pos lo hi hloLtN (by omega)
          have hFne := right.unrestricted fl1 bg (.shift n :: stps) tgt (lo - n) (hi - n)
            (lim - K.arity sT) (by omega) (by omega) (by omega)
          cases hrF : D.argPrevPredDesc K D.allGates D.nodes.length fl1 bg sF
              (.shift n :: stps) tgt (lo - n) (hi - n) (lim - K.arity sT) with
          | hit j => exact ⟨K.arity sT + j, rfl⟩
          | unknown => exact absurd hrF hFne
          | miss =>
            dsimp only
            rw [ite_eq_right (show ¬ n ≤ lo by omega)]
            cases bg with
            | zero => omega
            | succ b' =>
              dsimp only
              have hL := hLeft lo hi qHitHi
              exact left.full fl1 b' stps tgt lo (min hi n) (K.arity sT) qHitLo qHitHi
                (by omega) (by omega) hqlt hqHiLe le_rfl
                (fun q h1 h2 => hhit.left midQ q h1 (by omega))
                (by omega)
  · intro fl bg stps tgt lo hi lim qHitLo qHitHi hfl hfln hqlt hqle hhit hbg
    cases fl with
    | zero => omega
    | succ fl1 =>
      unfold argPrevPredDesc
      by_cases htriv : lim = 0 ∨ hi ≤ lo
      · simp [htriv]
      · simp only [htriv, ↓reduceIte, hparx]
        by_cases hle : lim ≤ K.arity sT ∨ hi ≤ n
        · rw [ite_eq_left hle]
          by_cases hqLoGe : midQ ≤ qHitLo
          · have hL := hLeft lo hi 0
            have hmo := leafOverlapCount_mono (r := r) (lo := lo) (hi := hi) le_rfl hqLoGe
              (loQ₁ := 0) (loQ₂ := 0)
            exact left.unrestricted fl1 bg stps tgt lo (min hi n) (min lim (K.arity sT))
              (by omega) (by omega) (by omega)
          · have hLo : leafOverlapCount r lo (min hi n) 0 qHitLo =
                leafOverlapCount r lo hi 0 qHitLo := leafOverlapCount_min_hi (by omega)
            have hHi : leafOverlapCount r lo (min hi n) (min qHitHi midQ) midQ ≤
                leafOverlapCount r lo hi qHitHi (2 * midQ) := by
              rw [leafOverlapCount_min_hi le_rfl]
              rcases le_total midQ qHitHi with h | h
              · simp [min_eq_right h, leafOverlapCount]
              · rw [min_eq_left h]
                exact leafOverlapCount_mono le_rfl (by omega)
            exact left.truncated fl1 bg stps tgt lo (min hi n) (min lim (K.arity sT)) qHitLo
              (min qHitHi midQ) (by omega) (by omega) (by omega) (Nat.min_le_right _ _)
              (hhit.left midQ) (by omega)
        · rw [ite_eq_right hle]
          -- The right search is safe whether or not the hit interval reaches it.
          have hFne : D.argPrevPredDesc K D.allGates D.nodes.length fl1 bg sF
              (.shift n :: stps) tgt (lo - n) (hi - n) (lim - K.arity sT) ≠ .unknown := by
            by_cases hmidLt : midQ < qHitHi
            · have hRhi : leafOverlapCount r (lo - n) (hi - n) (qHitHi - midQ) midQ =
                  leafOverlapCount r lo hi qHitHi (2 * midQ) := by
                rw [hshiftR, Nat.add_sub_of_le hmidLt.le, hmid2]
              have hRlo : leafOverlapCount r (lo - n) (hi - n) 0 (max qHitLo midQ - midQ) ≤
                  leafOverlapCount r lo hi 0 qHitLo := by
                rw [hshiftR, Nat.add_zero, Nat.add_sub_of_le (le_max_right _ _)]
                rcases le_total qHitLo midQ with h | h
                · simp [max_eq_right h, leafOverlapCount]
                · rw [max_eq_left h]
                  exact leafOverlapCount_mono (Nat.zero_le _) le_rfl
              exact right.truncated fl1 bg (.shift n :: stps) tgt (lo - n) (hi - n)
                (lim - K.arity sT) (max qHitLo midQ - midQ) (qHitHi - midQ)
                (by omega) (by omega) (by omega) (by omega)
                (hhit.right midQ) (by omega)
            · have hqHiLe : qHitHi ≤ midQ := by omega
              have hR_eq := hRight lo hi
              have hsp := leafOverlapCount_split (r := r) (lo := lo) (hi := hi) (hiQ := 2 * midQ)
                hqHiLe (by omega)
              exact right.unrestricted fl1 bg (.shift n :: stps) tgt (lo - n) (hi - n)
                (lim - K.arity sT) (by omega) (by omega) (by omega)
          cases hrF : D.argPrevPredDesc K D.allGates D.nodes.length fl1 bg sF
              (.shift n :: stps) tgt (lo - n) (hi - n) (lim - K.arity sT) with
          | hit j => simp
          | unknown => exact absurd hrF hFne
          | miss =>
            dsimp only
            by_cases hnl : n ≤ lo
            · simp [hnl]
            · rw [ite_eq_right hnl]
              cases bg with
              | zero => omega
              | succ b' =>
                dsimp only
                by_cases hqLoLt : qHitLo < midQ
                · have htail : leafOverlapCount r lo (min hi n) (min qHitHi midQ) midQ ≤ b' := by
                    rw [leafOverlapCount_min_hi le_rfl]
                    rcases le_total midQ qHitHi with h | h
                    · rw [min_eq_right h]
                      simp [leafOverlapCount]
                    · rw [min_eq_left h]
                      have := leafOverlapCount_split (r := r) (lo := lo) (hi := hi)
                        (hiQ := 2 * midQ) h (by omega)
                      have := hR_pos lo hi (by omega) (by omega)
                      omega
                  obtain ⟨j, hj⟩ := left.full fl1 b' stps tgt lo (min hi n) (K.arity sT)
                    qHitLo (min qHitHi midQ) (by omega) (by omega) (by omega)
                    (Nat.min_le_right _ _) le_rfl (hhit.left midQ)
                    htail
                  rw [hj]
                  simp
                · have hL := hLeft lo hi 0
                  have hmo := leafOverlapCount_mono (r := r) (lo := lo) (hi := hi) le_rfl
                    (show midQ ≤ qHitLo by omega) (loQ₁ := 0) (loQ₂ := 0)
                  have hL1 := hL_pos lo hi (by omega) (by omega)
                  exact left.unrestricted fl1 b' stps tgt lo (min hi n) (K.arity sT)
                    (by omega) (by omega) (by omega)

/-- For each sort direction, bound the search on the whole tree, on a full range
with guaranteed hits, and on a truncated range with the same hits. -/
theorem buildSortTraceAux_argPrevPred {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {k r cmpT cmpF : ℕ} {key : Fin k → Fin r} (hr : 0 < r)
    (hcmpT : D.nodes[cmpT]? = some (.leaf (r + r) (comparator key true).code))
    (hcmpF : D.nodes[cmpF]? = some (.leaf (r + r) (comparator key false).code)) :
    ∀ d' (st : DagState), (DagState.buildSortTraceAux r cmpT cmpF (d' + 1) st).1.InDag D →
      ∀ (b : Bool),
        let roots := sortTraceRoots (DagState.buildSortTraceAux r cmpT cmpF (d' + 1) st)
        let idx := if b then roots.1 else roots.2
        0 < K.arity idx ∧
        (∀ fl bg stps tgt lo hi lim, idx < fl → fl ≤ D.nodes.length →
          leafOverlapCount r lo hi 0 (2 ^ d') - 1 ≤ bg →
          D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim ≠ .unknown) ∧
        (∀ fl bg stps tgt lo hi lim qHitLo qHitHi, idx < fl → fl ≤ D.nodes.length →
          qHitLo < qHitHi → qHitHi ≤ 2 ^ d' → K.arity idx ≤ lim →
          (∀ q, qHitLo ≤ q → q < qHitHi →
            ∃ u, 2 * q * r ≤ u ∧ u < (2 * q + 2) * r ∧ lo ≤ u ∧ u < hi ∧
              D.evalPred K D.nodes.length stps tgt u = true) →
          leafOverlapCount r lo hi qHitHi (2 ^ d') ≤ bg →
          ∃ j, D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim =
            .hit j) ∧
        (∀ fl bg stps tgt lo hi lim qHitLo qHitHi, idx < fl → fl ≤ D.nodes.length →
          qHitLo < qHitHi → qHitHi ≤ 2 ^ d' →
          (∀ q, qHitLo ≤ q → q < qHitHi →
            ∃ u, 2 * q * r ≤ u ∧ u < (2 * q + 2) * r ∧ lo ≤ u ∧ u < hi ∧
              D.evalPred K D.nodes.length stps tgt u = true) →
          max 1 (max (leafOverlapCount r lo hi 0 qHitLo)
            (leafOverlapCount r lo hi qHitHi (2 ^ d'))) ≤ bg →
          D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim ≠ .unknown)
  | 0, st, hIn => by
    have h1 := buildSortTraceAux_one_argPrevPred hD hK hr hIn hcmpT hcmpF
    intro b
    obtain ⟨hPos, hP⟩ := h1 b
    refine ⟨hPos,
      fun fl bg stps tgt lo hi lim hfl hfln _ => (hP fl bg stps tgt lo hi lim hfl hfln).1,
      fun fl bg stps tgt lo hi lim qHitLo qHitHi hfl hfln hqlt hqle hlim hhit _ => ?_,
      fun fl bg stps tgt lo hi lim _ _ hfl hfln _ _ _ _ =>
        (hP fl bg stps tgt lo hi lim hfl hfln).1⟩
    have hq0 : qHitLo = 0 := by omega
    obtain ⟨u, _, hu2, hlo, hhi, hev⟩ := hhit qHitLo le_rfl hqlt
    rw [hq0] at hu2
    exact (hP fl bg stps tgt lo hi lim hfl hfln).2 hlim ⟨u, by omega, hlo, hhi, hev⟩
  | d' + 1, st, hIn => by
    have hAGcT : AllGatesTrue D cmpT := allGates_leaf hD hcmpT (comparator_props key true).1
    have hAGcF : AllGatesTrue D cmpF := allGates_leaf hD hcmpF (comparator_props key false).1
    have hPrecT : OutPreBound D K cmpT 1 :=
      outPreBound_leaf_nodup hcmpT (comparator_props key true).2.1
    have hPrecF : OutPreBound D K cmpF 1 :=
      outPreBound_leaf_nodup hcmpF (comparator_props key false).2.1
    have hArgcT : ArgPrevOk D K 0 cmpT 1 := argPrevOk_leaf hcmpT
    have hArgcF : ArgPrevOk D K 0 cmpF 1 := argPrevOk_leaf hcmpF
    refine buildSortTraceAux_succ_cases hIn ?_
    clear hIn
    intro n mt stz s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
      s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
      s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn hres
    rw [hres]
    clear hres
    dsimp only [sortTraceRoots]
    have hInv := buildSortTraceAux_invariants hD hB hK hAGcT hAGcF hPrecT hPrecF hArgcT hArgcF
      (d' + 1) st (by rw [hr0]; exact hIn0)
    rw [hr0] at hInv
    have hInv0 := hInv.2 (by omega)
    have hAGsT : AllGatesTrue D sT := hInv0.2.2.1
    have hAGsF : AllGatesTrue D sF := hInv0.2.2.2.1
    have hIH :=
      buildSortTraceAux_argPrevPred hD hB hK hr hcmpT hcmpF d' st (by rw [hr0]; exact hIn0)
    rw [hr0] at hIH
    dsimp only [sortTraceRoots] at hIH
    obtain ⟨hTsPos, hMissT, hHitT, hArbT⟩ := hIH true
    obtain ⟨hFsPos, hMissF, hHitF, hArbF⟩ := hIH false
    simp only [↓reduceIte] at hTsPos hMissT hHitT hArbT
    simp only [↓reduceIte, Bool.false_eq_true] at hFsPos hMissF hHitF hArbF
    have hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := pow_succ' _ _
    have hneq : n * r = 2 * 2 ^ d' * r := by simp [n, hpow]
    intro b
    set idx := if b then sT' else sF'
    have peel : SortPeel D K n r sT sF idx := by
      cases b
      · exact peel_sort_chain hD hK hAGsT hAGsF (by omega) hr7 hIn7 hr9 hIn
      · exact peel_sort_chain hD hK hAGsT hAGsF (by omega) hr7 hIn7 hr8 hIn8
    obtain ⟨hAge, par, hparx, arity, hpeel⟩ := peel
    rw [hneq] at hparx
    have step := SortSearch.parallel hD hr (Nat.two_pow_pos d') hparx arity hTsPos hFsPos
      ⟨hMissT, hHitT, hArbT⟩ ⟨hMissF, hHitF, hArbF⟩
    rw [← hpow] at step
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro fl bg stps tgt lo hi lim hfl hfln hbg
      obtain ⟨fl', hparfl, hfl'n, heq⟩ := hpeel fl bg stps tgt lo hi lim hfl hfln
      rw [heq]
      split_ifs
      · simp
      · exact step.unrestricted fl' bg stps tgt lo hi (min lim (K.arity sT + K.arity sF))
          hparfl hfl'n hbg
    · intro fl bg stps tgt lo hi lim qHitLo qHitHi hfl hfln hqlt hqle hlim hhit hbg
      obtain ⟨fl', hparfl, hfl'n, heq⟩ := hpeel fl bg stps tgt lo hi lim hfl hfln
      have hloLtHi : lo < hi := by
        obtain ⟨u, _, _, hlo, hhi, _⟩ := hhit qHitLo le_rfl hqlt; omega
      rw [heq, ite_eq_right (by omega)]
      exact step.full fl' bg stps tgt lo hi (min lim (K.arity sT + K.arity sF)) qHitLo qHitHi
        hparfl hfl'n hqlt hqle (by omega) hhit hbg
    · intro fl bg stps tgt lo hi lim qHitLo qHitHi hfl hfln hqlt hqle hhit hbg
      obtain ⟨fl', hparfl, hfl'n, heq⟩ := hpeel fl bg stps tgt lo hi lim hfl hfln
      rw [heq]
      split_ifs
      · simp
      · exact step.truncated fl' bg stps tgt lo hi (min lim (K.arity sT + K.arity sF)) qHitLo qHitHi
          hparfl hfl'n hqlt hqle hhit hbg

theorem buildSortTrace_extends (s : DagState) {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    s.Extends (s.buildSortTrace key d).1 := by
  dsimp only [DagState.buildSortTrace]
  exact (DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
    (buildSortTraceAux_extends r _ _ d _))

/-- A sorting stage produces gates and its predecessor search succeeds whenever
the budget covers the leaves outside a contiguous interval of hits. -/
private structure HitSearch (D : AugDag) (K : DagCache) (idx r d : ℕ) : Prop where
  gates : AllGatesTrue D idx
  complete : 0 < r → SearchComplete D K idx r (2 ^ (d - 1))

/-- A composition whose right input already consists of gates searches just that input. -/
private theorem HitSearch.comp_right {D : AugDag} {K : DagCache} {i n a c r d : ℕ}
    (hs : HitSearch D K c r d) (hD : D.ChildrenEarlier) (hx : D.nodes[i]? = some (.comp n a c)) :
    HitSearch D K i r d := by
  refine ⟨allGates_comp_right hD hx hs.gates, ?_⟩
  have hg : D.allGates.getD c false = true := hs.gates
  have hlt : c < i := hD.lt hx (by simp [DagNode.children])
  intro hr fl bg stps tgt lo hi lim qHitLo qHitHi hfl hfln hqlt hqle hhit hbg
  cases fl with
  | zero => omega
  | succ fl =>
    unfold argPrevPredDesc
    by_cases htriv : lim = 0 ∨ hi ≤ lo
    · simp [htriv]
    · simp only [htriv, ↓reduceIte, hx, hg, or_true]
      exact hs.complete hr fl bg stps tgt lo hi (min lim (K.arity c)) qHitLo qHitHi
        (by omega) (by omega) hqlt hqle hhit hbg

private theorem buildSortTrace_spec {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget k r : ℕ} {key : Fin k → Fin r} {d : ℕ} {st : DagState}
    (hIn : (st.buildSortTrace key d).1.InDag D) :
    let idx := (st.buildSortTrace key d).2
    (1 ≤ d → HitSearch D K idx r d) ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (max 1 (25 * d)) ∧
      InputArgPrevOk D K budget idx (18 + 4 * d) := by
  dsimp only [DagState.buildSortTrace] at hIn ⊢
  rcases hr1 : st.push (.leaf (r + r) (comparator key true).code) with ⟨s1, cmpT⟩
  rcases hr2 : s1.push (.leaf (r + r) (comparator key false).code) with ⟨s2, cmpF⟩
  simp only [hr1, hr2] at hIn ⊢
  have hIn2 : s2.InDag D := (buildSortTraceAux_extends r cmpT cmpF d s2).inDag hIn
  obtain ⟨-, hcmpT, hcmpF⟩ := dag_pushes hIn2 [hr1, hr2]
  have hAux := buildSortTraceAux_invariants hD hB hK (budget := budget)
    (allGates_leaf hD hcmpT (comparator_props key true).1)
    (allGates_leaf hD hcmpF (comparator_props key false).1)
    (outPreBound_leaf_nodup hcmpT (comparator_props key true).2.1)
    (outPreBound_leaf_nodup hcmpF (comparator_props key false).2.1)
    (argPrevOk_leaf (budget := budget) hcmpT) (argPrevOk_leaf (budget := budget) hcmpF) d s2 hIn
  cases d with
  | zero =>
    obtain ⟨_, _, hPre, _, _, _, hArg, _⟩ := hAux.1 rfl
    exact ⟨fun h => by omega, hPre, hArg.mono (by omega), hArg.toInput.mono (by omega)⟩
  | succ d' =>
    obtain ⟨_, _, hAG, _, _, _, hPre, _, _, _, _, _, hArg, _, hInp, _⟩ := hAux.2 (by omega)
    refine ⟨fun _ => ⟨hAG, fun hr => ?_⟩, hPre, hArg.mono (by omega), hInp⟩
    exact (buildSortTraceAux_argPrevPred hD hB hK hr hcmpT hcmpF d' s2 hIn true).2.2.2

theorem buildSortTrace_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget k r : ℕ} {key : Fin k → Fin r} {d : ℕ} {st : DagState}
    (hIn : (st.buildSortTrace key d).1.InDag D) :
    let idx := (st.buildSortTrace key d).2
    (1 ≤ d → AllGatesTrue D idx) ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (max 1 (25 * d)) ∧
      InputArgPrevOk D K budget idx (18 + 4 * d) := by
  have h := buildSortTrace_spec hD hB hK (budget := budget) hIn
  exact ⟨fun hd => (h.1 hd).gates, h.2⟩

theorem buildSortTrace_argPrevPred {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {k r : ℕ} {key : Fin k → Fin r} {d : ℕ} {st : DagState}
    (hr : 0 < r) (hd : 1 ≤ d)
    (hIn : (st.buildSortTrace key d).1.InDag D) :
    let idx := (st.buildSortTrace key d).2
    ∀ fl bg stps tgt lo hi lim qHitLo qHitHi, idx < fl → fl ≤ D.nodes.length →
      qHitLo < qHitHi → qHitHi ≤ 2 ^ (d - 1) →
      (∀ q, qHitLo ≤ q → q < qHitHi →
        ∃ u, 2 * q * r ≤ u ∧ u < (2 * q + 2) * r ∧ lo ≤ u ∧ u < hi ∧
          D.evalPred K D.nodes.length stps tgt u = true) →
      max 1 (max (leafOverlapCount r lo hi 0 qHitLo)
        (leafOverlapCount r lo hi qHitHi (2 ^ (d - 1)))) ≤ bg →
      D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim ≠ .unknown := by
  exact ((buildSortTrace_spec hD hB hK (budget := 0) hIn).1 hd).complete hr

theorem buildBitonicSort_extends (s : DagState) {k r : ℕ} (key : Fin k → Fin r) (d : ℕ) :
    s.Extends (s.buildBitonicSort key d).1 := by
  dsimp only [DagState.buildBitonicSort]
  exact (buildSortTrace_extends s key d).trans
    ((DagState.push_extends _ _).trans (DagState.push_extends _ _))

private theorem buildBitonicSort_spec {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget k r : ℕ} {key : Fin k → Fin r} {d : ℕ} {st : DagState}
    (hIn : (st.buildBitonicSort key d).1.InDag D) :
    let idx := (st.buildBitonicSort key d).2
    (1 ≤ d → HitSearch D K idx r d) ∧
      OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (3 + max 1 (25 * d)) := by
  dsimp only [DagState.buildBitonicSort] at hIn ⊢
  rcases hr1 : st.buildSortTrace key d with ⟨s1, srt⟩
  rcases hr2 : s1.push (.wire (sortTraceSize d * 2 + arity d * r) (arity d * r)
    (shiftE (sortTraceSize d * 2))) with ⟨s2, w⟩
  rcases hr3 : s2.push (.comp (arity d * r) w srt) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨h1In, h2x, h3x⟩ := dag_pushes hIn [hr2, hr3]
  have hST := buildSortTrace_spec hD hB hK (budget := budget) (by rw [hr1]; exact h1In)
  rw [hr1] at hST
  obtain ⟨search, hPres, hArgs, _⟩ := hST
  have hPreW : OutPreBound D K w 1 := by
    simpa [WireExpr.fanout] using outPreBound_wire (K := K) h2x (by simp [WireExpr.Nondeg])
  have hArgW : ArgPrevOk D K budget w 1 := argPrevOk_wire h2x
  refine ⟨fun hd => (search hd).comp_right hD h3x, ?_, ?_⟩
  · simpa using outPreBound_comp hD h3x hPres hPreW
  · exact (argPrevOk_comp_outPre hD hB hK h3x hPres hArgs hArgW hArgW.toInput).mono (by omega)

theorem buildBitonicSort_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget k r : ℕ} {key : Fin k → Fin r} {d : ℕ} {st : DagState}
    (hIn : (st.buildBitonicSort key d).1.InDag D) :
    let idx := (st.buildBitonicSort key d).2
    (1 ≤ d → AllGatesTrue D idx) ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (3 + max 1 (25 * d)) := by
  have h := buildBitonicSort_spec hD hB hK (budget := budget) hIn
  exact ⟨fun hd => (h.1 hd).gates, h.2⟩

theorem buildBitonicSort_argPrevPred {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {k r : ℕ} {key : Fin k → Fin r} {d : ℕ} {st : DagState}
    (hr : 0 < r) (hd : 1 ≤ d)
    (hIn : (st.buildBitonicSort key d).1.InDag D) :
    let idx := (st.buildBitonicSort key d).2
    ∀ fl bg stps tgt lo hi lim qHitLo qHitHi, idx < fl → fl ≤ D.nodes.length →
      qHitLo < qHitHi → qHitHi ≤ 2 ^ (d - 1) →
      (∀ q, qHitLo ≤ q → q < qHitHi →
        ∃ u, 2 * q * r ≤ u ∧ u < (2 * q + 2) * r ∧ lo ≤ u ∧ u < hi ∧
          D.evalPred K D.nodes.length stps tgt u = true) →
      max 1 (max (leafOverlapCount r lo hi 0 qHitLo)
        (leafOverlapCount r lo hi qHitHi (2 ^ (d - 1)))) ≤ bg →
      D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim ≠ .unknown := by
  exact ((buildBitonicSort_spec hD hB hK (budget := 0) hIn).1 hd).complete hr

/-! ### Predecessor search on disjoint images -/

private theorem argPrevDesc_comp_wire_miss {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} (hK : K.Valid D)
    {budget i n d c m : ℕ} {f : WireExpr}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hcx : D.nodes[c]? = some (.wire n m f))
    {fuel rem w k : ℕ} (hf : i < fuel) (hwn : w < n) (hrem : 2 ≤ rem)
    (hpre : f.preimages w m = []) :
    let res := D.argPrevDesc K D.allGates D.nodes.length budget fuel rem i w k
    res.1 ≠ .unknown ∧ rem - 2 ≤ res.2 := by
  have hclt : c < i := hD.lt hx (j := c) (by simp [DagNode.children])
  have hSc : K.size c = 0 := by rw [(hK c).1, hD.code_eq hcx]; simp [DagNode.eval]
  have hAc := cacheArity_wire hD hK hcx
  cases fuel with
  | zero => omega
  | succ fl =>
    cases rem with
    | zero => omega
    | succ r =>
      unfold argPrevDesc
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte, hx, hSc, Nat.add_zero, show ¬ n ≤ w by omega, hAc,
          show ¬ k ≤ 0 by omega]
        cases fl with
        | zero => omega
        | succ fl' =>
          have hpre' : D.outPreimagesDesc K D.allGates (fl' + 1) c w = some [] := by
            simp [outPreimagesDesc, hcx, hpre]
          rw [hpre']; dsimp only
          cases r with
          | zero => omega
          | succ r' =>
            unfold argPrevDesc; simp

theorem argPrevOk_append_wireComp_disj {D : AugDag}
    (hD : D.ChildrenEarlier) {K : DagCache} (hK : K.Valid D)
    {budget i n lc rc l rt sl sr mL mR Clc Crc : ℕ} {fL fR : WireExpr}
    (hx : D.nodes[i]? = some (.append n lc rc))
    (hlcx : D.nodes[lc]? = some (.comp n l sl))
    (hrcx : D.nodes[rc]? = some (.comp n rt sr))
    (hslx : D.nodes[sl]? = some (.wire n mL fL))
    (hsrx : D.nodes[sr]? = some (.wire n mR fR))
    (hlc : ArgPrevOk D K budget lc Clc) (hrc : ArgPrevOk D K budget rc Crc)
    (hdisj : ∀ w < n, fL.preimages w mL = [] ∨ fR.preimages w mR = []) :
    ArgPrevOk D K budget i (3 + max Clc Crc) :=
  fun fuel rem w k hi hlen hcost =>
    argPrevDesc_of_pos (by omega) hi hlen hcost fun fl r hf hfn hfn' hrem hk0 => by
      have hlclt : lc < fl := (hD.lt hx (j := lc) (by simp [DagNode.children])).trans_le hf
      have hrclt : rc < fl := (hD.lt hx (j := rc) (by simp [DagNode.children])).trans_le hf
      · simp only [argPrevDesc, hk0, ↓reduceIte, hx]
        split_ifs with h1 h2 hk1 hk2
        · obtain ⟨hne, hge⟩ := hlc fl r w (min k (K.arity lc)) hlclt hfn' (by omega)
          exact ⟨hne, by omega⟩
        · exact ⟨by simp, by omega⟩
        · obtain ⟨hne, hge⟩ := hrc fl r (w - K.size lc) (k - K.arity lc) hrclt hfn' (by omega)
          exact ⟨prevResult_shift_ne_unknown _ hne, by omega⟩
        · obtain ⟨hne, hge⟩ := hlc fl r w k hlclt hfn' (by omega)
          exact ⟨hne, by omega⟩
        · have hwn : w < n := by omega
          rcases hdisj w hwn with hLnil | hRnil
          · obtain ⟨hneR, hgeR⟩ := hrc fl r w (k - K.arity lc) hrclt hfn' (by omega)
            cases hrR : D.argPrevDesc K D.allGates D.nodes.length budget fl r rc w
                (k - K.arity lc) with
            | mk rR rem1 =>
              rw [hrR] at hneR hgeR
              cases rR with
              | hit j => dsimp only; exact ⟨by simp, by omega⟩
              | unknown => exact absurd rfl hneR
              | miss =>
                dsimp only
                obtain ⟨hneL, hgeL⟩ := argPrevDesc_comp_wire_miss (budget := budget)
                  (fuel := fl) (rem := rem1) (k := K.arity lc) hD hK hlcx hslx hlclt hwn
                  (by omega) hLnil
                exact ⟨hneL, by omega⟩
          · obtain ⟨hneR, hgeR⟩ := argPrevDesc_comp_wire_miss (budget := budget)
              (fuel := fl) (rem := r) (k := k - K.arity lc) hD hK hrcx hsrx hrclt hwn
              (by omega) hRnil
            cases hrR : D.argPrevDesc K D.allGates D.nodes.length budget fl r rc w
                (k - K.arity lc) with
            | mk rR rem1 =>
              rw [hrR] at hneR hgeR
              cases rR with
              | hit j => dsimp only; exact ⟨by simp, by omega⟩
              | unknown => exact absurd rfl hneR
              | miss =>
                dsimp only
                obtain ⟨hneL, hgeL⟩ := hlc fl rem1 w (K.arity lc) hlclt hfn' (by omega)
                exact ⟨hneL, by omega⟩

/-! ### `buildUnlayer`, `buildUnhalves`, `buildUnchain`, `buildUnsortAux`, and `buildUnsort` -/

private theorem eval_selectExpr (a t r α β i : ℕ) :
    (DagSort.selectExpr a t r α β).eval i =
      if i < a * 2 then α * 2 + i else t * 2 + β * r + (i - a * 2) := by
  simp only [DagSort.selectExpr, WireExpr.eval, Nat.mod_zero, one_mul]
  split <;> omega

private theorem selectExpr_inj {a t r α β : ℕ} (hle : α + a ≤ t) :
    ∀ x y, (DagSort.selectExpr a t r α β).eval x = (DagSort.selectExpr a t r α β).eval y →
      x = y := by
  intro x y hxy
  rw [eval_selectExpr, eval_selectExpr] at hxy
  split_ifs at hxy <;> omega

private theorem code_comp_wire_no_out {D : AugDag} (hD : D.ChildrenEarlier)
    {i n d c m : ℕ} {f : WireExpr}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hcx : D.nodes[c]? = some (.wire n m f))
    {w : ℕ} (hwn : w < n) (hpre : f.preimages w m = []) :
    ∀ o : ℕ, (D.code i).2[o]? ≠ some w := by
  intro o ho
  rw [hD.code_eq hx] at ho
  simp only [DagNode.eval, Circuit.getElem?_compCode_snd, Option.map_eq_some_iff] at ho
  obtain ⟨v, hv, hcw⟩ := ho
  have hcm : (D.code c).2.length = m := by rw [hD.code_eq hcx]; simp [DagNode.eval]
  have hc1 : (D.code c).1.length = 0 := by rw [hD.code_eq hcx]; simp [DagNode.eval]
  unfold Circuit.compCodeWire at hcw
  split_ifs at hcw with hvm
  · rw [List.getD_eq_getElem?_getD, hD.code_eq hcx] at hcw
    simp only [DagNode.eval, getElem?_map_range, show v < m by omega, ↓reduceIte,
      WireExpr.wire_eq_eval, Option.getD_some] at hcw
    have hmem : v ∈ f.preimages w m :=
      (f.mem_preimages (y := w) (n := m) (j := v)).2 ⟨by omega, hcw⟩
    rw [hpre] at hmem; cases hmem
  · omega

theorem buildUnlayer_extends (s : DagState) (r n sw : ℕ) :
    s.Extends (s.buildUnlayer r n sw).1 := by
  dsimp only [DagState.buildUnlayer]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildUnlayer_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache}
    (hK : K.Valid D) {budget r n sw : ℕ} {st : DagState}
    (hIn : (st.buildUnlayer r n sw).1.InDag D)
    (hAGsw : AllGatesTrue D sw) (hPreSw : OutPreBound D K sw 1)
    (hArgSw : ArgPrevOk D K budget sw 1) :
    let idx := (st.buildUnlayer r n sw).2
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧ ArgPrevOk D K budget idx 8 := by
  dsimp only [DagState.buildUnlayer] at hIn ⊢
  rcases hr1 : st.push (.wire (n * 2 + (n + n) * r) (n * (2 + (r + r)))
    (DagSort.unlayerGatherExpr n r)) with ⟨s1, g⟩
  rcases hr2 : s1.push (.replicate (2 + (r + r)) n sw) with ⟨s2, rep⟩
  rcases hr3 : s2.push (.comp (n * 2 + (n + n) * r) rep g) with ⟨s3, inner⟩
  rcases hr4 : s3.push (.wire (n * (r + r)) ((n + n) * r) (DagSort.scatterExpr n r)) with ⟨s4, w⟩
  rcases hr5 : s4.push (.comp (n * 2 + (n + n) * r) w inner) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hAGrep : AllGatesTrue D rep := allGates_replicate hD h2x hAGsw
  have hAGinner : AllGatesTrue D inner := allGates_comp_left hD h3x hAGrep
  have hAGidx : AllGatesTrue D idx := allGates_comp_right hD h5x hAGinner
  have hPreG : OutPreBound D K g 1 := by
    refine outPreBound_of_inverse h1x (DagSort.eval_unlayerGatherExpr n r)
      (bitonicSortTraceCircuit.layerScatter n r) ?_
    intro i
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    refine Fin.addCases (fun b => ?_) (fun b => ?_) b
    · simp only [bitonicSortTraceCircuit.layerScatter, bitonicSortTraceCircuit.unlayerGather,
        Equiv.symm_apply_apply, Fin.addCases_left]
    · refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
        simp only [bitonicSortTraceCircuit.layerScatter, bitonicSortTraceCircuit.unlayerGather,
          Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
  have hPreW : OutPreBound D K w 1 := by
    refine outPreBound_of_inverse h4x (DagSort.eval_scatterExpr n r)
      (bitonicLayerCircuit.gather n r) ?_
    intro i
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [bitonicLayerCircuit.gather, bitonicLayerCircuit.pairInput,
        bitonicLayerCircuit.scatter, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
  have hPreRep : OutPreBound D K rep 1 := outPreBound_replicate hD h2x hPreSw
  have hPreInner : OutPreBound D K inner 1 := outPreBound_comp_allGates hD h3x hAGrep hPreRep
  have hPreIdx : OutPreBound D K idx 1 := by
    simpa using outPreBound_comp hD h5x hPreInner hPreW
  have hArgG : ArgPrevOk D K budget g 1 := argPrevOk_wire h1x
  have hArgRep : ArgPrevOk D K budget rep 2 := argPrevOk_replicate hD h2x hArgSw
  have hArgInner : ArgPrevOk D K budget inner 4 :=
    (argPrevOk_comp_outPre hD hB hK h3x hPreG hArgG hArgRep hArgRep.toInput).mono (by omega)
  have hArgW : ArgPrevOk D K budget w 1 := argPrevOk_wire h4x
  have hArgIdx : ArgPrevOk D K budget idx 8 :=
    (argPrevOk_comp_outPre hD hB hK h5x hPreInner hArgInner hArgW hArgW.toInput).mono (by omega)
  exact ⟨hAGidx, hPreIdx, hArgIdx⟩

theorem buildUnhalves_extends (s : DagState) (a b n r l rt : ℕ) :
    s.Extends (s.buildUnhalves a b n r l rt).1 := by
  dsimp only [DagState.buildUnhalves]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildUnhalves_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache}
    (hK : K.Valid D) {budget a b n r l rt Cl Crt : ℕ} {st : DagState}
    (hIn : (st.buildUnhalves a b n r l rt).1.InDag D)
    (hPrel : OutPreBound D K l 1) (hPrer : OutPreBound D K rt 1)
    (hArgl : ArgPrevOk D K budget l Cl) (hArgr : ArgPrevOk D K budget rt Crt) :
    let idx := (st.buildUnhalves a b n r l rt).2
    OutPreBound D K idx 1 ∧ ArgPrevOk D K budget idx (7 + max Cl Crt) := by
  dsimp only [DagState.buildUnhalves] at hIn ⊢
  set inp := (a + b) * 2 + (n + n) * r
  rcases hr1 : st.push (.wire inp (a * 2 + n * r) (DagSort.selectExpr a (a + b) r 0 0)) with
    ⟨s1, sl⟩
  rcases hr2 : s1.push (.wire inp (b * 2 + n * r) (DagSort.selectExpr b (a + b) r a n)) with
    ⟨s2, sr⟩
  rcases hr3 : s2.push (.comp inp l sl) with ⟨s3, lc⟩
  rcases hr4 : s3.push (.comp inp rt sr) with ⟨s4, rc⟩
  rcases hr5 : s4.push (.append inp lc rc) with ⟨s5, app⟩
  rcases hr6 : s5.push (.wire (n * r + n * r) ((n + n) * r) idE) with ⟨s6, w⟩
  rcases hr7 : s6.push (.comp inp w app) with ⟨s7, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  have hdisjPre : ∀ wire < inp,
      (DagSort.selectExpr a (a + b) r 0 0).preimages wire (a * 2 + n * r) = [] ∨
      (DagSort.selectExpr b (a + b) r a n).preimages wire (b * 2 + n * r) = [] := by
    intro wire _
    by_cases hmemL : (DagSort.selectExpr a (a + b) r 0 0).preimages wire (a * 2 + n * r) = []
    · exact Or.inl hmemL
    · right
      rw [List.eq_nil_iff_forall_not_mem]
      intro y hy
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hmemL
      have hx' := ((DagSort.selectExpr a (a + b) r 0 0).mem_preimages (y := wire)
        (n := a * 2 + n * r) (j := x)).1 hx
      have hy' := ((DagSort.selectExpr b (a + b) r a n).mem_preimages (y := wire)
        (n := b * 2 + n * r) (j := y)).1 hy
      rw [eval_selectExpr] at hx' hy'
      have heq := hx'.2.trans hy'.2.symm
      split_ifs at heq <;> omega
  have hPreSL : OutPreBound D K sl 1 :=
    outPreBound_of_bij_wire h1x fun x _ y _ h => selectExpr_inj (by omega) x y h
  have hPreSR : OutPreBound D K sr 1 :=
    outPreBound_of_bij_wire h2x fun x _ y _ h => selectExpr_inj (by omega) x y h
  have hPreLC : OutPreBound D K lc 1 := by simpa using outPreBound_comp hD h3x hPreSL hPrel
  have hPreRC : OutPreBound D K rc 1 := by simpa using outPreBound_comp hD h4x hPreSR hPrer
  have hPreApp : OutPreBound D K app 1 := by
    have h := outPreBound_append_disj hD hB hK h5x hPreLC hPreRC fun wire hw => by
      rcases hdisjPre wire hw with hL | hR
      · exact Or.inl (code_comp_wire_no_out hD h3x h1x hw hL)
      · exact Or.inr (code_comp_wire_no_out hD h4x h2x hw hR)
    simpa using h
  have hPreW : OutPreBound D K w 1 := by
    simpa [WireExpr.fanout] using outPreBound_wire (K := K) h6x (by simp [WireExpr.Nondeg])
  have hPreIdx : OutPreBound D K idx 1 := by simpa using outPreBound_comp hD h7x hPreApp hPreW
  have hArgSL : ArgPrevOk D K budget sl 1 := argPrevOk_wire h1x
  have hArgSR : ArgPrevOk D K budget sr 1 := argPrevOk_wire h2x
  have hArgLC : ArgPrevOk D K budget lc (2 + Cl) :=
    (argPrevOk_comp_outPre hD hB hK h3x hPreSL hArgSL hArgl hArgl.toInput).mono (by omega)
  have hArgRC : ArgPrevOk D K budget rc (2 + Crt) :=
    (argPrevOk_comp_outPre hD hB hK h4x hPreSR hArgSR hArgr hArgr.toInput).mono (by omega)
  have hArgApp : ArgPrevOk D K budget app (5 + max Cl Crt) :=
    (argPrevOk_append_wireComp_disj hD hK h5x h3x h4x h1x h2x hArgLC hArgRC hdisjPre).mono
      (by omega)
  have hArgW : ArgPrevOk D K budget w 1 := argPrevOk_wire h6x
  have hArgIdx : ArgPrevOk D K budget idx (7 + max Cl Crt) :=
    (argPrevOk_comp_outPre hD hB hK h7x hPreApp hArgApp hArgW hArgW.toInput).mono (by omega)
  exact ⟨hPreIdx, hArgIdx⟩

theorem buildUnchain_extends (s : DagState) (a b n r fst snd : ℕ) :
    s.Extends (s.buildUnchain a b n r fst snd).1 := by
  dsimp only [DagState.buildUnchain]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildUnchain_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache}
    (hK : K.Valid D) {budget a b n r fst snd Cf Cs : ℕ} {st : DagState}
    (hIn : (st.buildUnchain a b n r fst snd).1.InDag D)
    (hPref : OutPreBound D K fst 1) (hPres : OutPreBound D K snd 1)
    (hArgf : ArgPrevOk D K budget fst Cf) (hArgs : ArgPrevOk D K budget snd Cs) :
    let idx := (st.buildUnchain a b n r fst snd).2
    OutPreBound D K idx 1 ∧ ArgPrevOk D K budget idx (5 + Cf + Cs) := by
  dsimp only [DagState.buildUnchain] at hIn ⊢
  set inp := (a + b) * 2 + n * r
  rcases hr1 : st.push (.wire inp (a * 2) idE) with ⟨s1, w⟩
  rcases hr2 : s1.push (.wire inp (b * 2 + n * r) (DagSort.selectExpr b (a + b) r a 0)) with
    ⟨s2, sel⟩
  rcases hr3 : s2.push (.comp inp snd sel) with ⟨s3, sc⟩
  rcases hr4 : s3.push (.append inp w sc) with ⟨s4, app⟩
  rcases hr5 : s4.push (.comp inp fst app) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hPreW : OutPreBound D K w 1 := by
    simpa [WireExpr.fanout] using outPreBound_wire (K := K) h1x (by simp [WireExpr.Nondeg])
  have hPreSel : OutPreBound D K sel 1 :=
    outPreBound_of_bij_wire h2x fun x _ y _ h => selectExpr_inj (by omega) x y h
  have hPreSC : OutPreBound D K sc 1 := by simpa using outPreBound_comp hD h3x hPreSel hPres
  have hPreApp : OutPreBound D K app 1 := by
    have h := outPreBound_append_disj hD hB hK h4x hPreW hPreSC fun wire hw => by
      by_cases hlt : wire < a * 2
      · right
        refine code_comp_wire_no_out hD h3x h2x hw ?_
        rw [List.eq_nil_iff_forall_not_mem]
        intro y hy
        have hy' := ((DagSort.selectExpr b (a + b) r a 0).mem_preimages (y := wire)
          (n := b * 2 + n * r) (j := y)).1 hy
        rw [eval_selectExpr] at hy'
        split_ifs at hy' <;> omega
      · left
        intro o ho
        rw [hD.code_eq h1x] at ho
        simp only [DagNode.eval, getElem?_map_range] at ho
        split_ifs at ho with ho'
        simp only [WireExpr.wire_eq_eval, idE, WireExpr.eval, Option.some.injEq] at ho
        omega
    simpa using h
  have hPreIdx : OutPreBound D K idx 1 := by simpa using outPreBound_comp hD h5x hPreApp hPref
  have hArgW : ArgPrevOk D K budget w 1 := argPrevOk_wire h1x
  have hArgSel : ArgPrevOk D K budget sel 1 := argPrevOk_wire h2x
  have hArgSC : ArgPrevOk D K budget sc (2 + Cs) :=
    (argPrevOk_comp_outPre hD hB hK h3x hPreSel hArgSel hArgs hArgs.toInput).mono (by omega)
  have hArgApp : ArgPrevOk D K budget app (4 + Cs) :=
    (argPrevOk_append hD h4x hArgW hArgSC).mono (by omega)
  have hArgIdx : ArgPrevOk D K budget idx (5 + Cf + Cs) :=
    (argPrevOk_comp_outPre hD hB hK h5x hPreApp hArgApp hArgf hArgf.toInput).mono (by omega)
  exact ⟨hPreIdx, hArgIdx⟩

theorem buildUnsortAux_extends (r sw : ℕ) :
    ∀ d (s : DagState), s.Extends (DagState.buildUnsortAux r sw d s).1
  | 0, s => DagState.push_extends s _
  | d + 1, s => by
    dsimp only [DagState.buildUnsortAux]
    rcases hr0 : DagState.buildUnsortAux r sw d s with ⟨s0, um, us⟩
    dsimp only
    have e0 : s.Extends s0 := by have := buildUnsortAux_extends r sw d s; rwa [hr0] at this
    exact e0.trans ((buildUnlayer_extends _ _ _ _).trans
      ((buildUnhalves_extends _ _ _ _ _ _ _).trans
      ((buildUnchain_extends _ _ _ _ _ _ _).trans ((buildUnhalves_extends _ _ _ _ _ _ _).trans
        (buildUnchain_extends _ _ _ _ _ _ _)))))

theorem buildUnsortAux_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget r sw : ℕ}
    (hAGsw : AllGatesTrue D sw) (hPreSw : OutPreBound D K sw 1)
    (hArgSw : ArgPrevOk D K budget sw 1) :
    ∀ d (st : DagState), (DagState.buildUnsortAux r sw d st).1.InDag D →
      let (_, unmerge, unsort) := DagState.buildUnsortAux r sw d st
      OutPreBound D K unmerge 1 ∧ OutPreBound D K unsort 1 ∧
      ArgPrevOk D K budget unmerge (1 + 20 * d) ∧
      ArgPrevOk D K budget unsort (1 + 33 * d + 10 * d * d)
  | 0, st, hIn => by
    dsimp only [DagState.buildUnsortAux] at hIn ⊢
    rcases hr0 : st.push (.wire r r idE) with ⟨s0, id0⟩
    rw [hr0] at hIn; dsimp only at hIn ⊢
    obtain ⟨-, h0x⟩ := hIn.of_push hr0
    have hPre0 : OutPreBound D K id0 1 := by
      simpa [WireExpr.fanout] using outPreBound_wire (K := K) h0x (by simp [WireExpr.Nondeg])
    have hArg0 : ArgPrevOk D K budget id0 1 := argPrevOk_wire h0x
    exact ⟨hPre0, hPre0, hArg0, hArg0⟩
  | d + 1, st, hIn => by
    dsimp only [DagState.buildUnsortAux] at hIn ⊢
    rcases hr0 : DagState.buildUnsortAux r sw d st with ⟨s0, um, us⟩
    rw [hr0] at hIn; dsimp only at hIn ⊢
    set n := arity d; set mt := mergeTraceSize d; set stz := sortTraceSize d
    rcases hr1 : s0.buildUnlayer r n sw with ⟨s1, ul⟩
    rcases hr2 : s1.buildUnhalves mt mt n r um um with ⟨s2, uhm⟩
    rcases hr3 : s2.buildUnchain n (mt + mt) (n + n) r ul uhm with ⟨s3, um'⟩
    rcases hr4 : s3.buildUnhalves stz stz n r us us with ⟨s4, uhs⟩
    rcases hr5 : s4.buildUnchain (stz + stz) (mergeTraceSize (d + 1)) (n + n) r uhs um' with
      ⟨s5, us'⟩
    simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
    have hIn4 : s4.InDag D := (buildUnchain_extends ..).inDag (by rw [hr5]; exact hIn)
    have hIn3 : s3.InDag D := (buildUnhalves_extends ..).inDag (by rw [hr4]; exact hIn4)
    have hIn2 : s2.InDag D := (buildUnchain_extends ..).inDag (by rw [hr3]; exact hIn3)
    have hIn1 : s1.InDag D := (buildUnhalves_extends ..).inDag (by rw [hr2]; exact hIn2)
    have hIn0 : s0.InDag D := (buildUnlayer_extends ..).inDag (by rw [hr1]; exact hIn1)
    have hIH :=
      buildUnsortAux_invariants hD hB hK hAGsw hPreSw hArgSw d st (by rw [hr0]; exact hIn0)
    rw [hr0] at hIH; obtain ⟨hPum, hPus, hAum, hAus⟩ := hIH
    have hUL := buildUnlayer_invariants hD hB hK (by rw [hr1]; exact hIn1) hAGsw hPreSw hArgSw
    rw [hr1] at hUL
    have hUHM := buildUnhalves_invariants hD hB hK (by rw [hr2]; exact hIn2) hPum hPum hAum hAum
    rw [hr2] at hUHM
    have hUM' := buildUnchain_invariants hD hB hK (by rw [hr3]; exact hIn3)
      hUL.2.1 hUHM.1 hUL.2.2 hUHM.2
    rw [hr3] at hUM'
    have hUHS := buildUnhalves_invariants hD hB hK (by rw [hr4]; exact hIn4) hPus hPus hAus hAus
    rw [hr4] at hUHS
    have hUS' := buildUnchain_invariants hD hB hK (by rw [hr5]; exact hIn)
      hUHS.1 hUM'.1 hUHS.2 hUM'.2
    rw [hr5] at hUS'
    refine ⟨hUM'.1, hUS'.1, hUM'.2.mono (by omega), hUS'.2.mono ?_⟩
    have hsq : 10 * (d + 1) * (d + 1) = 10 * d * d + 20 * d + 10 := by ring
    omega

theorem buildUnsort_extends (s : DagState) (width d : ℕ) :
    s.Extends (s.buildUnsort width d).1 := by
  dsimp only [DagState.buildUnsort]
  exact (DagState.push_extends _ _).trans (buildUnsortAux_extends width _ d _)

theorem buildUnsort_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget width d : ℕ} {st : DagState}
    (hIn : (st.buildUnsort width d).1.InDag D) :
    let idx := (st.buildUnsort width d).2
    OutPreBound D K idx 1 ∧ ArgPrevOk D K budget idx (1 + 33 * d + 10 * d * d) := by
  dsimp only [DagState.buildUnsort] at hIn ⊢
  rcases hr1 : st.push (.leaf (2 + (width + width)) (compareSwapCircuit.switch width).code) with
    ⟨s1, sw⟩
  rw [hr1] at hIn; dsimp only at hIn ⊢
  have hIn1 : s1.InDag D := (buildUnsortAux_extends width sw d s1).inDag hIn
  obtain ⟨-, hswx⟩ := hIn1.of_push hr1
  have hAux := buildUnsortAux_invariants hD hB hK (budget := budget)
    (allGates_leaf hD hswx (switch_allGates width))
    (outPreBound_leaf_nodup hswx (switch_outputs_nodup width))
    (argPrevOk_leaf (budget := budget) hswx) d s1 hIn
  exact ⟨hAux.2.1, hAux.2.2.2⟩

/-! ### `buildBroadcast`, `buildRouteValues`, and `buildTraceCheck` invariants -/

private theorem broadcastOutputExpr_inj (count h width : ℕ) :
    ∀ a < count * (h + width), ∀ b < count * (h + width),
      (broadcastOutputExpr count h width).eval a = (broadcastOutputExpr count h width).eval b →
      a = b := by
  intro a ha b hb hab
  have h1 := eval_broadcastOutputExpr count h width ⟨a, ha⟩
  have h2 := eval_broadcastOutputExpr count h width ⟨b, hb⟩
  have heq : broadcastCircuit.outputWire count h width ⟨a, ha⟩ =
      broadcastCircuit.outputWire count h width ⟨b, hb⟩ :=
    Fin.ext (h1.symm.trans (hab.trans h2))
  let undo : Fin (count * (h + width) + width * count) → Fin (count * (h + width)) :=
    Fin.addCases id fun i =>
      let br := finProdFinEquiv.symm i
      finProdFinEquiv (br.2, Fin.natAdd h br.1)
  have hinv : Function.LeftInverse undo (broadcastCircuit.outputWire count h width) := by
    intro i
    obtain ⟨⟨row, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
    refine Fin.addCases (fun b => ?_) (fun b => ?_) bit <;>
      simp only [undo, broadcastCircuit.outputWire, Equiv.symm_apply_apply, id_eq,
        Fin.addCases_left, Fin.addCases_right]
  exact congrArg Fin.val (hinv.injective heq)

theorem buildBroadcast_extends (s : DagState) (count k width : ℕ) :
    s.Extends (s.buildBroadcast count k width).1 := by
  dsimp only [DagState.buildBroadcast]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildBroadcast_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget count k width : ℕ} {st : DagState}
    (hIn : (st.buildBroadcast count k width).1.InDag D) :
    let idx := (st.buildBroadcast count k width).2
    OutPreBound D K idx 1 ∧ ArgPrevOk D K budget idx (4 * width + 12) := by
  dsimp only [DagState.buildBroadcast] at hIn ⊢
  set R := k + 1 + width; set inp := count * R
  rcases hr1 : st.push (.pi inp (width * count) (.broadcastSources count k width)) with ⟨s1, srcs⟩
  rcases hr2 : s1.push (.pi inp count (.broadcastLinks count k width)) with ⟨s2, lnks⟩
  rcases hr3 : s2.push (.append inp srcs lnks) with ⟨s3, app1⟩
  rcases hr4 : s3.push (.propagate count) with ⟨s4, prop⟩
  rcases hr5 : s4.push (.replicate (count + count) width prop) with ⟨s5, rep⟩
  rcases hr6 : s5.push (.wire (width * count + count) (width * (count + count))
    (scansWireExpr count width width)) with ⟨s6, scw⟩
  rcases hr7 : s6.push (.comp (width * count + count) rep scw) with ⟨s7, scans⟩
  rcases hr8 : s7.push (.comp inp scans app1) with ⟨s8, vals⟩
  rcases hr9 : s8.push (.wire inp inp idE) with ⟨s9, idn⟩
  rcases hr10 : s9.push (.append inp idn vals) with ⟨s10, app2⟩
  rcases hr11 : s10.push (.wire (inp + width * count) inp
    (broadcastOutputExpr count (k + 1) width)) with ⟨s11, outw⟩
  rcases hr12 : s11.push (.comp inp outw app2) with ⟨s12, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x, h11x, h12x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12]
  have hAGsrcs : AllGatesTrue D srcs :=
    allGates_pi hD h1x (by simp [DagCodeFamilyPrev.outputsAllGates, inp, R])
  have hAGlnks : AllGatesTrue D lnks :=
    allGates_pi hD h2x (by simp [DagCodeFamilyPrev.outputsAllGates, inp, R])
  have hAGprop : AllGatesTrue D prop := allGates_propagate hD h4x
  have hAGrep : AllGatesTrue D rep := allGates_replicate hD h5x hAGprop
  have hAGscans : AllGatesTrue D scans := allGates_comp_left hD h7x hAGrep
  have hAGvals : AllGatesTrue D vals := allGates_comp_left hD h8x hAGscans
  have hPreSrcs : OutPreBound D K srcs 1 :=
    outPreBound_pi_allGates_one h1x (by simp [DagCodeFamilyPrev.outputsAllGates, inp, R])
      (fun t => by simp [DagCodeFamily.member, AugFamily.memberCode])
  have hPreLnks : OutPreBound D K lnks 1 :=
    outPreBound_pi_allGates_one h2x (by simp [DagCodeFamilyPrev.outputsAllGates, inp, R])
      (fun t => by simp [DagCodeFamily.member, AugFamily.memberCode]; split_ifs <;> simp)
  have hPreApp1 : OutPreBound D K app1 1 := by
    simpa using outPreBound_append_allGates hD hB hK h3x hAGsrcs hAGlnks hPreSrcs hPreLnks
  have hPreProp : OutPreBound D K prop 1 := outPreBound_propagate h4x
  have hPreRep : OutPreBound D K rep 1 := outPreBound_replicate hD h5x hPreProp
  have hPreScw : OutPreBound D K scw (2 * width + 1) :=
    (outPreBound_wire (K := K) h6x (nondeg_scansWireExpr count width width)).mono
      (fanout_scansWireExpr count width width)
  have hPreScans : OutPreBound D K scans 1 := outPreBound_comp_allGates hD h7x hAGrep hPreRep
  have hPreVals : OutPreBound D K vals 1 := outPreBound_comp_allGates hD h8x hAGscans hPreScans
  have hPreIdn : OutPreBound D K idn 1 := by
    simpa [WireExpr.fanout] using outPreBound_wire (K := K) h9x (by simp [WireExpr.Nondeg])
  have hPreApp2 : OutPreBound D K app2 1 := by
    have h := outPreBound_append_disj hD hB hK h10x hPreIdn hPreVals fun wire hw => by
      right
      intro o ho
      have hge := allGates_spec hD hB vals hAGvals wire (List.mem_of_getElem? ho)
      have hvin : D.inputs vals = inp := by rw [D.inputs_of_getElem? h8x]; rfl
      omega
    simpa using h
  have hPreOutw : OutPreBound D K outw 1 :=
    outPreBound_of_bij_wire h11x (broadcastOutputExpr_inj count (k + 1) width)
  have hPreIdx : OutPreBound D K idx 1 := by simpa using outPreBound_comp hD h12x hPreApp2 hPreOutw
  have hArgSrcs : ArgPrevOk D K budget srcs 1 := argPrevOk_pi h1x
  have hArgLnks : ArgPrevOk D K budget lnks 1 := argPrevOk_pi h2x
  have hArgApp1 : ArgPrevOk D K budget app1 3 := argPrevOk_append hD h3x hArgSrcs hArgLnks
  have hArgProp : ArgPrevOk D K budget prop 1 := argPrevOk_propagate h4x
  have hArgRep : ArgPrevOk D K budget rep 2 := argPrevOk_replicate hD h5x hArgProp
  have hArgScw : ArgPrevOk D K budget scw 1 := argPrevOk_wire h6x
  have hArgScans : ArgPrevOk D K budget scans (4 * width + 4) :=
    (argPrevOk_comp_outPre hD hB hK h7x hPreScw hArgScw hArgRep hArgRep.toInput).mono (by omega)
  have hArgVals : ArgPrevOk D K budget vals (4 * width + 8) :=
    (argPrevOk_comp_outPre hD hB hK h8x hPreApp1 hArgApp1 hArgScans hArgScans.toInput).mono
      (by omega)
  have hArgIdn : ArgPrevOk D K budget idn 1 := argPrevOk_wire h9x
  have hArgApp2 : ArgPrevOk D K budget app2 (4 * width + 10) :=
    (argPrevOk_append hD h10x hArgIdn hArgVals).mono (by omega)
  have hArgOutw : ArgPrevOk D K budget outw 1 := argPrevOk_wire h11x
  have hArgIdx : ArgPrevOk D K budget idx (4 * width + 12) :=
    (argPrevOk_comp_outPre hD hB hK h12x hPreApp2 hArgApp2 hArgOutw hArgOutw.toInput).mono
      (by omega)
  exact ⟨hPreIdx, hArgIdx⟩

private theorem answerWiringExpr_inj (n h width : ℕ) :
    ∀ a < n * width, ∀ b < n * width,
      (answerWiringExpr h width).eval a = (answerWiringExpr h width).eval b → a = b := by
  intro a ha b hb hab
  have h1 := eval_answerWiringExpr n h width ⟨a, ha⟩
  have h2 := eval_answerWiringExpr n h width ⟨b, hb⟩
  have heq : (let jb := finProdFinEquiv.symm (⟨a, ha⟩ : Fin (n * width))
      finProdFinEquiv (jb.1, Fin.natAdd h jb.2)) =
      (let jb := finProdFinEquiv.symm (⟨b, hb⟩ : Fin (n * width))
      finProdFinEquiv (jb.1, Fin.natAdd h jb.2)) :=
    Fin.ext (h1.symm.trans (hab.trans h2))
  obtain ⟨h3a, h3b⟩ := Prod.mk.inj (finProdFinEquiv.injective heq)
  have h4 : finProdFinEquiv.symm (⟨a, ha⟩ : Fin (n * width)) =
      finProdFinEquiv.symm (⟨b, hb⟩ : Fin (n * width)) :=
    Prod.ext h3a (Fin.natAdd_injective _ _ h3b)
  exact congrArg Fin.val (finProdFinEquiv.symm.injective h4)

theorem buildRouteValues_extends (s : DagState) (k d width : ℕ) :
    s.Extends (s.buildRouteValues k d width).1 := by
  dsimp only [DagState.buildRouteValues]
  exact (buildSortTrace_extends _ _ _).trans ((buildBroadcast_extends _ _ _ _).trans
    ((DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
      ((DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
        ((DagState.push_extends _ _).trans ((buildUnsort_extends _ _ _).trans
          (DagState.push_extends _ _))))))))

private theorem buildRouteValues_spec {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget k d width : ℕ} {st : DagState}
    (hIn : (st.buildRouteValues k d width).1.InDag D) :
    let idx := (st.buildRouteValues k d width).2
    (1 ≤ d → HitSearch D K idx (k + 1 + width) d) ∧
      OutPreBound D K idx 1 ∧ ArgPrevOk D K budget idx (10 * d * d + 58 * d + 4 * width + 19) := by
  dsimp only [DagState.buildRouteValues] at hIn ⊢
  set h := k + 1; set n := arity d; set tr := sortTraceSize d * 2
  set key := routeValuesCircuit.matchingSelector (Fin.castSucc : Fin k → Fin h) (Fin.last k) width
  rcases hr1 : st.buildSortTrace key d with ⟨s1, srt⟩
  rcases hr2 : s1.buildBroadcast n k width with ⟨s2, bc⟩
  rcases hr3 : s2.push (.wire (n * (h + width)) (n * width) (answerWiringExpr h width)) with
    ⟨s3, aw⟩
  rcases hr4 : s3.push (.comp (n * (h + width)) aw bc) with ⟨s4, ans⟩
  rcases hr5 : s4.push (.wire tr tr idE) with ⟨s5, idn⟩
  rcases hr6 : s5.push (.parallel tr (n * (h + width)) idn ans) with ⟨s6, par⟩
  rcases hr7 : s6.push (.comp (n * (h + width)) par srt) with ⟨s7, mid⟩
  rcases hr8 : s7.buildUnsort width d with ⟨s8, us⟩
  rcases hr9 : s8.push (.comp (n * (h + width)) us mid) with ⟨s9, idx⟩
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9] at hIn
  dsimp only at hIn ⊢
  obtain ⟨hIn8, h9x⟩ := hIn.of_push hr9
  have hIn7 : s7.InDag D := (buildUnsort_extends ..).inDag (by rw [hr8]; exact hIn8)
  obtain ⟨hIn2, h3x, h4x, h5x, h6x, h7x⟩ := dag_pushes hIn7 [hr3, hr4, hr5, hr6, hr7]
  have hIn1 : s1.InDag D := (buildBroadcast_extends ..).inDag (by rw [hr2]; exact hIn2)
  have hST := buildSortTrace_spec hD hB hK (budget := budget) (by rw [hr1]; exact hIn1)
  rw [hr1] at hST
  have hBC := buildBroadcast_invariants hD hB hK (budget := budget) (by rw [hr2]; exact hIn2)
  rw [hr2] at hBC
  have hUS := buildUnsort_invariants hD hB hK (budget := budget) (by rw [hr8]; exact hIn8)
  rw [hr8] at hUS
  have hPreAW : OutPreBound D K aw 1 := outPreBound_of_bij_wire h3x (answerWiringExpr_inj n h width)
  have hPreAns : OutPreBound D K ans 1 := by simpa using outPreBound_comp hD h4x hBC.1 hPreAW
  have hPreIdn : OutPreBound D K idn 1 := by
    simpa [WireExpr.fanout] using outPreBound_wire (K := K) h5x (by simp [WireExpr.Nondeg])
  have hPrePar : OutPreBound D K par 1 := by
    simpa using outPreBound_parallel hD h6x hPreIdn hPreAns
  have hPreMid : OutPreBound D K mid 1 := by simpa using outPreBound_comp hD h7x hST.2.1 hPrePar
  have hPreIdx : OutPreBound D K idx 1 := by simpa using outPreBound_comp hD h9x hPreMid hUS.1
  have hArgAW : ArgPrevOk D K budget aw 1 := argPrevOk_wire h3x
  have hArgAns : ArgPrevOk D K budget ans (4 * width + 14) :=
    (argPrevOk_comp_outPre hD hB hK h4x hBC.1 hBC.2 hArgAW hArgAW.toInput).mono (by omega)
  have hArgIdn : ArgPrevOk D K budget idn 1 := argPrevOk_wire h5x
  have hArgPar : ArgPrevOk D K budget par (4 * width + 15) :=
    (argPrevOk_parallel hD h6x hArgIdn hArgAns).mono (by omega)
  have hArgMid : ArgPrevOk D K budget mid (4 * width + 16 + max 1 (25 * d)) :=
    (argPrevOk_comp_outPre hD hB hK h7x hST.2.1 hST.2.2.1 hArgPar hArgPar.toInput).mono (by omega)
  have hArgIdx : ArgPrevOk D K budget idx (10 * d * d + 58 * d + 4 * width + 19) :=
    (argPrevOk_comp_outPre hD hB hK h9x hPreMid hArgMid hUS.2 hUS.2.toInput).mono (by omega)
  refine ⟨?_, hPreIdx, hArgIdx⟩
  intro hd
  exact ((hST.1 hd).comp_right hD h7x).comp_right hD h9x

theorem buildRouteValues_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget k d width : ℕ} {st : DagState}
    (hIn : (st.buildRouteValues k d width).1.InDag D) :
    let idx := (st.buildRouteValues k d width).2
    OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (10 * d * d + 58 * d + 4 * width + 19) := by
  exact (buildRouteValues_spec hD hB hK (budget := budget) hIn).2

theorem buildRouteValues_allGates {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {k d width : ℕ} {st : DagState} (hd : 1 ≤ d)
    (hIn : (st.buildRouteValues k d width).1.InDag D) :
    AllGatesTrue D (st.buildRouteValues k d width).2 := by
  exact ((buildRouteValues_spec hD hB hK (budget := 0) hIn).1 hd).gates

theorem buildRouteValues_argPrevPred {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {k d width : ℕ} {st : DagState} (hd : 1 ≤ d)
    (hIn : (st.buildRouteValues k d width).1.InDag D) :
    let idx := (st.buildRouteValues k d width).2
    let R := k + 1 + width
    ∀ fl bg stps tgt lo hi lim qHitLo qHitHi, idx < fl → fl ≤ D.nodes.length →
      qHitLo < qHitHi → qHitHi ≤ 2 ^ (d - 1) →
      (∀ q, qHitLo ≤ q → q < qHitHi →
        ∃ u, 2 * q * R ≤ u ∧ u < (2 * q + 2) * R ∧ lo ≤ u ∧ u < hi ∧
          D.evalPred K D.nodes.length stps tgt u = true) →
      max 1 (max (leafOverlapCount R lo hi 0 qHitLo)
        (leafOverlapCount R lo hi qHitHi (2 ^ (d - 1)))) ≤ bg →
      D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim ≠ .unknown := by
  exact ((buildRouteValues_spec hD hB hK (budget := 0) hIn).1 hd).complete (by omega)

private theorem payloadPinExpr_inj (d k r : ℕ) :
    ∀ a < 2 ^ d * r, ∀ b < 2 ^ d * r,
      (payloadPinExpr k r).eval a = (payloadPinExpr k r).eval b → a = b := by
  intro a ha b hb hab
  have h1 := eval_payloadPinExpr d k r ⟨a, ha⟩
  have h2 := eval_payloadPinExpr d k r ⟨b, hb⟩
  have heq : (let u := finProdFinEquiv.symm (⟨a, ha⟩ : Fin (2 ^ d * r))
      finProdFinEquiv ((BitonicSort.finArityEquiv d).symm u.1, Fin.natAdd k u.2)) =
      (let u := finProdFinEquiv.symm (⟨b, hb⟩ : Fin (2 ^ d * r))
      finProdFinEquiv ((BitonicSort.finArityEquiv d).symm u.1, Fin.natAdd k u.2)) :=
    Fin.ext (h1.symm.trans (hab.trans h2))
  obtain ⟨h3a, h3b⟩ := Prod.mk.inj (finProdFinEquiv.injective heq)
  have h4 : finProdFinEquiv.symm (⟨a, ha⟩ : Fin (2 ^ d * r)) =
      finProdFinEquiv.symm (⟨b, hb⟩ : Fin (2 ^ d * r)) :=
    Prod.ext ((BitonicSort.finArityEquiv d).symm.injective h3a) (Fin.natAdd_injective _ _ h3b)
  exact congrArg Fin.val (finProdFinEquiv.symm.injective h4)

theorem buildTraceCheck_extends (s : DagState) (d a w : ℕ) :
    s.Extends (s.buildTraceCheck d a w).1 := by
  dsimp only [DagState.buildTraceCheck]
  exact (buildBitonicSort_extends _ _ _).trans ((DagState.push_extends _ _).trans
    ((DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
      ((DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
        (DagState.push_extends _ _))))))

private theorem buildTraceCheck_spec {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget d a w : ℕ} {st : DagState}
    (hIn : (st.buildTraceCheck d a w).1.InDag D) :
    let idx := (st.buildTraceCheck d a w).2
    (1 ≤ d → HitSearch D K idx ((a + d) + ((a + (w + w)) + 1)) d) ∧
      OutPreBound D K idx 1 ∧ ArgPrevOk D K budget idx (49 * d + 80) := by
  dsimp only [DagState.buildTraceCheck] at hIn ⊢
  set k := a + d; set r := (a + (w + w)) + 1; set inp := arity d * (k + r)
  rcases hr1 : st.buildBitonicSort (Fin.castAdd r : Fin k → Fin (k + r)) d with ⟨s1, srt⟩
  rcases hr2 : s1.push (.wire inp (2 ^ d * r) (payloadPinExpr k r)) with ⟨s2, pin⟩
  rcases hr3 : s2.push (.comp inp pin srt) with ⟨s3, mid⟩
  rcases hr4 : s3.push (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code) with ⟨s4, op⟩
  rcases hr5 : s4.push (.leaf (2 ^ d * r)
    (Formula.const (n := 2 ^ d * r) true).toCircuit.code) with ⟨s5, unit⟩
  rcases hr6 : s5.push (.balanced (2 ^ d * r) op unit (2 ^ d) (.adjacentRow (2 ^ d) a w)) with
    ⟨s6, adj⟩
  rcases hr7 : s6.push (.comp inp adj mid) with ⟨s7, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7] at hIn ⊢
  obtain ⟨hIn1, h2x, h3x, h4x, -, h6x, h7x⟩ := dag_pushes hIn [hr2, hr3, hr4, hr5, hr6, hr7]
  have hBS := buildBitonicSort_spec hD hB hK (budget := budget) (by rw [hr1]; exact hIn1)
  rw [hr1] at hBS
  have hPrePin : OutPreBound D K pin 1 := outPreBound_of_bij_wire h2x (payloadPinExpr_inj d k r)
  have hPreMid : OutPreBound D K mid 1 := by simpa using outPreBound_comp hD h3x hBS.2.1 hPrePin
  have hOpOut : K.outputCount op = 1 := by
    rw [(hK op).2.1, hD.code_eq h4x]; simp [DagNode.eval, Circuit.code_oneGate]
  have hAdjOut : K.outputCount adj = 1 := by
    rw [(hK adj).2.1, hD.code_eq h6x, DagNode.eval, List.range_eq_range',
      ← dagBalancedRange,
      ← dagBalOutputs_eq (h := Nat.two_pow_pos d)]
    unfold dagBalOutputs
    split_ifs
    · simp [DagCodeFamilySums.memberOutputSum, AugFamily.outputSum]
    · rw [← (hK op).2.1, hOpOut]
  have hPreAdj : OutPreBound D K adj 1 :=
    outPreBound_balanced_pos h6x (Nat.two_pow_pos d) hOpOut hAdjOut
  have hPreIdx : OutPreBound D K idx 1 := by simpa using outPreBound_comp hD h7x hPreMid hPreAdj
  have hArgPin : ArgPrevOk D K budget pin 1 := argPrevOk_wire h2x
  have hArgMid : ArgPrevOk D K budget mid (5 + max 1 (25 * d)) :=
    (argPrevOk_comp_outPre hD hB hK h3x hBS.2.1 hBS.2.2 hArgPin hArgPin.toInput).mono (by omega)
  have hArgOp : ArgPrevOk D K budget op 1 := argPrevOk_leaf h4x
  have hInAdj : ∀ wire < 2 ^ d * r,
      (DagCodeFamilyPrev.inputMembers (AugFamily.adjacentRow (2 ^ d) a w)
        (2 ^ d * r) (2 ^ d) wire).length ≤ 2 := fun wire _ => by
    simp [DagCodeFamilyPrev.inputMembers, AugFamily.inputMembers, r]
  have hMemOut : ∀ t, (DagCodeFamily.member (AugFamily.adjacentRow (2 ^ d) a w) t).2.length = 1 :=
    fun t => by simp [DagCodeFamily.member, AugFamily.memberCode]
  have hArgAdj : ArgPrevOk D K budget adj (24 * d + 73) := by
    have h := argPrevOk_balanced_one hD h6x (Nat.two_pow_pos d) hOpOut hMemOut hInAdj hArgOp
    have hbound : 1 + max 1 (3 * 2) * (dagBalFuel (2 ^ d) + 1) * (2 * 1 + 2) ≤ 24 * d + 73 := by
      simp [dagBalFuel]
      omega
    exact h.mono hbound
  have hArgIdx : ArgPrevOk D K budget idx (49 * d + 80) :=
    (argPrevOk_comp_outPre hD hB hK h7x hPreMid hArgMid hArgAdj hArgAdj.toInput).mono (by omega)
  refine ⟨?_, hPreIdx, hArgIdx⟩
  intro hd
  exact ((hBS.1 hd).comp_right hD h3x).comp_right hD h7x

theorem buildTraceCheck_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget d a w : ℕ} {st : DagState}
    (hIn : (st.buildTraceCheck d a w).1.InDag D) :
    let idx := (st.buildTraceCheck d a w).2
    OutPreBound D K idx 1 ∧ ArgPrevOk D K budget idx (49 * d + 80) := by
  exact (buildTraceCheck_spec hD hB hK (budget := budget) hIn).2

theorem buildTraceCheck_allGates {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {d a w : ℕ} {st : DagState} (hd : 1 ≤ d)
    (hIn : (st.buildTraceCheck d a w).1.InDag D) :
    AllGatesTrue D (st.buildTraceCheck d a w).2 := by
  exact ((buildTraceCheck_spec hD hB hK (budget := 0) hIn).1 hd).gates

theorem buildTraceCheck_argPrevPred {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {d a w : ℕ} {st : DagState} (hd : 1 ≤ d)
    (hIn : (st.buildTraceCheck d a w).1.InDag D) :
    let idx := (st.buildTraceCheck d a w).2
    let R := (a + d) + ((a + (w + w)) + 1)
    ∀ fl bg stps tgt lo hi lim qHitLo qHitHi, idx < fl → fl ≤ D.nodes.length →
      qHitLo < qHitHi → qHitHi ≤ 2 ^ (d - 1) →
      (∀ q, qHitLo ≤ q → q < qHitHi →
        ∃ u, 2 * q * R ≤ u ∧ u < (2 * q + 2) * R ∧ lo ≤ u ∧ u < hi ∧
          D.evalPred K D.nodes.length stps tgt u = true) →
      max 1 (max (leafOverlapCount R lo hi 0 qHitLo)
        (leafOverlapCount R lo hi qHitHi (2 ^ (d - 1)))) ≤ bg →
      D.argPrevPredDesc K D.allGates D.nodes.length fl bg idx stps tgt lo hi lim ≠ .unknown := by
  exact ((buildTraceCheck_spec hD hB hK (budget := 0) hIn).1 hd).complete (by omega)

end Cslib.WordRAM.RegisterTrace.Compiler
