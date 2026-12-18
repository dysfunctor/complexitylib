/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Kruskal
public import CslibFrontier.Computability.WordRAM.Realization.RecordOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Indexed Edge Layouts, Initialization, and Emission on the Word RAM

Defines `IndexedEdge` (`IndexedEdge.toWeighted`), the stride-4 memory layout predicate
`HoldsIndexedEdges` (paired with `Kruskal.HoldsEdges` for stride-3 raw edge arrays), shared
argument bundles (`GraphSlice`, `SelectedEdgesArgs`), and linear-time edge initialization and
materialization routines (`initIndexedEdges`, `emitMSFEdges`, `emitIndexedEdgesFromIdxs`) built on
`Memory.FramedTriple`, `Memory.allocBlockDirty`, `LoopFrame`, and `word_enc_structure`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.IndexedEdge`, `IndexedEdge.toWeighted`:
  weighted edge on `Fin n` tagged with its original input edge identifier `id`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.HoldsIndexedEdges`: word-RAM memory layout
  predicate for stride-4 indexed edge arrays.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.GraphSlice`, `SelectedEdgesArgs`,
  `CopyIndexedEdgeArgs`: faithful argument structures encoded via `word_enc_structure`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.copyIndexedEdge`: copies one stride-4
  `IndexedEdge` record via `Memory.copy`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.initIndexedEdges`: initializes a stride-4
  `IndexedEdge` array from raw stride-3 `Kruskal.encode` input in `O(m)` time.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.emitMSFEdges`: materializes a length-prefixed
  `Kruskal.encodeEdges` output array from selected original edge indices in `O(k)` time.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.emitIndexedEdgesFromIdxs`: materializes a
  stride-4 `IndexedEdge` array from selected edge indices in `O(k)` time.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_copyIndexedEdge`,
  `copyIndexedEdge_spec`
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_initIndexedEdges`,
  `initIndexedEdges_spec`
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_emitMSFEdges`,
  `emitMSFEdges_spec`
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_emitIndexedEdgesFromIdxs`,
  `emitIndexedEdgesFromIdxs_spec`
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.Kruskal

/-! ## Edge Records, Layouts, and Shared Argument Structures -/

/-- Weighted graph edge on `Fin n` tagged with its original input edge identifier `id`. -/
@[ext] structure IndexedEdge (n : ℕ) where
  /-- First endpoint vertex. -/
  u : Fin n
  /-- Second endpoint vertex. -/
  v : Fin n
  /-- Edge weight. -/
  weight : ℕ
  /-- Original input edge identifier preserved across contractions. -/
  id : ℕ
  deriving DecidableEq

/-- Forget the edge identifier to obtain a `WeightedEdge n ℕ`. -/
@[expose] def IndexedEdge.toWeighted {n : ℕ} (e : IndexedEdge n) : WeightedEdge n ℕ :=
  ⟨e.u, e.v, e.weight⟩

/-- First endpoint projection of `IndexedEdge.toWeighted`. -/
@[simp] theorem IndexedEdge.toWeighted_u {n : ℕ} (e : IndexedEdge n) :
    e.toWeighted.u = e.u := rfl

/-- Second endpoint projection of `IndexedEdge.toWeighted`. -/
@[simp] theorem IndexedEdge.toWeighted_v {n : ℕ} (e : IndexedEdge n) :
    e.toWeighted.v = e.v := rfl

/-- Weight projection of `IndexedEdge.toWeighted`. -/
@[simp] theorem IndexedEdge.toWeighted_weight {n : ℕ} (e : IndexedEdge n) :
    e.toWeighted.weight = e.weight := rfl

attribute [scoped grind =] IndexedEdge.toWeighted_u IndexedEdge.toWeighted_v

/-- Memory `mem` stores `es` in stride-4 `(u, v, weight, id)` layout starting at `base`. -/
abbrev HoldsIndexedEdges {n : ℕ} (base : ℕ) (es : List (IndexedEdge n)) (mem : ℕ → ℕ) : Prop :=
  ∀ i (hi : i < es.length),
    mem (base + 4 * i) = es[i].u.val ∧
    mem (base + 4 * i + 1) = es[i].v.val ∧
    mem (base + 4 * i + 2) = es[i].weight ∧
    mem (base + 4 * i + 3) = es[i].id

/-- Framing lemma for `HoldsIndexedEdges`. -/
theorem HoldsIndexedEdges.congr {n : ℕ} {base : ℕ} {es : List (IndexedEdge n)}
    {m₁ m₂ : ℕ → ℕ}
    (heq : ∀ a, base ≤ a → a < base + 4 * es.length → m₂ a = m₁ a)
    (h : HoldsIndexedEdges base es m₁) : HoldsIndexedEdges base es m₂ := fun i hi => by
  rcases h i hi with ⟨hu, hv, hw, hid⟩
  exact ⟨(heq _ (by omega) (by omega)).trans hu, (heq _ (by omega) (by omega)).trans hv,
    (heq _ (by omega) (by omega)).trans hw, (heq _ (by omega) (by omega)).trans hid⟩

/-- Both endpoints of every edge stored in a stride-4 `HoldsIndexedEdges` array are `< n`. -/
theorem HoldsIndexedEdges.endpoints_lt {n base : ℕ} {es : List (IndexedEdge n)}
    {mem : ℕ → ℕ} (h : HoldsIndexedEdges base es mem) :
    ∀ j < es.length, mem (base + 4 * j) < n ∧ mem (base + 4 * j + 1) < n := fun j hj => by
  obtain ⟨hu, hv, _, _⟩ := h j hj
  exact ⟨hu ▸ (es[j]'hj).u.isLt, hv ▸ (es[j]'hj).v.isLt⟩

/-- Appends two contiguous stride-4 `HoldsIndexedEdges` regions. -/
theorem holdsIndexedEdges_append {n : ℕ} {base : ℕ} {xs ys : List (IndexedEdge n)}
    {mem : ℕ → ℕ} (hx : HoldsIndexedEdges base xs mem)
    (hy : HoldsIndexedEdges (base + 4 * xs.length) ys mem) :
    HoldsIndexedEdges base (xs ++ ys) mem := fun i hi => by
  by_cases hlt : i < xs.length
  · simpa only [List.getElem_append_left hlt] using hx i hlt
  · have hlt2 : i - xs.length < ys.length := by rw [List.length_append] at hi; omega
    simpa only [List.getElem_append_right (Nat.le_of_not_lt hlt),
      show base + 4 * xs.length + 4 * (i - xs.length) = base + 4 * i by omega] using
      hy (i - xs.length) hlt2

/-- Appends a single `IndexedEdge` stored at `base + 4 * xs.length` to `HoldsIndexedEdges`. -/
theorem HoldsIndexedEdges.append_singleton {n base : ℕ} {xs : List (IndexedEdge n)}
    {e : IndexedEdge n} {mem : ℕ → ℕ} (hx : HoldsIndexedEdges base xs mem)
    (hu : mem (base + 4 * xs.length) = e.u.val)
    (hv : mem (base + 4 * xs.length + 1) = e.v.val)
    (hw : mem (base + 4 * xs.length + 2) = e.weight)
    (hid : mem (base + 4 * xs.length + 3) = e.id) :
    HoldsIndexedEdges base (xs ++ [e]) mem :=
  holdsIndexedEdges_append hx fun i hi => by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton] using ⟨hu, hv, hw, hid⟩

/-- Reconstructs a length-`m` list of `IndexedEdge n` values satisfying `HoldsIndexedEdges` from
pointwise endpoint bounds `< n` in raw memory `mem`. -/
theorem exists_indexedEdges_of_mem_lt {n base m : ℕ} {mem : ℕ → ℕ}
    (h : ∀ j < m, mem (base + 4 * j) < n ∧ mem (base + 4 * j + 1) < n) :
    ∃ es : List (IndexedEdge n), es.length = m ∧ HoldsIndexedEdges base es mem := by
  refine ⟨List.ofFn fun k : Fin m =>
    ⟨⟨mem (base + 4 * k.val), (h k.val k.isLt).1⟩,
     ⟨mem (base + 4 * k.val + 1), (h k.val k.isLt).2⟩,
     mem (base + 4 * k.val + 2), mem (base + 4 * k.val + 3)⟩, by simp, fun i hi => by
    simp only [List.getElem_ofFn]; trivial⟩

/-- Builds `HoldsIndexedEdges dstBase (idxs.map fun i => es[i.val]) m₂` from a stride-4
word-by-word copy out of `HoldsIndexedEdges srcBase es m₁`. -/
theorem HoldsIndexedEdges.map_getElem_of_copy {n srcBase dstBase : ℕ}
    {es : List (IndexedEdge n)} {idxs : List (Fin es.length)} {m₁ m₂ : ℕ → ℕ}
    (hin : HoldsIndexedEdges srcBase es m₁)
    (hcopy : ∀ j (hj : j < idxs.length), ∀ q < 4,
      m₂ (dstBase + 4 * j + q) = m₁ (srcBase + 4 * idxs[j].val + q)) :
    HoldsIndexedEdges dstBase (idxs.map fun i => es[i.val]) m₂ := fun j hj => by
  have hj' : j < idxs.length := by simpa only [List.length_map] using hj
  obtain ⟨hu, hv, hw, hid⟩ := hin idxs[j].val idxs[j].isLt
  simp only [List.getElem_map]
  exact ⟨(hcopy j hj' 0 (by decide)).trans hu, (hcopy j hj' 1 (by decide)).trans hv,
    (hcopy j hj' 2 (by decide)).trans hw, (hcopy j hj' 3 (by decide)).trans hid⟩

/-- Preserves `HoldsIndexedEdges base es` across any `Memory.FramedTriple` whose modified set `S`
is disjoint from `[base, base + 4 * es.length)` below `s.frontier`. -/
theorem holdsIndexedEdges_frame_mem {α : Type} {w c n base : ℕ} {S : Set ℕ}
    {s : Memory.State} {p : Memory.Prog α} {es : List (IndexedEdge n)}
    {Q : α → Memory.State → Prop}
    (h : Memory.FramedTriple w s p c S Q) (hes : HoldsIndexedEdges base es s.mem)
    (hdisj : Disjoint S (Set.Ico base (base + 4 * es.length)))
    (halloc : base + 4 * es.length ≤ s.frontier) :
    Memory.FramedTriple w s p c S fun a s' => Q a s' ∧ HoldsIndexedEdges base es s'.mem :=
  h.frame_mem hes (fun _ _ hEq hm => HoldsIndexedEdges.congr (fun a ha1 ha2 =>
    (hEq a (Set.mem_Ico.mpr ⟨ha1, ha2⟩)).symm) hm)
    hdisj (fun _ ha => by simp only [Set.mem_Ico] at ha; omega)

/-- Preserves `HoldsIndexedEdges base es` across a `Memory.Modifies (Set.Ico lo hi)` when
`base + 4 * es.length ≤ lo` and `base + 4 * es.length ≤ s.frontier`. -/
theorem HoldsIndexedEdges.of_modifies_Ico {n base lo hi : ℕ} {es : List (IndexedEdge n)}
    {s s' : Memory.State} (h : HoldsIndexedEdges base es s.mem)
    (hmod : Memory.Modifies (Set.Ico lo hi) s s')
    (hlt : base + 4 * es.length ≤ lo) (hfr : base + 4 * es.length ≤ s.frontier) :
    HoldsIndexedEdges base es s'.mem :=
  h.congr fun _ _ _ => hmod.mem_eq_of_not_mem (by omega) (by region_omega)

/-- Arguments for copying one stride-4 `IndexedEdge` record from `srcBase + 4 * srcIdx` to
`dstBase + 4 * dstIdx`. -/
structure CopyIndexedEdgeArgs where
  /-- Base address of the source `IndexedEdge` array. -/
  srcBase : ℕ
  /-- Base address of the destination `IndexedEdge` array. -/
  dstBase : ℕ
  /-- Source edge ordinal inside `srcBase`. -/
  srcIdx : ℕ
  /-- Destination edge ordinal inside `dstBase`. -/
  dstIdx : ℕ

/-- Four-word encoding of `CopyIndexedEdgeArgs` as `(srcBase, dstBase, srcIdx, dstIdx)`. -/
word_enc_structure encCopyIndexedEdgeArgs : CopyIndexedEdgeArgs where
  srcBase : wordWords,
  dstBase : wordWords,
  srcIdx : wordWords,
  dstIdx : wordWords

instance : WordEncoding CopyIndexedEdgeArgs := ⟨4, encCopyIndexedEdgeArgs⟩

/-- Copy one stride-4 `IndexedEdge` from `a.srcBase + 4 * a.srcIdx` to
`a.dstBase + 4 * a.dstIdx` via `Memory.copy`. -/
def copyIndexedEdge (a : CopyIndexedEdgeArgs) : Memory.Prog Unit :=
  Memory.copy (a.srcBase + 4 * a.srcIdx) (a.dstBase + 4 * a.dstIdx) 4

/-- Uniform `Realizes .exact` certificate for `copyIndexedEdge` with `work = 0`. -/
theorem realizes_copyIndexedEdge : Realizes .exact copyIndexedEdge
    encCopyIndexedEdgeArgs WordEncoding.encode
    (fun w a s => Fits w 16 ∧ a.srcBase + 4 * a.srcIdx + 4 ≤ s.frontier ∧
      a.dstBase + 4 * a.dstIdx + 4 ≤ s.frontier)
    (fun _ _ => 0) := by
  unfold copyIndexedEdge
  realize [realizes_copy]
  all_goals
    rcases h with ⟨h16, hsrc, hdst⟩
    first | exact hsrc | exact hdst | fits

/-- Framed specification of `copyIndexedEdge`: copies one stride-4 edge from
`srcBase + 4 * srcIdx` to `dstBase + 4 * dstIdx` in at most `8` memory operations,
modifying only `[dstBase + 4 * dstIdx, dstBase + 4 * dstIdx + 4)`. -/
theorem copyIndexedEdge_spec {w srcBase dstBase srcIdx dstIdx : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hsrc : srcBase + 4 * srcIdx + 4 ≤ s.frontier)
    (hdst : dstBase + 4 * dstIdx + 4 ≤ s.frontier)
    (hdisj : srcBase + 4 * srcIdx + 4 ≤ dstBase + 4 * dstIdx ∨
      dstBase + 4 * dstIdx + 4 ≤ srcBase + 4 * srcIdx) :
    Memory.FramedTriple w s (copyIndexedEdge ⟨srcBase, dstBase, srcIdx, dstIdx⟩) 8
      (Set.Ico (dstBase + 4 * dstIdx) (dstBase + 4 * dstIdx + 4)) fun _ s' =>
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        ∀ q < 4, s'.mem (dstBase + 4 * dstIdx + q) = s.mem (srcBase + 4 * srcIdx + q) := by
  have hcopy := (Memory.FramedTriple.copy hdisj hsrc hdst (fun _ _ => hwf.mem_fits _)
    (Q := fun _ t => t.frontier = s.frontier ∧
      ∀ q < 4, t.mem (dstBase + 4 * dstIdx + q) = s.mem (srcBase + 4 * srcIdx + q))
    ⟨rfl, fun q hq => ArrayCopy.copyPrefix_read hq⟩).wellFormed hwf
  exact hcopy.mono (by decide) fun _ _ ⟨⟨hfr, hmem⟩, hwf'⟩ => ⟨hfr, hwf', hmem⟩

/-- Reference to a stride-4 `IndexedEdge` array of `numEdges` edges on `Fin numVertices`
vertices stored at `edgeBase`. -/
structure GraphSlice where
  /-- Number of vertices `n`. -/
  numVertices : ℕ
  /-- Number of edges `m`. -/
  numEdges : ℕ
  /-- Base address of the stride-4 `IndexedEdge` array. -/
  edgeBase : ℕ

/-- Faithful three-word encoding of `GraphSlice` as `[numVertices, numEdges, edgeBase]`. -/
word_enc_structure encGraphSlice : GraphSlice where
  numVertices : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords

instance : WordEncoding GraphSlice := ⟨3, encGraphSlice⟩

/-- Arguments for index-based edge emission: `count` edge indices at `selBase` referencing an
edge array at `srcBase`. -/
structure SelectedEdgesArgs where
  /-- Base address of the source edge array (stride-3 raw or stride-4 indexed). -/
  srcBase : ℕ
  /-- Base address of the `count` selected edge indices. -/
  selBase : ℕ
  /-- Number of selected edges to emit. -/
  count : ℕ

/-- Faithful three-word encoding of `SelectedEdgesArgs` as `[srcBase, selBase, count]`. -/
word_enc_structure encSelectedEdgesArgs : SelectedEdgesArgs where
  srcBase : wordWords,
  selBase : wordWords,
  count : wordWords

instance : WordEncoding SelectedEdgesArgs := ⟨3, encSelectedEdgesArgs⟩

/-! ## `initIndexedEdges`: Raw Stride-3 Input to Indexed Stride-4 Array -/

private structure InitEdgeEnv where
  inBase : ℕ
  outBase : ℕ

private word_enc_structure encInitEdgeEnv : InitEdgeEnv where
  inBase : wordWords,
  outBase : wordWords

private instance : WordEncoding InitEdgeEnv := ⟨2, encInitEdgeEnv⟩

private def initIndexedEdgesBody (x : InitEdgeEnv × ℕ) : Memory.Prog Unit := do
  let (env, idx) := x
  let u ← Memory.read (env.inBase + 3 * idx)
  let v ← Memory.read (env.inBase + 3 * idx + 1)
  let wt ← Memory.read (env.inBase + 3 * idx + 2)
  Memory.write (env.outBase + 4 * idx) u
  Memory.write (env.outBase + 4 * idx + 1) v
  Memory.write (env.outBase + 4 * idx + 2) wt
  Memory.write (env.outBase + 4 * idx + 3) idx

private theorem realizes_initIndexedEdgesLoop : Realizes .exact
    (fun (env, n) => forRangeProg initIndexedEdgesBody env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      unfold initIndexedEdgesBody
      realize with hv
      all_goals
        have hfront := hmem.frontier_fits
        dsimp only [StateTransitionSpec.clientHistory] at hv
        simp_all only [StateTransitionSpec.runClient_lift_bind',
          StateTransitionSpec.runClient_lift, StateTransitionSpec.validHistory_cons,
          StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read,
          Memory.step_write, Memory.valid]
      all_goals fits)
    (fun ⟨_, _⟩ _ => by rw [initIndexedEdgesBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ h16 _ _ _ => h16

/-- Copy `count` raw stride-3 edges starting at `inBase` into a newly allocated stride-4
`IndexedEdge` array (`(u, v, weight, idx)`), returning its base address. -/
def initIndexedEdges (inBase count : ℕ) : Memory.Prog ℕ := do
  let out ← Memory.allocBlockDirty (4 * count)
  forRangeProg initIndexedEdgesBody ⟨inBase, out.base⟩ count
  pure out.base

private theorem initIndexedEdges_word_spec {w inBase count : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hin_lt : inBase + 3 * count ≤ s.frontier)
    (hfit : Fits w (s.frontier + 4 * count)) :
    Memory.FramedTriple w s (initIndexedEdges inBase count) (8 * count + 1) ∅ fun outBase s' =>
      outBase = s.frontier ∧
      s'.frontier = s.frontier + 4 * count ∧
      Memory.WellFormed w s' ∧
      ∀ i < count,
        s'.mem (outBase + 4 * i) = s.mem (inBase + 3 * i) ∧
        s'.mem (outBase + 4 * i + 1) = s.mem (inBase + 3 * i + 1) ∧
        s'.mem (outBase + 4 * i + 2) = s.mem (inBase + 3 * i + 2) ∧
        s'.mem (outBase + 4 * i + 3) = i := by
  let S : Set ℕ := Set.Ico s.frontier (s.frontier + 4 * count)
  have hit := forRangeProg_framed_triple (w := w)
    (s := ⟨s.mem, s.frontier + 4 * count⟩) (body := initIndexedEdgesBody)
    (env := ⟨inBase, s.frontier⟩) (c := 7) (n := count) (S := S)
    (fun k t => (t.frontier = s.frontier + 4 * count ∧
      ∀ i < k,
        t.mem (s.frontier + 4 * i) = s.mem (inBase + 3 * i) ∧
        t.mem (s.frontier + 4 * i + 1) = s.mem (inBase + 3 * i + 1) ∧
        t.mem (s.frontier + 4 * i + 2) = s.mem (inBase + 3 * i + 2) ∧
        t.mem (s.frontier + 4 * i + 3) = i) ∧ Memory.WellFormed w t)
    ⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨hfit, hwf.mem_fits⟩⟩
    (fun k hk t ⟨⟨htfr, hpref⟩, hwt⟩ ⟨_, hframe⟩ => by
      have hm : ∀ a < s.frontier, t.mem a = s.mem a :=
        fun a ha => hframe a (by dsimp only; omega) (by region_omega)
      refine Memory.FramedTriple.wellFormed hwt ?_
      unfold initIndexedEdgesBody
      framed_walk
      all_goals try exact hwt.mem_fits _
      refine ⟨htfr, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst i
        refine ⟨?_, ?_, ?_, ?_⟩ <;> update_simp <;> exact hm _ (by omega)
      · have hp := hpref i (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (update_simp; simp [hp]))
    fun _ h _ => h
  exact ((Memory.FramedTriple.allocBlockDirty_bind hfit (hit.call (c₂ := 0) subset_rfl
    fun _ _ ⟨⟨hfr, hvals⟩, hw⟩ _ => Memory.FramedTriple.pure ⟨rfl, hfr, hw, hvals⟩))
    |>.frame_empty_of_ge_frontier (S := S) fun _ ha => (Set.mem_Ico.mp ha).1).mono
    (by omega) fun _ _ h => h

/-- Uniform `Realizes .exact` certificate for `initIndexedEdges` with `work = 0`. -/
theorem realizes_initIndexedEdges :
    Realizes .exact (fun d : ℕ × ℕ => initIndexedEdges d.1 d.2)
      WordEncoding.encode WordEncoding.encode
      (fun w d s => Fits w 16 ∧ d.1 + 3 * d.2 ≤ s.frontier ∧ Fits w (s.frontier + 4 * d.2))
      (fun _ _ => 0) := by
  unfold initIndexedEdges
  realize [realizes_allocBlockDirty, realizes_initIndexedEdgesLoop]
  · fits [h.2.2]
  · exact h.1

/-- Framed specification for `initIndexedEdges`: copies `es` from stride-3 `inBase` into a fresh
stride-4 `IndexedEdge` array at `outBase = s.frontier` tagged with edge identifiers
`0 .. es.length - 1`, leaving all cells below `s.frontier` untouched, in at most `8 * es.length + 1`
memory operations. -/
theorem initIndexedEdges_spec {w n inBase : ℕ} {es : List (WeightedEdge n ℕ)} {s : Memory.State}
    (_h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsEdges inBase es s.mem)
    (hin_lt : inBase + 3 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + 4 * es.length)) :
    Memory.FramedTriple w s (initIndexedEdges inBase es.length) (8 * es.length + 1) ∅
      fun outBase s' =>
        outBase = s.frontier ∧
        s'.frontier = s.frontier + 4 * es.length ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges outBase (es.mapIdx fun i e => ⟨e.u, e.v, e.weight, i⟩) s'.mem := by
  refine (initIndexedEdges_word_spec hwf hin_lt hfit).mono le_rfl
    fun outBase s' ⟨hout, hfr, hwf', hvals⟩ => ⟨hout, hfr, hwf', fun i hi => ?_⟩
  have hi_len : i < es.length := by simpa using hi
  obtain ⟨hu, hv, hw⟩ := hin i hi_len
  obtain ⟨h0, h1, h2, h3⟩ := hvals i hi_len
  simp only [List.getElem_mapIdx]
  exact ⟨h0.trans hu, h1.trans hv, h2.trans hw, h3⟩

/-! ## `emitMSFEdges` and `emitIndexedEdgesFromIdxs`: Index-Based Edge Emission -/

private structure EmitEdgeEnv where
  srcBase : ℕ
  selBase : ℕ
  outBase : ℕ

private word_enc_structure encEmitEdgeEnv : EmitEdgeEnv where
  srcBase : wordWords,
  selBase : wordWords,
  outBase : wordWords

private instance : WordEncoding EmitEdgeEnv := ⟨3, encEmitEdgeEnv⟩

private def emitEdgeBody (copyId : Bool) (x : EmitEdgeEnv × ℕ) : Memory.Prog Unit := do
  let (env, j) := x
  let idx ← Memory.read (env.selBase + j)
  match copyId with
  | true =>
    let u ← Memory.read (env.srcBase + 4 * idx)
    let v ← Memory.read (env.srcBase + 4 * idx + 1)
    let wt ← Memory.read (env.srcBase + 4 * idx + 2)
    let eid ← Memory.read (env.srcBase + 4 * idx + 3)
    Memory.write (env.outBase + 4 * j) u
    Memory.write (env.outBase + 4 * j + 1) v
    Memory.write (env.outBase + 4 * j + 2) wt
    Memory.write (env.outBase + 4 * j + 3) eid
  | false =>
    let u ← Memory.read (env.srcBase + 3 * idx)
    let v ← Memory.read (env.srcBase + 3 * idx + 1)
    let wt ← Memory.read (env.srcBase + 3 * idx + 2)
    Memory.write (env.outBase + 1 + 3 * j) u
    Memory.write (env.outBase + 1 + 3 * j + 1) v
    Memory.write (env.outBase + 1 + 3 * j + 2) wt

private theorem realizes_emitEdgeLoop (copyId : Bool) : Realizes .exact
    (fun (env, n) => forRangeProg (emitEdgeBody copyId) env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      cases copyId <;>
      · unfold emitEdgeBody
        dsimp only
        realize with hv
        all_goals
          have hfront := hmem.frontier_fits
          dsimp only [StateTransitionSpec.clientHistory] at hv
          simp_all only [StateTransitionSpec.runClient_lift_bind',
            StateTransitionSpec.runClient_lift, StateTransitionSpec.validHistory_cons,
            StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read,
            Memory.step_write, Memory.valid]
        all_goals fits)
    (fun ⟨_, _⟩ _ => by rw [emitEdgeBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ h16 _ _ _ => h16

private abbrev emitDstOff (b : Bool) : ℕ := cond b 0 1

private abbrev emitStride (b : Bool) : ℕ := cond b 4 3

private abbrev emitStepCost (b : Bool) : ℕ := cond b 9 7

private theorem emitEdgeBody_forRange_framed (copyId : Bool) {w : ℕ}
    (srcBase selBase outBase count : ℕ) {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hdst_le : outBase + emitDstOff copyId + emitStride copyId * count ≤ s.frontier)
    (hsel_lt : selBase + count ≤ s.frontier)
    (hsel_disj : ∀ j < count, selBase + j ∉
      Set.Ico (outBase + emitDstOff copyId)
        (outBase + emitDstOff copyId + emitStride copyId * count))
    (hsrc_lt : ∀ j < count,
      srcBase + emitStride copyId * s.mem (selBase + j) + emitStride copyId ≤ s.frontier)
    (hsrc_disj : ∀ j < count, ∀ q < emitStride copyId,
      srcBase + emitStride copyId * s.mem (selBase + j) + q ∉
        Set.Ico (outBase + emitDstOff copyId)
          (outBase + emitDstOff copyId + emitStride copyId * count)) :
    let S := Set.Ico (outBase + emitDstOff copyId)
      (outBase + emitDstOff copyId + emitStride copyId * count)
    Memory.FramedTriple w s
      (forRangeProg (emitEdgeBody copyId) ⟨srcBase, selBase, outBase⟩ count)
      (emitStepCost copyId * count) S fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        ∀ j < count, ∀ q < emitStride copyId,
          s'.mem (outBase + emitDstOff copyId + emitStride copyId * j + q) =
            s.mem (srcBase + emitStride copyId * s.mem (selBase + j) + q) := by
  let S := Set.Ico (outBase + emitDstOff copyId)
    (outBase + emitDstOff copyId + emitStride copyId * count)
  refine forRangeProg_framed_triple (S := S) (c := emitStepCost copyId)
    (fun k t => (t.frontier = s.frontier ∧
      ∀ j < k, ∀ q < emitStride copyId,
        t.mem (outBase + emitDstOff copyId + emitStride copyId * j + q) =
          s.mem (srcBase + emitStride copyId * s.mem (selBase + j) + q)) ∧ Memory.WellFormed w t)
    ⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hwf⟩
    (fun k hk t ⟨⟨htfr, hpref⟩, hwt⟩ ⟨_, hframe⟩ => ?_) fun _ ⟨⟨h1, h2⟩, h3⟩ _ => ⟨h1, h3, h2⟩
  have hsel_eq : t.mem (selBase + k) = s.mem (selBase + k) :=
    hframe _ (by omega) (hsel_disj k hk)
  have hsrc_le := hsrc_lt k hk
  have hsrc_eq : ∀ q < emitStride copyId,
      t.mem (srcBase + emitStride copyId * s.mem (selBase + k) + q) =
        s.mem (srcBase + emitStride copyId * s.mem (selBase + k) + q) :=
    fun q hq => hframe _ (by omega) (hsrc_disj k hk q hq)
  refine Memory.FramedTriple.wellFormed hwt ?_
  cases copyId
  all_goals
    dsimp only [emitEdgeBody, emitDstOff, emitStride, emitStepCost, cond, S] at *
    framed_triple [hsel_eq]
    all_goals try exact hwt.mem_fits _
    refine ⟨htfr, fun j hj q hq => ?_⟩
    by_cases hjk : j = k
    · subst j
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
        first | omega | (have h := hsrc_eq _ (by omega); update_simp
                         simpa only [Nat.add_zero] using h)
    · update_simp; exact hpref j (by omega) q hq

/-- Materialize `d.count` selected raw edges (`d = { srcBase, selBase, count }`) from
stride-3 `d.srcBase` and indices at `d.selBase` into a length-prefixed `Kruskal.encodeEdges`
output array, returning its base address. -/
def emitMSFEdges (d : SelectedEdgesArgs) : Memory.Prog ℕ := do
  let out ← Memory.allocBlockDirty (3 * d.count + 1)
  Memory.write out.base (3 * d.count)
  forRangeProg (emitEdgeBody false) ⟨d.srcBase, d.selBase, out.base⟩ d.count
  pure out.base

private theorem emitMSFEdges_word_spec {w : ℕ} {d : SelectedEdgesArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hsel_lt : d.selBase + d.count ≤ s.frontier)
    (hfit : Fits w (s.frontier + (3 * d.count + 1)))
    (hsrc_lt : ∀ j < d.count, d.srcBase + 3 * s.mem (d.selBase + j) + 3 ≤ s.frontier) :
    Memory.FramedTriple w s (emitMSFEdges d) (8 * d.count + 4) ∅ fun outBase s' =>
      outBase = s.frontier ∧
      s'.frontier = s.frontier + (3 * d.count + 1) ∧
      Memory.WellFormed w s' ∧
      s'.mem outBase = 3 * d.count ∧
      ∀ j < d.count, ∀ q < 3,
        s'.mem (outBase + 1 + 3 * j + q) = s.mem (d.srcBase + 3 * s.mem (d.selBase + j) + q) := by
  let s₁ : Memory.State :=
    ⟨Function.update s.mem s.frontier (3 * d.count), s.frontier + (3 * d.count + 1)⟩
  have hwf₁ : Memory.WellFormed w s₁ :=
    (hwf.step (o := .allocDirty (3 * d.count + 1)) hfit).step
      (o := .write s.frontier (3 * d.count))
      ⟨by
        dsimp only [Memory.step]
        omega, by fits⟩
  have hs₁_lt : ∀ a < s.frontier, s₁.mem a = s.mem a := fun a ha => by update_simp [s₁]
  have hs₁_sel : ∀ j < d.count, s₁.mem (d.selBase + j) = s.mem (d.selBase + j) :=
    fun j hj => hs₁_lt _ (by omega)
  have hft_it := emitEdgeBody_forRange_framed false d.srcBase d.selBase s.frontier d.count
    hwf₁
    (by
      dsimp only [emitDstOff, emitStride, cond, s₁]
      omega)
    (by wram_omega)
    (fun j hj => by
      dsimp only [emitDstOff, emitStride, cond]
      region_omega)
    (fun j hj => by
      have := hsrc_lt j hj
      dsimp only [emitStride, cond]
      rw [hs₁_sel j hj]
      wram_omega)
    (fun j hj q hq => by
      have := hsrc_lt j hj
      dsimp only [emitDstOff, emitStride, cond] at hq ⊢
      rw [hs₁_sel j hj]
      region_omega)
  obtain ⟨_, t', _, _, hft_it, hm, hfr', hwt', hvals⟩ := hft_it.exists_eq
  dsimp only [emitDstOff, emitStride, emitStepCost, cond] at hft_it hm hvals
  apply Memory.FramedTriple.drop_fresh
  unfold emitMSFEdges
  framed_triple
  refine ⟨rfl, hfr', hwt', ?_, fun j hj q hq => ?_⟩
  · exact (hm.mem_eq_of_not_mem (by wram_omega) (by region_omega)).trans
      (Function.update_self _ _ _)
  · have := hsrc_lt j hj
    exact (hvals j hj q hq).trans (by
      rw [hs₁_sel j hj]
      exact hs₁_lt _ (by omega))

/-- Uniform `Realizes .exact` certificate for `emitMSFEdges` with `work = 0`. -/
theorem realizes_emitMSFEdges :
    Realizes .exact emitMSFEdges WordEncoding.encode WordEncoding.encode
      (fun w d s => Fits w 16 ∧ d.selBase + d.count ≤ s.frontier ∧
        Fits w (s.frontier + (3 * d.count + 1)) ∧
        ∀ j < d.count, d.srcBase + 3 * s.mem (d.selBase + j) + 3 ≤ s.frontier)
      (fun _ _ => 0) := by
  unfold emitMSFEdges
  realize [realizes_allocBlockDirty, realizes_emitEdgeLoop false]
  · fits [h.2.2.1]
  · fits [h.2.2.1]
  · exact h.1

/-- Framed specification for `emitMSFEdges`: materializes `selIds.map fun i => es[i.val]` as a
length-prefixed `Kruskal.encodeEdges` array at `outBase = s.frontier` leaving all cells below
`s.frontier` untouched, in at most `8 * selIds.length + 4` memory operations. -/
theorem emitMSFEdges_spec {w n : ℕ} {d : SelectedEdgesArgs}
    {es : List (WeightedEdge n ℕ)} {selIds : List (Fin es.length)} {s : Memory.State}
    (_h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsEdges d.srcBase es s.mem)
    (hin_lt : d.srcBase + 3 * es.length ≤ s.frontier)
    (hsel : ∀ j (hj : j < selIds.length), s.mem (d.selBase + j) = selIds[j].val)
    (hsel_lt : d.selBase + d.count ≤ s.frontier)
    (hcnt : d.count = selIds.length)
    (hfit : Fits w (s.frontier + (3 * d.count + 1))) :
    Memory.FramedTriple w s (emitMSFEdges d) (8 * d.count + 4) ∅
      fun outBase s' =>
        outBase = s.frontier ∧
        s'.frontier = s.frontier + (3 * d.count + 1) ∧
        Memory.WellFormed w s' ∧
        outputList s'.mem outBase = Kruskal.encodeEdges (selIds.map fun i => es[i.val]) := by
  have hsrc_lt : ∀ j < d.count, d.srcBase + 3 * s.mem (d.selBase + j) + 3 ≤ s.frontier :=
    fun j hj => by have := (selIds[j]'(hcnt ▸ hj)).isLt; rw [hsel j (hcnt ▸ hj)]; omega
  refine (emitMSFEdges_word_spec hwf hsel_lt hfit hsrc_lt).mono le_rfl
    fun outBase s' ⟨hout, hfr, hwf', hhdr, hvals⟩ => ⟨hout, hfr, hwf', ?_⟩
  rw [hout] at hhdr ⊢
  refine outputList_eq_iff.mpr
    ⟨by simp [hhdr, hcnt, length_encodeEdges], holdsList_of_holdsEdges fun j hj => ?_⟩
  have hj' : j < selIds.length := by simpa only [List.length_map] using hj
  obtain ⟨hu, hv, hw⟩ := hin selIds[j].val selIds[j].isLt
  have hq : ∀ q < 3,
      s'.mem (s.frontier + 1 + 3 * j + q) = s.mem (d.srcBase + 3 * selIds[j].val + q) :=
    fun q hq => by simpa only [hout, hsel j hj'] using hvals j (hcnt ▸ hj') q hq
  simpa only [List.getElem_map] using
    ⟨(hq 0 (by decide)).trans hu, (hq 1 (by decide)).trans hv, (hq 2 (by decide)).trans hw⟩

/-- Materialize `d.count` selected stride-4 `IndexedEdge` records (`d : SelectedEdgesArgs`)
from `d.srcBase` and indices at `d.selBase` into a fresh stride-4 `IndexedEdge` array, preserving
original edge identifiers and returning its base address. -/
def emitIndexedEdgesFromIdxs (d : SelectedEdgesArgs) : Memory.Prog ℕ := do
  let out ← Memory.allocBlockDirty (4 * d.count)
  forRangeProg (emitEdgeBody true) ⟨d.srcBase, d.selBase, out.base⟩ d.count
  pure out.base

private theorem emitIndexedEdgesFromIdxs_word_spec {w : ℕ} {d : SelectedEdgesArgs}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hsel_lt : d.selBase + d.count ≤ s.frontier)
    (hfit : Fits w (s.frontier + 4 * d.count))
    (hsrc_lt : ∀ j < d.count, d.srcBase + 4 * s.mem (d.selBase + j) + 4 ≤ s.frontier) :
    Memory.FramedTriple w s (emitIndexedEdgesFromIdxs d) (9 * d.count + 1) ∅ fun outBase s' =>
      outBase = s.frontier ∧
      s'.frontier = s.frontier + 4 * d.count ∧
      Memory.WellFormed w s' ∧
      ∀ j < d.count, ∀ q < 4,
        s'.mem (outBase + 4 * j + q) = s.mem (d.srcBase + 4 * s.mem (d.selBase + j) + q) := by
  have hft_it := emitEdgeBody_forRange_framed true d.srcBase d.selBase s.frontier d.count
    (s := ⟨s.mem, s.frontier + 4 * d.count⟩) ⟨hfit, hwf.mem_fits⟩
    (by dsimp only [emitDstOff, emitStride, cond]; omega) (by dsimp only; omega)
    (fun j hj => by dsimp only [emitDstOff, emitStride, cond]; region_omega)
    (fun j hj => by have := hsrc_lt j hj; dsimp only [emitStride, cond]; omega)
    (fun j hj q hq => by
      have := hsrc_lt j hj; dsimp only [emitDstOff, emitStride, cond] at hq ⊢; region_omega)
  obtain ⟨_, _, _, _, hft_it, _, hfr', hwt', hvals⟩ := hft_it.exists_eq
  dsimp only [emitDstOff, emitStride, emitStepCost, cond] at hft_it hvals
  rw [Nat.add_zero] at hft_it hvals
  apply Memory.FramedTriple.drop_fresh
  unfold emitIndexedEdgesFromIdxs
  framed_triple

/-- Uniform `Realizes .exact` certificate for `emitIndexedEdgesFromIdxs` with `work = 0`. -/
theorem realizes_emitIndexedEdgesFromIdxs :
    Realizes .exact emitIndexedEdgesFromIdxs WordEncoding.encode WordEncoding.encode
      (fun w d s => Fits w 16 ∧ d.selBase + d.count ≤ s.frontier ∧
        Fits w (s.frontier + 4 * d.count) ∧
        ∀ j < d.count, d.srcBase + 4 * s.mem (d.selBase + j) + 4 ≤ s.frontier)
      (fun _ _ => 0) := by
  unfold emitIndexedEdgesFromIdxs
  realize [realizes_allocBlockDirty, realizes_emitEdgeLoop true]
  · fits [h.2.2.1]
  · exact h.1

/-- Framed specification for `emitIndexedEdgesFromIdxs`: materializes `idxs.map fun i => es[i.val]`
into a fresh stride-4 `IndexedEdge` array at `outBase = s.frontier` leaving all cells below
`s.frontier` untouched, in at most `9 * idxs.length + 1` memory operations. -/
theorem emitIndexedEdgesFromIdxs_spec {w n : ℕ} {d : SelectedEdgesArgs}
    {es : List (IndexedEdge n)} {idxs : List (Fin es.length)} {s : Memory.State}
    (_h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges d.srcBase es s.mem)
    (hin_lt : d.srcBase + 4 * es.length ≤ s.frontier)
    (hsel : ∀ j (hj : j < idxs.length), s.mem (d.selBase + j) = idxs[j].val)
    (hsel_lt : d.selBase + d.count ≤ s.frontier)
    (hcnt : d.count = idxs.length)
    (hfit : Fits w (s.frontier + 4 * d.count)) :
    Memory.FramedTriple w s (emitIndexedEdgesFromIdxs d) (9 * d.count + 1) ∅
      fun outBase s' =>
        outBase = s.frontier ∧
        s'.frontier = s.frontier + 4 * d.count ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges outBase (idxs.map fun i => es[i.val]) s'.mem := by
  have hsrc_lt : ∀ j < d.count, d.srcBase + 4 * s.mem (d.selBase + j) + 4 ≤ s.frontier :=
    fun j hj => by have := (idxs[j]'(hcnt ▸ hj)).isLt; rw [hsel j (hcnt ▸ hj)]; omega
  refine (emitIndexedEdgesFromIdxs_word_spec hwf hsel_lt hfit hsrc_lt).mono le_rfl
    fun outBase s' ⟨hout, hfr, hwf', hvals⟩ => ⟨hout, hfr, hwf',
      hin.map_getElem_of_copy fun j hj q hq => by
        simpa only [hsel j hj] using hvals j (hcnt ▸ hj) q hq⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
