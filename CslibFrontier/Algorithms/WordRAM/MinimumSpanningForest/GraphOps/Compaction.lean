/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.IndexedEdges
public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Contraction.Threshold
public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Basic
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Word-RAM Edge Endpoint Contraction and Isolated-Vertex Compaction

Implements linear-time Word-RAM edge remapping (`contractEdgesProg`) and isolated-vertex
compaction (`compactVerticesProg`) over stride-4 `IndexedEdge` arrays, together with their
simplicity preservation, MSF lifting, and non-isolated vertex count theorems.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.ContractEdgesArgs`, `CompactResult`:
  Word-RAM argument and output structures encoded via `word_enc_structure`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.contractEdgesProg`: `O(m)` edge contraction
  along a vertex component label array `compBase`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.compactVerticesProg`: `O(m + n)` isolated-vertex
  compaction returning `CompactResult`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_contractEdgesProg`,
  `contractEdgesProg_spec`: correctness and linear cost of edge contraction.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_compactVerticesProg`,
  `compactVerticesProg_spec`, `compactVertices_isSimple`, `compactVertices_isMinSpanningForest`,
  `card_le_two_mul_of_noIsolated`: correctness, simplicity, MSF preservation, and non-isolated
  vertex count bound.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.Kruskal
open Cslib.Query.MinimumSpanningForest

/-! ## Public Argument and Result Structures -/

/-- Arguments for `contractEdgesProg`: edge slice `(numEdges, edgeBase)` and
vertex component array `compBase`. -/
structure ContractEdgesArgs where
  /-- Number of stride-4 edges `m` at `edgeBase`. -/
  numEdges : ℕ
  /-- Base address of the input stride-4 `IndexedEdge` array. -/
  edgeBase : ℕ
  /-- Base address of the vertex component label array. -/
  compBase : ℕ

/-- Faithful three-word encoding of `ContractEdgesArgs` as `[numEdges, edgeBase, compBase]`. -/
word_enc_structure encContractEdgesArgs : ContractEdgesArgs where
  numEdges : wordWords,
  edgeBase : wordWords,
  compBase : wordWords

instance : WordEncoding ContractEdgesArgs := ⟨3, encContractEdgesArgs⟩

/-- Output handles produced by `compactVerticesProg`. -/
structure CompactResult where
  /-- Base address of the compacted stride-4 `IndexedEdge` array. -/
  edgeBase : ℕ
  /-- Number of non-isolated vertices `nOut ≤ n`. -/
  numVertices : ℕ
  /-- Base address of the `n`-word table mapping active vertices `u` to compacted index `y`. -/
  liftBase : ℕ

/-- Faithful three-word encoding of `CompactResult` as `[edgeBase, numVertices, liftBase]`. -/
word_enc_structure encCompactResult : CompactResult where
  edgeBase : wordWords,
  numVertices : wordWords,
  liftBase : wordWords

instance : WordEncoding CompactResult := ⟨3, encCompactResult⟩

/-! ## `contractEdgesProg`: Edge Endpoint Contraction -/

private structure ContractCfg where
  edgeBase : ℕ
  compBase : ℕ
  outBase : ℕ

private word_enc_structure encContractCfg : ContractCfg where
  edgeBase : wordWords,
  compBase : wordWords,
  outBase : wordWords

private instance : WordEncoding ContractCfg := ⟨3, encContractCfg⟩

private def contractEdgeBody (x : ContractCfg × ℕ) : Memory.Prog Unit := do
  let cfg := Prod.fst x
  let k := Prod.snd x
  let u ← Memory.read (cfg.edgeBase + 4 * k)
  let v ← Memory.read (cfg.edgeBase + 4 * k + 1)
  let wt ← Memory.read (cfg.edgeBase + 4 * k + 2)
  let eid ← Memory.read (cfg.edgeBase + 4 * k + 3)
  let cu ← Memory.read (cfg.compBase + u)
  let cv ← Memory.read (cfg.compBase + v)
  Memory.write (cfg.outBase + 4 * k) cu
  Memory.write (cfg.outBase + 4 * k + 1) cv
  Memory.write (cfg.outBase + 4 * k + 2) wt
  Memory.write (cfg.outBase + 4 * k + 3) eid

private theorem realizes_contractEdgeLoop : Realizes .exact
    (fun (env, n) => forRangeProg contractEdgeBody env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      unfold contractEdgeBody
      realize with hv
      all_goals
        have hfront := hmem.frontier_fits
        dsimp only [StateTransitionSpec.clientHistory] at hv
        simp_all only [StateTransitionSpec.runClient_lift_bind',
          StateTransitionSpec.runClient_lift, StateTransitionSpec.validHistory_cons,
          StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read,
          Memory.step_write, Memory.valid]
      all_goals fits)
    (fun _ _ => by rw [contractEdgeBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ h16 _ _ _ => h16

/-- Remap `d.numEdges` stride-4 edges starting at `d.edgeBase` along vertex labels at
`d.compBase`, returning the base address of a newly allocated contracted stride-4 array. -/
def contractEdgesProg (d : ContractEdgesArgs) : Memory.Prog ℕ := do
  let outB ← Memory.allocBlockDirty (4 * d.numEdges)
  forRangeProg contractEdgeBody ⟨d.edgeBase, d.compBase, outB.base⟩ d.numEdges
  pure outB.base

private theorem contractEdges_loop_spec {w : ℕ} {d : ContractEdgesArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 4 * d.numEdges))
    (hbounds : ∀ j < d.numEdges,
      d.edgeBase + 4 * j + 3 < s.frontier ∧
      d.compBase + s.mem (d.edgeBase + 4 * j) < s.frontier ∧
      d.compBase + s.mem (d.edgeBase + 4 * j + 1) < s.frontier) :
    let outBase := s.frontier
    let fEnd := outBase + 4 * d.numEdges
    Memory.FramedTriple w ⟨s.mem, fEnd⟩
      (forRangeProg contractEdgeBody ⟨d.edgeBase, d.compBase, outBase⟩ d.numEdges)
      (10 * d.numEdges) (Set.Ico outBase fEnd) fun _ t =>
        t.frontier = fEnd ∧ Memory.WellFormed w t ∧
        (∀ a < outBase, t.mem a = s.mem a) ∧
        ∀ i < d.numEdges,
          t.mem (outBase + 4 * i) = s.mem (d.compBase + s.mem (d.edgeBase + 4 * i)) ∧
          t.mem (outBase + 4 * i + 1) = s.mem (d.compBase + s.mem (d.edgeBase + 4 * i + 1)) ∧
          t.mem (outBase + 4 * i + 2) = s.mem (d.edgeBase + 4 * i + 2) ∧
          t.mem (outBase + 4 * i + 3) = s.mem (d.edgeBase + 4 * i + 3) := by
  intro outBase fEnd
  exact forRangeProg_framed_triple (fun k t => (t.frontier = fEnd ∧ ∀ i < k,
      t.mem (outBase + 4 * i) = s.mem (d.compBase + s.mem (d.edgeBase + 4 * i)) ∧
      t.mem (outBase + 4 * i + 1) = s.mem (d.compBase + s.mem (d.edgeBase + 4 * i + 1)) ∧
      t.mem (outBase + 4 * i + 2) = s.mem (d.edgeBase + 4 * i + 2) ∧
      t.mem (outBase + 4 * i + 3) = s.mem (d.edgeBase + 4 * i + 3)) ∧ Memory.WellFormed w t)
    ⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hfit, hwf.mem_fits⟩
    (fun k hk t ⟨⟨htfr, hpref⟩, hwt⟩ ⟨_, hframe⟩ => by
      obtain ⟨hb1, hb2, hb3⟩ := hbounds k hk
      have hm : ∀ a < outBase, t.mem a = s.mem a := fun a ha =>
        hframe a (by region_omega) (by region_omega)
      have hu := hm (d.edgeBase + 4 * k) (by omega)
      have hv := hm (d.edgeBase + 4 * k + 1) (by omega)
      refine Memory.FramedTriple.wellFormed hwt ?_
      unfold contractEdgeBody
      framed_walk
      all_goals try exact hwt.mem_fits _
      refine ⟨htfr, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst i
        refine ⟨?_, ?_, ?_, ?_⟩ <;> update_simp
        · rw [hu, hm _ (by omega)]
        · rw [hv, hm _ (by omega)]
        all_goals exact hm _ (by omega)
      · obtain ⟨h1, h2, h3, h4⟩ := hpref i (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (update_simp; assumption))
    fun _ ⟨⟨hfr, hv⟩, hw⟩ ⟨_, hframe⟩ =>
      ⟨hfr, hw, fun a ha => hframe a (by region_omega) (by region_omega), hv⟩

private theorem contractEdgesProg_word_spec {w n n' : ℕ} {d : ContractEdgesArgs}
    {es : List (IndexedEdge n)} {compFn : Fin n → ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hm : d.numEdges = es.length) (hin : HoldsIndexedEdges d.edgeBase es s.mem)
    (hin_lt : d.edgeBase + 4 * es.length ≤ s.frontier)
    (hcomp : ∀ u : Fin n, s.mem (d.compBase + u.val) = compFn u)
    (hcomp_disj : d.compBase + n ≤ s.frontier)
    (hcomp_lt : ∀ e ∈ es, compFn e.u < n' ∧ compFn e.v < n')
    (hfit : Fits w (s.frontier + 4 * es.length)) :
    Memory.FramedTriple w s (contractEdgesProg d) (10 * es.length + 1) ∅ fun out s' =>
      out = s.frontier ∧ s'.frontier = s.frontier + 4 * es.length ∧ Memory.WellFormed w s' ∧
      ∃ esOut : List (IndexedEdge n'), esOut.length = es.length ∧
        HoldsIndexedEdges out esOut s'.mem ∧
        ∀ i (hi : i < es.length) (hi' : i < esOut.length),
          (esOut[i]'hi').u.val = compFn (es[i]'hi).u ∧
          (esOut[i]'hi').v.val = compFn (es[i]'hi).v ∧
          (esOut[i]'hi').weight = (es[i]'hi).weight ∧ (esOut[i]'hi').id = (es[i]'hi).id := by
  have hbounds : ∀ j < d.numEdges,
      d.edgeBase + 4 * j + 3 < s.frontier ∧
      d.compBase + s.mem (d.edgeBase + 4 * j) < s.frontier ∧
      d.compBase + s.mem (d.edgeBase + 4 * j + 1) < s.frontier := fun j hj => by
    obtain ⟨hu, hv, _, _⟩ := hin j (hm ▸ hj)
    have := (es[j]'(hm ▸ hj)).u.isLt
    have := (es[j]'(hm ▸ hj)).v.isLt
    exact ⟨by omega, by rw [hu]; omega, by rw [hv]; omega⟩
  have hft_it := contractEdges_loop_spec hwf (hm ▸ hfit) hbounds
  rw [hm] at hft_it
  obtain ⟨_, _, -, -, hft_it_eq, -, hfr, hwf', _, hvals⟩ := hft_it.exists_eq
  let esOut : List (IndexedEdge n') := List.ofFn fun i : Fin es.length =>
    ⟨⟨compFn (es[i.val]'i.isLt).u, (hcomp_lt _ (List.getElem_mem i.isLt)).1⟩,
     ⟨compFn (es[i.val]'i.isLt).v, (hcomp_lt _ (List.getElem_mem i.isLt)).2⟩,
     (es[i.val]'i.isLt).weight, (es[i.val]'i.isLt).id⟩
  apply Memory.FramedTriple.drop_fresh
  unfold contractEdgesProg
  framed_triple [hm]
  exact ⟨rfl, hfr, hwf', esOut, by simp [esOut], fun i hi => by
    have hi_len : i < es.length := by simpa [esOut] using hi
    obtain ⟨hu, hv, hw, hid⟩ := hin i hi_len
    obtain ⟨m0, m1, m2, m3⟩ := hvals i hi_len
    simp only [esOut, List.getElem_ofFn]
    exact ⟨m0.trans (by rw [hu, hcomp]), m1.trans (by rw [hv, hcomp]), m2.trans hw, m3.trans hid⟩,
    fun _ _ _ => by simp [esOut]⟩

/-- Uniform `Realizes .exact` certificate for `contractEdgesProg` with `work = 0`. -/
theorem realizes_contractEdgesProg :
    Realizes .exact contractEdgesProg WordEncoding.encode WordEncoding.encode
      (fun w d s => Fits w 16 ∧ Fits w (s.frontier + 4 * d.numEdges) ∧
        (∀ j < d.numEdges, d.edgeBase + 4 * j + 3 < s.frontier ∧
          d.compBase + s.mem (d.edgeBase + 4 * j) < s.frontier ∧
          d.compBase + s.mem (d.edgeBase + 4 * j + 1) < s.frontier))
      (fun _ _ => 0) := by
  unfold contractEdgesProg
  realize [realizes_allocBlockDirty, realizes_contractEdgeLoop]
  · fits [h.2.1]
  · exact h.1

/-- Framed specification for `contractEdgesProg`: allocates `4 * es.length` cells at
`outBase = s.frontier` and writes remapped `IndexedEdge n'` entries along `compFn`, leaving all
cells below `s.frontier` untouched, in at most `10 * es.length + 1` memory operations. -/
theorem contractEdgesProg_spec {w n n' edgeBase compBase : ℕ}
    {es : List (IndexedEdge n)} {compFn : Fin n → ℕ} {s : Memory.State}
    (_h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hcomp : ∀ u : Fin n, s.mem (compBase + u.val) = compFn u)
    (hcomp_disj : compBase + n ≤ s.frontier)
    (hcomp_lt : ∀ e ∈ es, compFn e.u < n' ∧ compFn e.v < n')
    (hfit : Fits w (s.frontier + 4 * es.length)) :
    Memory.FramedTriple w s (contractEdgesProg ⟨es.length, edgeBase, compBase⟩)
      (10 * es.length + 1) ∅ fun out s' =>
        out = s.frontier ∧
        s'.frontier = s.frontier + 4 * es.length ∧
        Memory.WellFormed w s' ∧
        ∃ esOut : List (IndexedEdge n'),
          esOut.length = es.length ∧
          HoldsIndexedEdges out esOut s'.mem ∧
          ∀ i (hi : i < es.length) (hi' : i < esOut.length),
            (esOut[i]'hi').u.val = compFn (es[i]'hi).u ∧
            (esOut[i]'hi').v.val = compFn (es[i]'hi).v ∧
            (esOut[i]'hi').weight = (es[i]'hi).weight ∧
            (esOut[i]'hi').id = (es[i]'hi).id :=
  contractEdgesProg_word_spec hwf rfl hin hin_lt hcomp hcomp_disj hcomp_lt hfit

/-! ## `compactVerticesProg`: Isolated-Vertex Elimination -/

private structure MarkCfg where
  edgeBase : ℕ
  markBase : ℕ

private word_enc_structure encMarkCfg : MarkCfg where
  edgeBase : wordWords,
  markBase : wordWords

private instance : WordEncoding MarkCfg := ⟨2, encMarkCfg⟩

private def compactMarkBody : MarkCfg × ℕ → Memory.Prog Unit
  | (cfg, k) => do
    let u ← Memory.read (cfg.edgeBase + 4 * k)
    let v ← Memory.read (cfg.edgeBase + 4 * k + 1)
    Memory.write (cfg.markBase + u) 1
    Memory.write (cfg.markBase + v) 1

private theorem realizes_compactMarkLoop : Realizes .exact
    (fun (env, n) => forRangeProg compactMarkBody env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      unfold compactMarkBody
      realize with hv
      all_goals
        rcases hv with ⟨h1, h2, ⟨h3, _⟩, ⟨h4, _⟩, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.step_write,
          Memory.valid] at h1 h2 h3 h4
        fits [hmem.frontier_fits])
    (fun (cfg, k) _ => by rw [compactMarkBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ h16 _ _ _ => h16

private theorem compactMark_spec {w n edgeBase markBase : ℕ}
    {es : List (IndexedEdge n)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ markBase)
    (hmark_lt : markBase + n ≤ s.frontier)
    (hinit : ∀ x : Fin n, s.mem (markBase + x.val) = 0) :
    let prog := forRangeProg compactMarkBody ⟨edgeBase, markBase⟩ es.length
    let s' := (Memory.spec 0).clientState s prog
    Memory.FramedTriple w s prog (4 * es.length) (Set.Ico markBase (markBase + n))
      (fun _ t => t = s' ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t) ∧
    (∀ x : Fin n, s'.mem (markBase + x.val) = 0 ∨ s'.mem (markBase + x.val) = 1) ∧
    ∀ x : Fin n, s'.mem (markBase + x.val) = 1 ↔ ∃ e ∈ es, e.u = x ∨ e.v = x := by
  have hft := forRangeProg_framed_triple (w := w) (s := s) (body := compactMarkBody)
    (env := ⟨edgeBase, markBase⟩) (c := 4)
    (S := Set.Ico markBase (markBase + n)) (n := es.length)
    (fun k t => (t.frontier = s.frontier ∧
      (∀ x : Fin n, t.mem (markBase + x.val) = 0 ∨ t.mem (markBase + x.val) = 1) ∧
      ∀ x : Fin n, t.mem (markBase + x.val) = 1 ↔
        ∃ i, ∃ (_ : i < k) (hlt : i < es.length), (es[i]'hlt).u = x ∨ (es[i]'hlt).v = x) ∧
      Memory.WellFormed w t)
    ⟨⟨rfl, fun x => .inl (hinit x), fun x =>
      ⟨fun h => by rw [hinit x] at h; omega, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩⟩, hwf⟩
    (fun k hk t ⟨⟨htfr, h01, hmark⟩, hwt⟩ hmod => by
      obtain ⟨hu, hv, _, _⟩ := hin.of_modifies_Ico hmod (by omega) (by omega) k hk
      let ek := es[k]'hk
      refine Memory.FramedTriple.wellFormed hwt ?_
      unfold compactMarkBody
      framed_walk
      dsimp only
      rw [show t.mem (edgeBase + 4 * k) = ek.u.val from hu,
        show t.mem (edgeBase + 4 * k + 1) = ek.v.val from hv]
      have hup (x : Fin n) : Function.update (Function.update t.mem (markBase + ek.u.val) 1)
          (markBase + ek.v.val) 1 (markBase + x.val) =
          if x = ek.v ∨ x = ek.u then 1 else t.mem (markBase + x.val) := by
        simp only [Function.update_apply, Nat.add_left_cancel_iff, Fin.val_inj]
        by_cases hxv : x = ek.v <;> by_cases hxu : x = ek.u <;> simp [hxv, hxu]
      refine ⟨htfr, fun x => by rw [hup x]; split <;> [exact .inr rfl; exact h01 x], fun x => ?_⟩
      rw [hup x]
      split_ifs with hor
      · exact iff_of_true rfl ⟨k, Nat.lt_succ_self k, hk, hor.elim (· ▸ .inr rfl) (· ▸ .inl rfl)⟩
      · exact (hmark x).trans ⟨fun ⟨i, hi, hl, h⟩ => ⟨i, Nat.lt_succ_of_lt hi, hl, h⟩,
          fun ⟨i, hi, hl, h⟩ => ⟨i, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun hki => by
            subst hki
            exact hor (h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)), hl, h⟩⟩)
    fun _ h _ => h
  obtain ⟨_, s', -, hs', hft', -, ⟨hfr, h01_end, hmark_end⟩, hwf'⟩ := hft.exists_eq
  subst hs'
  exact ⟨hft'.mono le_rfl fun _ _ ⟨_, ht⟩ => ⟨ht, ht ▸ hfr, ht ▸ hwf'⟩, h01_end,
    fun x => (hmark_end x).trans ⟨fun ⟨i, hi, _, h_or⟩ => ⟨es[i], List.getElem_mem hi, h_or⟩,
      fun ⟨e, he, h_or⟩ => let ⟨i, hi, h⟩ := List.mem_iff_getElem.mp he; ⟨i, hi, hi, h ▸ h_or⟩⟩⟩

private structure AssignPos where
  k : ℕ
  count : ℕ

private word_enc_structure encAssignPos : AssignPos where
  k : wordWords,
  count : wordWords

private instance : WordEncoding AssignPos := ⟨2, encAssignPos⟩

private def compactAssignStep : ℕ × AssignPos → Memory.Prog AssignPos
  | (markBase, st) => do
    let flag ← Memory.read (markBase + st.k)
    if flag = 1 then
      Memory.write (markBase + st.k) st.count
      pure ⟨st.k + 1, st.count + 1⟩
    else
      pure ⟨st.k + 1, st.count⟩

private def compactAssignStepSafe (w : ℕ) : ℕ × AssignPos → Memory.State → Prop
  | (markBase, st), s =>
    Fits w 16 ∧ Fits w (st.k + 1) ∧ Fits w (st.count + 1) ∧ markBase + st.k < s.frontier

private theorem realizes_compactAssignStep : Realizes .exact
    compactAssignStep (appendWords wordWords encAssignPos) encAssignPos
    compactAssignStepSafe (fun _ _ => 0) := by
  unfold compactAssignStep
  realize
  all_goals
    obtain ⟨h16, hk, hc, hm⟩ := h
    have hfront := hmem.frontier_fits
    have hm_read := hmem.mem_fits (d.1 + d.2.k)
    fits

private theorem compactAssign_spec {w n markBase : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hfit_n1 : Fits w (n + 1)) (hmark_lt : markBase + n ≤ s.frontier) :
    let prog := iterate compactAssignStep markBase n ⟨0, 0⟩
    let res := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    iterationSafe compactAssignStep compactAssignStepSafe w markBase n ⟨0, 0⟩ s ∧
    Memory.FramedTriple w s prog (2 * n) (Set.Ico markBase (markBase + n))
      (fun r t => r = res ∧ t = s' ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        r.k = n ∧ r.count ≤ n) ∧
    res.k = n ∧
    res.count ≤ n ∧
    ∃ lift : Fin res.count → Fin n,
      Function.Injective lift ∧
      (∀ y : Fin res.count, s.mem (markBase + (lift y).val) = 1) ∧
      (∀ x : Fin n, s.mem (markBase + x.val) = 1 → ∃ y : Fin res.count, lift y = x) ∧
      ∀ y : Fin res.count, s'.mem (markBase + (lift y).val) = y.val := by
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (s := s) (body := compactAssignStep)
    (safe := compactAssignStepSafe) (d := markBase) (c := 2)
    (S := Set.Ico markBase (markBase + n)) (n := n) (a₀ := ⟨0, 0⟩)
    (fun k st t => t.frontier = s.frontier ∧ ∃ active : List (Fin n),
      st = ⟨k, active.length⟩ ∧ active.Nodup ∧ (∀ x ∈ active, x.val < k) ∧
      (∀ x : Fin n, x.val < k → (s.mem (markBase + x.val) = 1 ↔ x ∈ active)) ∧
      (∀ i (hi : i < active.length), t.mem (markBase + (active[i]'hi).val) = i) ∧
      ∀ x : Fin n, k ≤ x.val → t.mem (markBase + x.val) = s.mem (markBase + x.val))
    ⟨rfl, [], rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
    (fun k hk st t ⟨htfr, active, hst_eq, hnd, hlt_k, hact_iff, hvals, htail⟩ _ => by
      subst st
      let x₀ : Fin n := ⟨k, hk⟩
      have htx₀ : t.mem (markBase + k) = s.mem (markBase + k) := htail x₀ le_rfl
      have hx₀_not : x₀ ∉ active := fun hx => absurd (hlt_k x₀ hx) (Nat.lt_irrefl k)
      have hact_len_le : active.length < n := Nat.lt_of_succ_le (by
        simpa only [List.length_cons, Fintype.card_fin] using
          (List.nodup_cons.mpr ⟨hx₀_not, hnd⟩).length_le_card)
      refine ⟨by dsimp only [compactAssignStepSafe]; exact ⟨h16, by fits, by fits, by omega⟩, ?_⟩
      unfold compactAssignStep
      framed_walk
      · rename_i htf
        have hf : s.mem (markBase + k) = 1 := htx₀ ▸ htf
        refine ⟨htfr, active ++ [x₀], by simp,
          List.nodup_append.mpr ⟨hnd, List.nodup_singleton x₀, fun a ha _ hb h =>
            hx₀_not (List.mem_singleton.mp hb ▸ h ▸ ha)⟩,
          fun x hx => (List.mem_append.mp hx).elim (Nat.lt_succ_of_lt ∘ hlt_k x)
            (fun h => List.mem_singleton.mp h ▸ Nat.lt_succ_self k),
          fun x hx => by
            rw [List.mem_append, List.mem_singleton]
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with hxk | hxk
            · exact (hact_iff x hxk).trans
                (by simp [show x ≠ x₀ from fun h => by rw [h] at hxk; exact Nat.lt_irrefl k hxk])
            · obtain rfl : x = x₀ := Fin.ext hxk
              simp [x₀, hf],
          fun i hi => by
            simp only [List.length_append, List.length_singleton] at hi
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi_old | rfl
            · rw [List.getElem_append_left hi_old]
              have := hlt_k (active[i]'hi_old) (List.getElem_mem hi_old)
              update_simp
              exact hvals i hi_old
            · rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_singleton, x₀]
              update_simp,
          fun x hx => by update_simp; exact htail x (by omega)⟩
      · rename_i htf
        have hf : s.mem (markBase + k) ≠ 1 := htx₀ ▸ htf
        refine ⟨htfr, active, rfl, hnd, fun x hx => Nat.lt_succ_of_lt (hlt_k x hx),
          fun x hx => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx)).elim (hact_iff x) fun hxk =>
            (Fin.ext hxk : x = x₀) ▸ ⟨fun h => absurd h hf, fun hm => absurd hm hx₀_not⟩,
          hvals, fun x hx => htail x (by omega)⟩)
    fun _ _ h _ => h
  obtain ⟨hv, hm, hmod, ⟨hfr, active, hres_eq, hnd_act, _, hact_iff, hvals_act, _⟩, hwf'⟩ :=
    framedTriple_iff_realization.mp (hft.wellFormed hwf)
  have hact_len : active.length ≤ n := by simpa only [Fintype.card_fin] using hnd_act.length_le_card
  have hres1 : ((Memory.spec 0).clientResult s
      (iterate compactAssignStep markBase n ⟨0, 0⟩)).k = n := congrArg AssignPos.k hres_eq
  have hres2 : ((Memory.spec 0).clientResult s
      (iterate compactAssignStep markBase n ⟨0, 0⟩)).count = active.length :=
    congrArg AssignPos.count hres_eq
  exact ⟨hsafe,
    framedTriple_iff_realization.mpr ⟨hv, hm, hmod, rfl, rfl, hfr, hwf', hres1, by omega⟩,
    hres1, by omega, fun y => active[y.val]'(hres2 ▸ y.isLt),
    fun _ _ hyeq => Fin.ext (hnd_act.getElem_inj_iff.mp hyeq),
    fun y => (hact_iff _ (active[y.val]'(hres2 ▸ y.isLt)).isLt).mpr (List.getElem_mem _),
    fun x hx => let ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp ((hact_iff x x.isLt).mp hx)
      ⟨⟨i, hres2.symm ▸ hi⟩, Fin.ext (by simp [hxi])⟩,
    fun y => hvals_act y.val (hres2 ▸ y.isLt)⟩

/-- Eliminate isolated vertices from `g : GraphSlice` in `O(m + n)` memory operations,
returning `⟨edgeBase, numVertices, liftBase⟩` with non-isolated vertices packed into
`Fin numVertices` and `liftBase[u]` holding the dense index for each active `u`. -/
def compactVerticesProg (g : GraphSlice) : Memory.Prog CompactResult := do
  let markB ← Memory.allocBlockDirty g.numVertices
  let _ ← fillConstProg markB.base 0 g.numVertices
  forRangeProg compactMarkBody ⟨g.edgeBase, markB.base⟩ g.numEdges
  let res ← iterate compactAssignStep markB.base g.numVertices ⟨0, 0⟩
  let outBase ← contractEdgesProg ⟨g.numEdges, g.edgeBase, markB.base⟩
  pure ⟨outBase, res.count, markB.base⟩

private theorem compactVerticesProg_word_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (n + 4 * es.length + 1))) :
    let m := es.length
    let markBase := s.frontier
    let s₁ : Memory.State := ⟨s.mem, markBase + n⟩
    let s₂ := (Memory.spec 0).clientState s₁ (fillConstProg markBase 0 n)
    let s₃ := (Memory.spec 0).clientState s₂ (forRangeProg compactMarkBody ⟨edgeBase, markBase⟩ m)
    let s₄ := (Memory.spec 0).clientState s₃ (iterate compactAssignStep markBase n ⟨0, 0⟩)
    iterationSafe compactAssignStep compactAssignStepSafe w markBase n ⟨0, 0⟩ s₃ ∧
    s₄.frontier = markBase + n ∧
    HoldsIndexedEdges edgeBase es s₄.mem ∧
    Memory.FramedTriple w s (compactVerticesProg ⟨n, m, edgeBase⟩) (14 * m + 3 * n + 2) ∅
      fun res s' =>
        res.liftBase = s.frontier ∧
        res.edgeBase = s.frontier + n ∧
        res.numVertices ≤ n ∧
        s'.frontier = s.frontier + n + 4 * m ∧
        Memory.WellFormed w s' ∧
        ∃ (lift : Fin res.numVertices → Fin n) (esOut : List (IndexedEdge res.numVertices)),
          Function.Injective lift ∧
          esOut.length = m ∧
          HoldsIndexedEdges res.edgeBase esOut s'.mem ∧
          (∀ y : Fin res.numVertices, s'.mem (res.liftBase + (lift y).val) = y.val) ∧
          (∀ y : Fin res.numVertices, ∃ e ∈ esOut, e.u = y ∨ e.v = y) ∧
          esOut.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) = es := by
  let m := es.length; let markBase := s.frontier; let s₁ : Memory.State := ⟨s.mem, markBase + n⟩
  let s₂ := (Memory.spec 0).clientState s₁ (fillConstProg markBase 0 n)
  let s₃ := (Memory.spec 0).clientState s₂ (forRangeProg compactMarkBody ⟨edgeBase, markBase⟩ m)
  let resA := (Memory.spec 0).clientResult s₃ (iterate compactAssignStep markBase n ⟨0, 0⟩)
  let s₄ := (Memory.spec 0).clientState s₃ (iterate compactAssignStep markBase n ⟨0, 0⟩)
  have hwf₁ : Memory.WellFormed w s₁ := ⟨by dsimp only [s₁, markBase]; fits, hwf.mem_fits⟩
  obtain ⟨_, _, -, rfl, hft_fill, hmod_fill, hfr_fill, hwf₂, hvals_fill⟩ :=
    (fillConstProg_spec (base := markBase) (val := 0) (count := n) hwf₁
      (by fits) (by fits) le_rfl).exists_eq
  have hin_s2 := hin.of_modifies_Ico (s := s₁) hmod_fill hin_lt
    (by dsimp only [s₁, markBase]; omega)
  obtain ⟨hft_mark_raw, _, hmark_iff⟩ := compactMark_spec h16 hwf₂ hin_s2
    hin_lt (by rw [hfr_fill]) (fun x => hvals_fill x.val x.isLt)
  obtain ⟨_, _, -, rfl, hft_mark, hmod_mark, -, hfr_mark, hwf₃⟩ := hft_mark_raw.exists_eq
  have hs3_fr : s₃.frontier = markBase + n := hfr_mark.trans hfr_fill
  have hin_s3 := hin_s2.of_modifies_Ico hmod_mark hin_lt
    (by rw [hfr_fill]; dsimp only [s₁, markBase]; omega)
  obtain ⟨hsafe_ass, hft_ass_raw, _, hca_le, lift, hlift_inj, hlift_mem, hlift_cov, hlift_val⟩ :=
    compactAssign_spec (markBase := markBase) (n := n) h16 hwf₃ (by fits) (by rw [hs3_fr])
  obtain ⟨_, _, rfl, rfl, hft_ass, hmod_ass, -, -, hfr_ass, hwf₄, _, _⟩ := hft_ass_raw.exists_eq
  have hs4_fr : s₄.frontier = markBase + n := hfr_ass.trans hs3_fr
  have hin_s4 := hin_s3.of_modifies_Ico hmod_ass hin_lt (by rw [hs3_fr]; omega)
  refine ⟨hsafe_ass, hs4_fr, hin_s4, ?_⟩
  let compFn : Fin n → ℕ := fun x => s₄.mem (markBase + x.val)
  have hcomp_lt : ∀ e ∈ es, compFn e.u < resA.count ∧ compFn e.v < resA.count := fun e he => by
    obtain ⟨yu, hyu⟩ := hlift_cov e.u ((hmark_iff e.u).mpr ⟨e, he, .inl rfl⟩)
    obtain ⟨yv, hyv⟩ := hlift_cov e.v ((hmark_iff e.v).mpr ⟨e, he, .inr rfl⟩)
    exact ⟨by dsimp only [compFn]; rw [← hyu, hlift_val yu]; exact yu.isLt,
      by dsimp only [compFn]; rw [← hyv, hlift_val yv]; exact yv.isLt⟩
  obtain ⟨outBase, s', -, -, hft_con, hm_con, hout_eq, hfr_s', hwf_s', esOut, hlen_out,
      hout_mem, hel_out⟩ :=
    (contractEdgesProg_spec h16 hwf₄ hin_s4 (by rw [hs4_fr]; omega)
      (fun _ => rfl) (by rw [hs4_fr]) hcomp_lt
      (by rw [hs4_fr]; dsimp only [markBase]; fits)).exists_eq
  apply Memory.FramedTriple.drop_fresh
  unfold compactVerticesProg
  framed_triple
  refine ⟨rfl, hout_eq.trans hs4_fr, hca_le, by rw [hfr_s', hs4_fr], hwf_s',
    lift, esOut, hlift_inj, hlen_out, hout_mem, fun y => ?_, fun y => ?_, ?_⟩
  · rw [hm_con.mem_eq_of_not_mem (a := markBase + (lift y).val)
      (by rw [hs4_fr]; have := (lift y).isLt; omega) (Set.notMem_empty _), hlift_val y]
  · obtain ⟨e, he, h_or⟩ := (hmark_iff _).mp (hlift_mem y)
    obtain ⟨i, hi, he_eq⟩ := List.mem_iff_getElem.mp he
    have hi_out : i < esOut.length := hlen_out.symm ▸ hi
    obtain ⟨hu, hv, _, _⟩ := hel_out i hi hi_out
    exact ⟨esOut[i]'hi_out, List.getElem_mem hi_out, h_or.elim
      (fun h => .inl (Fin.ext (by
        rw [hu, show (es[i]'hi).u = lift y from he_eq ▸ h, hlift_val y])))
      (fun h => .inr (Fin.ext (by
        rw [hv, show (es[i]'hi).v = lift y from he_eq ▸ h, hlift_val y])))⟩
  · refine List.ext_getElem (by simp [hlen_out]) fun i hi₁ hi₂ => ?_
    have hi_out : i < esOut.length := by simpa using hi₁
    obtain ⟨hu, hv, hw, hid⟩ := hel_out i hi₂ hi_out
    have hlift_eq (x : Fin n) (y : Fin resA.count) (hx : y.val = s₄.mem (markBase + x.val))
        (ha : ∃ e ∈ es, e.u = x ∨ e.v = x) : lift y = x := by
      obtain ⟨z, rfl⟩ := hlift_cov x ((hmark_iff x).mpr ha)
      have hz : y = z := Fin.ext (by rw [hx, hlift_val z])
      rw [hz]
    simp only [List.getElem_map]
    exact IndexedEdge.ext
      (hlift_eq _ _ hu ⟨es[i]'hi₂, List.getElem_mem hi₂, .inl rfl⟩)
      (hlift_eq _ _ hv ⟨es[i]'hi₂, List.getElem_mem hi₂, .inr rfl⟩) hw hid

/-- Uniform `Realizes .exact` certificate for `compactVerticesProg` with `work = 0`. -/
theorem realizes_compactVerticesProg :
    Realizes .exact compactVerticesProg WordEncoding.encode WordEncoding.encode
      (fun w g s => Fits w 16 ∧ g.edgeBase + 4 * g.numEdges ≤ s.frontier ∧
        Fits w (s.frontier + (g.numVertices + 4 * g.numEdges + 1)) ∧
        ∀ j < g.numEdges,
          s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
          s.mem (g.edgeBase + 4 * j + 1) < g.numVertices)
      (fun _ _ => 0) := by
  have hraw : Realizes .exact compactVerticesProg WordEncoding.encode WordEncoding.encode
      (fun w g s =>
        let markBase := s.frontier
        let s₁ : Memory.State := ⟨s.mem, markBase + g.numVertices⟩
        let s₂ := (Memory.spec 0).clientState s₁ (fillConstProg markBase 0 g.numVertices)
        let s₃ := (Memory.spec 0).clientState s₂
          (forRangeProg compactMarkBody ⟨g.edgeBase, markBase⟩ g.numEdges)
        let s₄ := (Memory.spec 0).clientState s₃
          (iterate compactAssignStep markBase g.numVertices ⟨0, 0⟩)
        Fits w 16 ∧ Fits w (s.frontier + (g.numVertices + 4 * g.numEdges + 1)) ∧
        iterationSafe compactAssignStep compactAssignStepSafe w
          markBase g.numVertices ⟨0, 0⟩ s₃ ∧
        s₄.frontier = markBase + g.numVertices ∧
        ∀ j < g.numEdges,
          g.edgeBase + 4 * j + 3 < s₄.frontier ∧
          markBase + s₄.mem (g.edgeBase + 4 * j) < s₄.frontier ∧
          markBase + s₄.mem (g.edgeBase + 4 * j + 1) < s₄.frontier)
      (fun _ _ => 0) := by
    unfold compactVerticesProg
    realize [realizes_allocBlockDirty, realizes_fillConstProg, realizes_compactMarkLoop,
      realizes_compactAssignStep, realizes_contractEdgesProg]
    all_goals
      rcases h with ⟨h16, hfit, hsafe_a, hs4_fr, hbounds⟩
      first
      | exact h16
      | exact hbounds
      | (rw [Memory.clientResult_allocBlockDirty, Memory.clientState_allocBlockDirty]; done)
      | (rw [Memory.clientResult_allocBlockDirty, Memory.clientState_allocBlockDirty]
         dsimp only at *
         first
         | omega
         | fits [hs4_fr])
  refine hraw.consequence (fun w g s _ hmem ⟨h16, hin_lt, hfit, hedges⟩ => ?_) (fun _ _ => le_rfl)
  obtain ⟨es, hlen, hin⟩ := exists_indexedEdges_of_mem_lt hedges
  obtain ⟨hsafe_a, hs4_fr, hs4_in, _⟩ := compactVerticesProg_word_spec h16 hmem
    hin (hlen ▸ hin_lt) (hlen ▸ hfit)
  rw [hlen] at hsafe_a hs4_fr hs4_in
  refine ⟨h16, hfit, hsafe_a, hs4_fr, fun j hj => ?_⟩
  obtain ⟨hu, hv, _, _⟩ := hs4_in j (hlen.symm ▸ hj)
  exact ⟨by rw [hs4_fr]; omega,
    by rw [hs4_fr]; exact Nat.add_lt_add_left (hu ▸ (es[j]'(hlen.symm ▸ hj)).u.isLt) _,
    by rw [hs4_fr]; exact Nat.add_lt_add_left (hv ▸ (es[j]'(hlen.symm ▸ hj)).v.isLt) _⟩

/-- Framed specification for `compactVerticesProg`: removes isolated vertices from `es`,
returning `res = ⟨edgeBase, numVertices, liftBase⟩` with an injective vertex embedding `lift`,
remapped `esOut`, and table `s'.mem (res.liftBase + (lift y).val) = y.val`, in at most
`14 * es.length + 3 * n + 2` memory operations. -/
theorem compactVerticesProg_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (n + 4 * es.length + 1))) :
    Memory.FramedTriple w s (compactVerticesProg ⟨n, es.length, edgeBase⟩)
      (14 * es.length + 3 * n + 2) ∅ fun res s' =>
        res.liftBase = s.frontier ∧
        res.edgeBase = s.frontier + n ∧
        res.numVertices ≤ n ∧
        s'.frontier = s.frontier + n + 4 * es.length ∧
        Memory.WellFormed w s' ∧
        ∃ (lift : Fin res.numVertices → Fin n) (esOut : List (IndexedEdge res.numVertices)),
          Function.Injective lift ∧
          esOut.length = es.length ∧
          HoldsIndexedEdges res.edgeBase esOut s'.mem ∧
          (∀ y : Fin res.numVertices, s'.mem (res.liftBase + (lift y).val) = y.val) ∧
          (∀ y : Fin res.numVertices, ∃ e ∈ esOut, e.u = y ∨ e.v = y) ∧
          esOut.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) = es :=
  (compactVerticesProg_word_spec h16 hwf hin hin_lt hfit).2.2.2

/-- Contracting a mapped `IndexedEdge` list commutes with `IndexedEdge.toWeighted`. -/
theorem contractEdgeList_map_toWeighted {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂)
    (es : List (IndexedEdge n₁)) :
    contractEdgeList f (es.map IndexedEdge.toWeighted) =
      (es.map fun e => (⟨f e.u, f e.v, e.weight, e.id⟩ : IndexedEdge n₂)).map
        IndexedEdge.toWeighted := by
  simp only [contractEdgeList, List.map_map, Function.comp_def, contractEdge,
    IndexedEdge.toWeighted]

/-- `edgeEnds` of `es.map IndexedEdge.toWeighted` reads the endpoints of `es[i]`. -/
@[simp]
theorem edgeEnds_map_toWeighted {n : ℕ} (es : List (IndexedEdge n))
    (i : Fin (es.map IndexedEdge.toWeighted).length) :
    edgeEnds (es.map IndexedEdge.toWeighted) i =
      s((es[i.val]'(by simpa only [List.length_map] using i.isLt)).u,
        (es[i.val]'(by simpa only [List.length_map] using i.isLt)).v) := by
  simp only [edgeEnds, List.getElem_map, IndexedEdge.toWeighted_u, IndexedEdge.toWeighted_v]

/-- Vertex compaction preserves graph simplicity (`IsSimple`). -/
theorem compactVertices_isSimple {nOut n : ℕ} {lift : Fin nOut → Fin n}
    {esOut : List (IndexedEdge nOut)} {es : List (IndexedEdge n)}
    (hes : esOut.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) = es)
    (hsimp : IsSimple (edgeEnds (es.map IndexedEdge.toWeighted))) :
    IsSimple (edgeEnds (esOut.map IndexedEdge.toWeighted)) := by
  subst hes
  rw [isSimple_iff] at hsimp ⊢
  refine ⟨fun i hdiag => ?_, fun i₁ i₂ hij => ?_⟩
  · have h := hsimp.1 ⟨i.val, by simpa using i.isLt⟩
    simp only [edgeEnds_map_toWeighted, List.getElem_map, Sym2.mk_isDiag_iff] at h hdiag
    exact h (congrArg lift hdiag)
  · have hij_es : edgeEnds ((esOut.map fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩).map
        IndexedEdge.toWeighted) ⟨i₁.val, by simpa using i₁.isLt⟩ =
        edgeEnds ((esOut.map fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩).map
        IndexedEdge.toWeighted) ⟨i₂.val, by simpa using i₂.isLt⟩ := by
      simp only [edgeEnds_map_toWeighted, List.getElem_map] at hij ⊢
      exact congrArg (Sym2.map lift) hij
    exact Fin.ext (Fin.mk.inj (hsimp.2 hij_es))

/-- Vertex compaction along an injective `lift` lifts any MSF `L_out` of the compacted edge list
to an MSF `contractEdgeList lift L_out` of `es`. -/
theorem compactVertices_isMinSpanningForest {nOut n : ℕ}
    {lift : Fin nOut → Fin n} (hlift : Function.Injective lift)
    {esOut : List (IndexedEdge nOut)} {es : List (IndexedEdge n)}
    (hes : esOut.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) = es)
    {L_out : List (WeightedEdge nOut ℕ)}
    (hL : IsMinSpanningForest (esOut.map IndexedEdge.toWeighted) L_out) :
    IsMinSpanningForest (es.map IndexedEdge.toWeighted) (contractEdgeList lift L_out) := by
  have hcon_es : contractEdgeList lift (esOut.map IndexedEdge.toWeighted) =
      es.map IndexedEdge.toWeighted := by rw [contractEdgeList_map_toWeighted, hes]
  have hpart_con_eq : ∀ L₁ L₂ : List (WeightedEdge nOut ℕ),
      edgePartition L₁ = edgePartition L₂ →
      edgePartition (contractEdgeList lift L₁) = edgePartition (contractEdgeList lift L₂) := by
    intro L₁ L₂ heq
    ext u v
    by_cases hu : ∃ x : Fin nOut, lift x = u
    · obtain ⟨x, rfl⟩ := hu
      by_cases hv : ∃ y : Fin nOut, lift y = v
      · obtain ⟨y, rfl⟩ := hv
        rw [edgePartition_contractEdgeList_rel_inj hlift L₁ x y,
          edgePartition_contractEdgeList_rel_inj hlift L₂ x y, heq]
      · have hsym (p : DisjointSet.Partition n) a b : p.rel a b = p.rel b a :=
          Bool.eq_iff_iff.mpr ⟨p.symm, p.symm⟩
        have hn : ∀ y : Fin nOut, lift y ≠ v := fun y hy => hv ⟨y, hy⟩
        rw [hsym _ (lift x) v, hsym _ (lift x) v,
          edgePartition_contractEdgeList_rel_of_not_mem lift L₁ hn,
          edgePartition_contractEdgeList_rel_of_not_mem lift L₂ hn]
    · have hn : ∀ x : Fin nOut, lift x ≠ u := fun x hx => hu ⟨x, hx⟩
      rw [edgePartition_contractEdgeList_rel_of_not_mem lift L₁ hn,
        edgePartition_contractEdgeList_rel_of_not_mem lift L₂ hn]
  rw [isMinSpanningForest_iff_threshold_partition] at hL ⊢
  refine ⟨⟨by rcases hL.1.1 with ⟨L', hperm, hsub⟩
              exact hcon_es ▸ ⟨L'.map (contractEdge lift), hperm.map _, hsub.map _⟩,
    (isAcyclic_contractEdgeList_iff_of_injective hlift L_out).mpr hL.1.2.1,
    hcon_es ▸ hpart_con_eq L_out (esOut.map IndexedEdge.toWeighted) hL.1.2.2⟩, fun t => by
      have hfilt (M : List (WeightedEdge nOut ℕ)) :
          (contractEdgeList lift M).filter (fun e => decide (e.weight ≤ t)) =
          contractEdgeList lift (M.filter fun e => decide (e.weight ≤ t)) := by
        simp only [contractEdgeList, List.filter_map]; rfl
      rw [← hcon_es, hfilt, hfilt]
      exact hpart_con_eq _ _ (hL.2 t)⟩

/-- Any graph on `Fin n` with no isolated vertices (`∀ y, ∃ e ∈ es, e.u = y ∨ e.v = y`) satisfies
`n ≤ 2 * es.length`. -/
theorem card_le_two_mul_of_noIsolated {n : ℕ} {es : List (IndexedEdge n)}
    (hno : ∀ y : Fin n, ∃ e ∈ es, e.u = y ∨ e.v = y) : n ≤ 2 * es.length := by
  have hsub : (Finset.univ : Finset (Fin n)) ⊆
      es.foldr (fun e acc => insert e.u (insert e.v acc)) ∅ := by
    intro y _
    obtain ⟨e, he, hy⟩ := hno y
    clear hno
    induction es with
    | nil => simp at he
    | cons a rest ih =>
      simp only [List.foldr_cons, Finset.mem_insert]
      rcases List.mem_cons.mp he with rfl | hmem
      · rcases hy with rfl | rfl <;> simp
      · exact Or.inr (Or.inr (ih hmem))
  have hcard : ∀ l : List (IndexedEdge n),
      (l.foldr (fun e acc => insert e.u (insert e.v acc)) (∅ : Finset (Fin n))).card ≤
        2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldr_cons, List.length_cons]
      finset_card
  finset_card [hcard es]

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
