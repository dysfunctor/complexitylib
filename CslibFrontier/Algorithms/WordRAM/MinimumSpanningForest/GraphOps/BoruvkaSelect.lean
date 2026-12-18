/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.IndexedEdges
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Borůvka Minimum Incident Edge Selection and Materialization

Implements the two linear-time edge-selection primitives underlying a Word-RAM Borůvka contraction
round (`GraphOps.Boruvka`):

* `boruvkaMinProg`: finds each vertex's lightest incident non-loop edge index (tie-broken by
  smallest list index) in `O(m + n)` memory operations with `work = 0`.
* `boruvkaSelectProg`: deduplicates and materializes the selected stride-4 `IndexedEdge` records
  in `O(m + n)` memory operations with `work = 0`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.BoruvkaSelectArgs`, `BoruvkaSelectResult`:
  argument and result structures encoded faithfully via `word_enc_structure`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.IsVertexMinEdge`: characterizes a vertex's
  lightest incident non-loop edge under index tie-breaking.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.boruvkaMinProg`, `boruvkaSelectProg`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_boruvkaMinProg`, `boruvkaMinProg_spec`
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_boruvkaSelectProg`,
  `boruvkaSelectProg_spec`
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.Kruskal

/-! ## Public Argument and Result Encodings -/

/-- Arguments for `boruvkaSelectProg`: graph slice `(numVertices, numEdges, edgeBase)` together
with the vertex-minimum index array `minIdxBase`. -/
structure BoruvkaSelectArgs where
  /-- Number of vertices `n`. -/
  numVertices : ℕ
  /-- Number of edges `m`. -/
  numEdges : ℕ
  /-- Base address of the stride-4 `IndexedEdge` array. -/
  edgeBase : ℕ
  /-- Base address of the length-`n` array storing each vertex's minimum incident edge index. -/
  minIdxBase : ℕ

/-- Faithful four-word encoding of `BoruvkaSelectArgs` as
`[numVertices, numEdges, edgeBase, minIdxBase]`. -/
word_enc_structure encBoruvkaSelectArgs : BoruvkaSelectArgs where
  numVertices : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  minIdxBase : wordWords

instance : WordEncoding BoruvkaSelectArgs := ⟨4, encBoruvkaSelectArgs⟩

/-- Output handles produced by `boruvkaSelectProg`: base address and count of selected edges. -/
structure BoruvkaSelectResult where
  /-- Base address of the stride-4 selected `IndexedEdge` array. -/
  selBase : ℕ
  /-- Number of distinct selected Borůvka edges (`selCount ≤ n`, `selCount ≤ m`). -/
  selCount : ℕ

/-- Faithful two-word encoding of `BoruvkaSelectResult` as `[selBase, selCount]`. -/
word_enc_structure encBoruvkaSelectResult : BoruvkaSelectResult where
  selBase : wordWords,
  selCount : wordWords

instance : WordEncoding BoruvkaSelectResult := ⟨2, encBoruvkaSelectResult⟩

/-- `idx` is the lightest non-loop edge in `es` incident to `x`, breaking equal-weight ties by
smallest list index. -/
@[expose] def IsVertexMinEdge {n : ℕ} (es : List (IndexedEdge n)) (x : Fin n)
    (idx : Fin es.length) : Prop :=
  (es[idx.val]).u ≠ (es[idx.val]).v ∧ ((es[idx.val]).u = x ∨ (es[idx.val]).v = x) ∧
  ∀ j : Fin es.length, (es[j.val]).u ≠ (es[j.val]).v →
    ((es[j.val]).u = x ∨ (es[j.val]).v = x) →
    (es[idx.val]).weight < (es[j.val]).weight ∨
      ((es[idx.val]).weight = (es[j.val]).weight ∧ idx.val ≤ j.val)

private theorem fits_edges_succ {w s_fr eb m k : ℕ} (h16 : Fits w 16) (hin : eb + 4 * m ≤ s_fr)
    (hfit : Fits w (s_fr + k)) : Fits w (m + 1) := by
  rcases eq_or_ne m 0 with rfl | _ <;> fits

/-! ## Minimum Incident Edge Selection (`boruvkaMinProg`) -/

private abbrev UpdateEndArgs := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

private def boruvkaUpdateEnd : UpdateEndArgs → Memory.Prog Unit
  | ((edgeBase, minIdxBase, numEdges), (edgeIdx, weight, vert)) => do
    let cur ← Memory.read (minIdxBase + vert)
    if cur = numEdges then
      Memory.write (minIdxBase + vert) edgeIdx
    else do
      let curW ← Memory.read (edgeBase + 4 * cur + 2)
      if weight < curW then
        Memory.write (minIdxBase + vert) edgeIdx
      else
        pure ()

private def boruvkaUpdateEndSafe (w : ℕ) : UpdateEndArgs → Memory.State → Prop
  | ((edgeBase, minIdxBase, numEdges), (edgeIdx, weight, vert)), s =>
    Fits w 16 ∧ Fits w numEdges ∧ Fits w edgeIdx ∧ Fits w weight ∧
    minIdxBase + vert < s.frontier ∧
    (s.mem (minIdxBase + vert) ≠ numEdges →
      edgeBase + 4 * s.mem (minIdxBase + vert) + 2 < s.frontier)

private theorem realizes_boruvkaUpdateEnd : Realizes .exact
    boruvkaUpdateEnd WordEncoding.encode WordEncoding.encode
    boruvkaUpdateEndSafe (fun _ _ => 0) := by
  unfold boruvkaUpdateEnd
  realize
  all_goals
    rcases d with ⟨⟨edgeBase, minIdxBase, numEdges⟩, ⟨edgeIdx, weight, vert⟩⟩
    dsimp only [boruvkaUpdateEndSafe] at *
    obtain ⟨h16, hm, hk, hwt, hx, hcur⟩ := h
    first
    | (have hcw := hmem.mem_fits (edgeBase + 4 * s.mem (minIdxBase + vert) + 2)
       have hc' := hcur hc
       fits)
    | fits

private theorem boruvkaUpdateEnd_ft {w edgeBase minIdxBase m k wt x : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hm : Fits w m) (hk : Fits w k) (hwt : Fits w wt) (hx_lt : minIdxBase + x < s.frontier)
    (hcur : s.mem (minIdxBase + x) ≠ m → edgeBase + 4 * s.mem (minIdxBase + x) + 2 < s.frontier) :
    boruvkaUpdateEndSafe w ((edgeBase, minIdxBase, m), (k, wt, x)) s ∧
    Memory.FramedTriple w s (boruvkaUpdateEnd ((edgeBase, minIdxBase, m), (k, wt, x))) 3
      (Set.Ico (minIdxBase + x) (minIdxBase + x + 1)) fun _ s' =>
        (s'.frontier = s.frontier ∧
        (s.mem (minIdxBase + x) = m → s'.mem (minIdxBase + x) = k) ∧
        (s.mem (minIdxBase + x) ≠ m →
          (wt < s.mem (edgeBase + 4 * s.mem (minIdxBase + x) + 2) →
            s'.mem (minIdxBase + x) = k) ∧
          (¬ wt < s.mem (edgeBase + 4 * s.mem (minIdxBase + x) + 2) →
            s'.mem (minIdxBase + x) = s.mem (minIdxBase + x)))) ∧
        Memory.WellFormed w s' := by
  refine ⟨⟨h16, hm, hk, hwt, hx_lt, hcur⟩, Memory.FramedTriple.wellFormed hwf ?_⟩
  unfold boruvkaUpdateEnd
  framed_triple
  · exact ⟨rfl, fun _ => Function.update_self _ _ _, fun h => absurd ‹_› h⟩
  · exact ⟨rfl, fun hm' => absurd hm' ‹_›,
      fun _ => ⟨fun _ => Function.update_self _ _ _, fun hn => absurd ‹_› hn⟩⟩

private abbrev MinCfg := ℕ × ℕ × ℕ

private def boruvkaMinStep : MinCfg × ℕ → Memory.Prog ℕ
  | ((edgeBase, minIdxBase, numEdges), k) => do
    let u ← Memory.read (edgeBase + 4 * k)
    let v ← Memory.read (edgeBase + 4 * k + 1)
    if u = v then
      pure (k + 1)
    else do
      let wt ← Memory.read (edgeBase + 4 * k + 2)
      boruvkaUpdateEnd ((edgeBase, minIdxBase, numEdges), (k, wt, u))
      boruvkaUpdateEnd ((edgeBase, minIdxBase, numEdges), (k, wt, v))
      pure (k + 1)

private def boruvkaMinStepSafe (w : ℕ) : MinCfg × ℕ → Memory.State → Prop
  | ((edgeBase, minIdxBase, numEdges), k), s =>
    Fits w 16 ∧ Fits w numEdges ∧ Fits w (k + 1) ∧
    edgeBase + 4 * k + 2 < s.frontier ∧
    (s.mem (edgeBase + 4 * k) ≠ s.mem (edgeBase + 4 * k + 1) →
      minIdxBase + s.mem (edgeBase + 4 * k) < s.frontier ∧
      minIdxBase + s.mem (edgeBase + 4 * k + 1) < s.frontier ∧
      (s.mem (minIdxBase + s.mem (edgeBase + 4 * k)) ≠ numEdges →
        edgeBase + 4 * s.mem (minIdxBase + s.mem (edgeBase + 4 * k)) + 2 < s.frontier) ∧
      (s.mem (minIdxBase + s.mem (edgeBase + 4 * k + 1)) ≠ numEdges →
        edgeBase + 4 * s.mem (minIdxBase + s.mem (edgeBase + 4 * k + 1)) + 2 < s.frontier))

private theorem realizes_boruvkaMinStep : Realizes .exact
    boruvkaMinStep WordEncoding.encode WordEncoding.encode
    boruvkaMinStepSafe (fun _ _ => 0) := by
  unfold boruvkaMinStep
  realize [realizes_boruvkaUpdateEnd]
  all_goals
    rcases d with ⟨⟨edgeBase, minIdxBase, numEdges⟩, k⟩
    dsimp only [boruvkaMinStepSafe] at *
    obtain ⟨h16, hm, hk1, hbound, hne⟩ := h
    first
    | fits
    | (dsimp only [boruvkaUpdateEndSafe]
       exact ⟨h16, hm, by fits, hmem.mem_fits (edgeBase + 4 * k + 2),
         (hne hc).1, (hne hc).2.2.1⟩)
    | (obtain ⟨_, _, -, hst, -, hu_mod, ⟨hu_fr, _⟩, _⟩ :=
         (boruvkaUpdateEnd_ft (m := numEdges) (k := k) h16 hmem hm (by fits)
           (hmem.mem_fits (edgeBase + 4 * k + 2)) (hne hc).1 (hne hc).2.2.1).2.exists_eq
       have hmem_v : ((Memory.spec 0).clientState s
           (boruvkaUpdateEnd ((edgeBase, minIdxBase, numEdges),
             (k, s.mem (edgeBase + 4 * k + 2), s.mem (edgeBase + 4 * k))))).mem
             (minIdxBase + s.mem (edgeBase + 4 * k + 1)) =
           s.mem (minIdxBase + s.mem (edgeBase + 4 * k + 1)) :=
         hst ▸ hu_mod.mem_eq_of_not_mem (hne hc).2.1 (by simp only [Set.mem_Ico]; omega)
       dsimp only [boruvkaUpdateEndSafe]
       refine ⟨h16, hm, by fits, hmem.mem_fits (edgeBase + 4 * k + 2),
         by rw [hst, hu_fr]; exact (hne hc).2.1, fun hne2 => ?_⟩
       rw [hmem_v] at hne2 ⊢
       rw [hst, hu_fr]
       exact (hne hc).2.2.2 hne2)

private def vertOpt {n : ℕ} (minIdxBase k : ℕ) (es : List (IndexedEdge n))
    (mem : ℕ → ℕ) (x : Fin n) : Prop :=
  (mem (minIdxBase + x.val) = es.length ∧
    ∀ j (hj : j < es.length), j < k → (es[j]'hj).u ≠ (es[j]'hj).v →
      (es[j]'hj).u ≠ x ∧ (es[j]'hj).v ≠ x) ∨
  ∃ i, ∃ (_ : i < k), ∃ (hl : i < es.length), mem (minIdxBase + x.val) = i ∧
    (es[i]'hl).u ≠ (es[i]'hl).v ∧
    ((es[i]'hl).u = x ∨ (es[i]'hl).v = x) ∧
    ∀ j (hj : j < es.length), j < k → (es[j]'hj).u ≠ (es[j]'hj).v →
      ((es[j]'hj).u = x ∨ (es[j]'hj).v = x) →
      (es[i]'hl).weight < (es[j]'hj).weight ∨
        ((es[i]'hl).weight = (es[j]'hj).weight ∧ i ≤ j)

private theorem vertOpt_step_upd {n minIdxBase edgeBase k : ℕ} {es : List (IndexedEdge n)}
    (hk : k < es.length) (hne_uv : (es[k]'hk).u ≠ (es[k]'hk).v)
    {mem₁ mem₂ : ℕ → ℕ}
    (hin : HoldsIndexedEdges edgeBase es mem₁)
    {z : Fin n} (hopt : vertOpt minIdxBase k es mem₁ z)
    (hinc_z : (es[k]'hk).u = z ∨ (es[k]'hk).v = z)
    (hm_upd : mem₁ (minIdxBase + z.val) = es.length → mem₂ (minIdxBase + z.val) = k)
    (hlt_upd : mem₁ (minIdxBase + z.val) ≠ es.length →
      ((es[k]'hk).weight < mem₁ (edgeBase + 4 * mem₁ (minIdxBase + z.val) + 2) →
        mem₂ (minIdxBase + z.val) = k) ∧
      (¬ (es[k]'hk).weight < mem₁ (edgeBase + 4 * mem₁ (minIdxBase + z.val) + 2) →
        mem₂ (minIdxBase + z.val) = mem₁ (minIdxBase + z.val))) :
    vertOpt minIdxBase (k + 1) es mem₂ z := by
  rcases hopt with ⟨hm_z, hnone⟩ | ⟨i, hi, hl, heq, hne_i, hinc_i, hbest⟩
  · refine .inr ⟨k, Nat.lt_succ_self k, hk, hm_upd hm_z, hne_uv, hinc_z,
        fun j hj _ hne_j hinc_j => ?_⟩
    by_cases hjk : j = k
    · subst j; exact .inr ⟨rfl, le_rfl⟩
    · have h0 := hnone j hj (by omega) hne_j; exact hinc_j.elim (absurd · h0.1) (absurd · h0.2)
  · have him : mem₁ (minIdxBase + z.val) ≠ es.length := by omega
    have hwt_cur : mem₁ (edgeBase + 4 * mem₁ (minIdxBase + z.val) + 2) = (es[i]'hl).weight :=
      heq ▸ (hin i hl).2.2.1
    by_cases hlt_w : (es[k]'hk).weight < (es[i]'hl).weight
    · refine .inr ⟨k, Nat.lt_succ_self k, hk, (hlt_upd him).1 (hwt_cur ▸ hlt_w),
        hne_uv, hinc_z, fun j hj _ hne_j hinc_j => ?_⟩
      by_cases hjk : j = k
      · subst j; exact .inr ⟨rfl, le_rfl⟩
      · have := hbest j hj (by omega) hne_j hinc_j; omega
    · refine .inr ⟨i, by omega, hl, ((hlt_upd him).2 (hwt_cur ▸ hlt_w)).trans heq,
        hne_i, hinc_i, fun j hj _ hne_j hinc_j => ?_⟩
      by_cases hjk : j = k
      · subst j; omega
      · exact hbest j hj (by omega) hne_j hinc_j

private theorem vertOpt.congr {n minIdxBase k : ℕ} {es : List (IndexedEdge n)}
    {m₁ m₂ : ℕ → ℕ} {x : Fin n} (heq : m₂ (minIdxBase + x.val) = m₁ (minIdxBase + x.val))
    (h : vertOpt minIdxBase k es m₁ x) : vertOpt minIdxBase k es m₂ x := by
  unfold vertOpt at *; rwa [heq]

private theorem vertOpt_step_skip {n minIdxBase k : ℕ} {es : List (IndexedEdge n)}
    (hk : k < es.length) {mem₁ mem₂ : ℕ → ℕ} {x : Fin n}
    (hskip : (es[k]'hk).u ≠ (es[k]'hk).v → x ≠ (es[k]'hk).u ∧ x ≠ (es[k]'hk).v)
    (heq_x : mem₂ (minIdxBase + x.val) = mem₁ (minIdxBase + x.val))
    (hopt : vertOpt minIdxBase k es mem₁ x) : vertOpt minIdxBase (k + 1) es mem₂ x := by
  rcases hopt with ⟨hm, hn⟩ | ⟨i, hi, hl, heq, hne, hinc, hb⟩
  · exact .inl ⟨heq_x.trans hm, fun j hj _ hne => by
      by_cases hjk : j = k
      · subst j; exact ⟨(hskip hne).1.symm, (hskip hne).2.symm⟩
      · exact hn j hj (by omega) hne⟩
  · exact .inr ⟨i, by omega, hl, heq_x.trans heq, hne, hinc, fun j hj _ hnej hincj => by
      by_cases hjk : j = k
      · subst j
        exact hincj.elim (fun h => absurd h.symm (hskip hnej).1)
          (fun h => absurd h.symm (hskip hnej).2)
      · exact hb j hj (by omega) hnej hincj⟩

private theorem boruvkaUpdateEnd_vertOpt {w n edgeBase minIdxBase k : ℕ}
    {es : List (IndexedEdge n)} {t : Memory.State} (z : Fin n)
    (hk : k < es.length) (hne_uv : (es[k]'hk).u ≠ (es[k]'hk).v)
    (hinc_z : (es[k]'hk).u = z ∨ (es[k]'hk).v = z)
    (h16 : Fits w 16) (hwt : Memory.WellFormed w t)
    (hin_t : HoldsIndexedEdges edgeBase es t.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ minIdxBase)
    (hmin_lt : minIdxBase + n ≤ t.frontier)
    (hopt_z : vertOpt minIdxBase k es t.mem z) :
    ∃ t' : Memory.State,
      Memory.FramedTriple w t
        (boruvkaUpdateEnd ((edgeBase, minIdxBase, es.length), (k, (es[k]'hk).weight, z.val)))
        3 (Set.Ico (minIdxBase + z.val) (minIdxBase + z.val + 1))
        (fun r' s' => r' = () ∧ s' = t') ∧
      t'.frontier = t.frontier ∧ Memory.WellFormed w t' ∧
      (∀ a < t.frontier, a ≠ minIdxBase + z.val → t'.mem a = t.mem a) ∧
      HoldsIndexedEdges edgeBase es t'.mem ∧
      vertOpt minIdxBase (k + 1) es t'.mem z := by
  have hz := z.isLt
  have hcur : t.mem (minIdxBase + z.val) ≠ es.length →
      edgeBase + 4 * t.mem (minIdxBase + z.val) + 2 < t.frontier := fun hne =>
    hopt_z.elim (fun h => absurd h.1 hne) fun ⟨_, _, _, heq, _⟩ => by rw [heq]; omega
  obtain ⟨⟨⟩, t', -, -, hft, hmod, ⟨hfr, hm, hlt⟩, hwf'⟩ :=
    (boruvkaUpdateEnd_ft (m := es.length) (k := k) (x := z.val) h16 hwt (by fits) (by fits)
      ((hin_t k hk).2.2.1 ▸ hwt.mem_fits _) (by omega) hcur).2.exists_eq
  have hne : ∀ a < t.frontier, a ≠ minIdxBase + z.val → t'.mem a = t.mem a :=
    fun a ha hna => hmod.mem_eq_of_not_mem ha (by region_omega)
  exact ⟨t', hft, hfr, hwf', hne, hin_t.of_modifies_Ico hmod (by omega) (by omega),
    vertOpt_step_upd hk hne_uv hin_t hopt_z hinc_z hm hlt⟩

private theorem boruvkaMin_iter_spec {w n edgeBase minIdxBase : ℕ}
    {es : List (IndexedEdge n)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ minIdxBase)
    (hmin_lt : minIdxBase + n ≤ s.frontier)
    (hfit_m1 : Fits w (es.length + 1))
    (hinit : ∀ x : Fin n, s.mem (minIdxBase + x.val) = es.length) :
    let S := Set.Ico minIdxBase (minIdxBase + n)
    iterationSafe boruvkaMinStep boruvkaMinStepSafe w (edgeBase, minIdxBase, es.length)
      es.length 0 s ∧
    Memory.FramedTriple w s (iterate boruvkaMinStep (edgeBase, minIdxBase, es.length) es.length 0)
      (9 * es.length) S fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        ∀ x : Fin n, vertOpt minIdxBase es.length es s'.mem x := by
  let S := Set.Ico minIdxBase (minIdxBase + n)
  let inv (k st : ℕ) (t : Memory.State) : Prop :=
    st = k ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    HoldsIndexedEdges edgeBase es t.mem ∧ ∀ x : Fin n, vertOpt minIdxBase k es t.mem x
  refine Memory.FramedTriple.iterate (S := S) (c := 9) inv
    ⟨rfl, rfl, hwf, hin, fun x => .inl ⟨hinit x, fun _ _ h0 => absurd h0 (Nat.not_lt_zero _)⟩⟩
    (fun k hk st t ⟨hst_eq, htfr, hwt, hin_t, hopt⟩ _ => ?_)
    fun _ _ ⟨_, hfr, hwf', _, hopt'⟩ _ => ⟨hfr, hwf', hopt'⟩
  subst st
  obtain ⟨hu, hv, hw, _⟩ := hin_t k hk
  let ek := es[k]'hk
  have hcur_bound : ∀ x : Fin n, t.mem (minIdxBase + x.val) ≠ es.length →
      edgeBase + 4 * t.mem (minIdxBase + x.val) + 2 < t.frontier := fun x hne =>
    (hopt x).elim (fun h => absurd h.1 hne) fun ⟨_, _, _, heq, _⟩ => by rw [heq, htfr]; omega
  have hsafe : boruvkaMinStepSafe w ((edgeBase, minIdxBase, es.length), k) t := by
    dsimp only [boruvkaMinStepSafe]
    refine ⟨h16, by fits, by fits, by rw [htfr]; omega, fun _ => ?_⟩
    rw [hu, hv]
    exact ⟨by rw [htfr]; omega, by rw [htfr]; omega, hcur_bound ek.u, hcur_bound ek.v⟩
  have hft : Memory.FramedTriple w t (boruvkaMinStep ((edgeBase, minIdxBase, es.length), k))
      9 S fun r t' => r = k + 1 ∧ t'.frontier = t.frontier ∧ Memory.WellFormed w t' ∧
        HoldsIndexedEdges edgeBase es t'.mem ∧
        ∀ x : Fin n, vertOpt minIdxBase (k + 1) es t'.mem x := by
    by_cases heq_uv : ek.u = ek.v
    · have huv : t.mem (edgeBase + 4 * k) = t.mem (edgeBase + 4 * k + 1) := by
        rw [hu, hv, heq_uv]
      unfold boruvkaMinStep
      framed_triple [huv]
      exact ⟨rfl, rfl, hwt, hin_t, fun x =>
        vertOpt_step_skip hk (fun h => absurd heq_uv h) rfl (hopt x)⟩
    · have huv : t.mem (edgeBase + 4 * k) ≠ t.mem (edgeBase + 4 * k + 1) := by
        rw [hu, hv]; exact Fin.val_ne_of_ne heq_uv
      obtain ⟨t₁, hu_eq, hfr1, hwf1, ht1_ne, hin1, hopt_u1⟩ := boruvkaUpdateEnd_vertOpt ek.u hk
        heq_uv (.inl rfl) h16 hwt hin_t hin_lt (htfr ▸ hmin_lt) (hopt ek.u)
      have hv_keep : t₁.mem (minIdxBase + ek.v.val) = t.mem (minIdxBase + ek.v.val) :=
        ht1_ne _ (by rw [htfr]; omega) (fun h => heq_uv (Fin.ext (by omega)))
      obtain ⟨t₂, hv_eq, hfr2, hwf2, ht2_ne, hin2, hopt_v2⟩ := boruvkaUpdateEnd_vertOpt ek.v hk
        heq_uv (.inr rfl) h16 hwf1 hin1 hin_lt (hfr1 ▸ htfr ▸ hmin_lt)
        ((hopt ek.v).congr hv_keep)
      unfold boruvkaMinStep
      framed_triple [huv, hu, hv, hw]
      refine ⟨rfl, hfr2.trans hfr1, hwf2, hin2, fun x => ?_⟩
      by_cases hxu : x = ek.u
      · exact hxu ▸ hopt_u1.congr (ht2_ne _ (by rw [hfr1, htfr]; omega)
          (fun h => heq_uv (Fin.ext (by omega))))
      · by_cases hxv : x = ek.v
        · exact hxv ▸ hopt_v2
        · exact vertOpt_step_skip hk (fun _ => ⟨hxu, hxv⟩)
            ((ht2_ne _ (by rw [hfr1, htfr]; omega) (fun h => hxv (Fin.ext (by omega)))).trans
              (ht1_ne _ (by rw [htfr]; omega) (fun h => hxu (Fin.ext (by omega))))) (hopt x)
  exact ⟨hsafe, hft.mono le_rfl fun _ _ ⟨hres, hfr', hwf', hin', hopt'⟩ =>
    ⟨hres, hfr'.trans htfr, hwf', hin', hopt'⟩⟩

/-- Computes for each vertex `x < g.numVertices` the index `< g.numEdges` of its lightest
incident non-loop edge (tie-broken by smallest index), or `g.numEdges` if none exists. -/
def boruvkaMinProg (g : GraphSlice) : Memory.Prog ℕ := do
  let minIdxBlk ← Memory.allocBlockDirty g.numVertices
  let _ ← fillConstProg minIdxBlk.base g.numEdges g.numVertices
  let _ ← iterate boruvkaMinStep (g.edgeBase, minIdxBlk.base, g.numEdges) g.numEdges 0
  pure minIdxBlk.base

private theorem boruvkaMinProg_aux {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (n + 1))) :
    let minIdxBase := s.frontier
    let s₁ : Memory.State := ⟨s.mem, minIdxBase + n⟩
    let s₂ := (Memory.spec 0).clientState s₁ (fillConstProg minIdxBase es.length n)
    iterationSafe boruvkaMinStep boruvkaMinStepSafe w (edgeBase, minIdxBase, es.length)
      es.length 0 s₂ ∧
    Memory.FramedTriple w s (boruvkaMinProg ⟨n, es.length, edgeBase⟩) (9 * es.length + n + 1) ∅
      fun minIdxBase s' => minIdxBase = s.frontier ∧ s'.frontier = s.frontier + n ∧
        Memory.WellFormed w s' ∧ ∀ x : Fin n, vertOpt minIdxBase es.length es s'.mem x := by
  let minIdxBase := s.frontier
  let s₁ : Memory.State := ⟨s.mem, minIdxBase + n⟩
  have hfit_m1 : Fits w (es.length + 1) := fits_edges_succ h16 hin_lt hfit
  have hfill_ft := fillConstProg_spec (s := s₁) (base := minIdxBase) (val := es.length)
    (count := n) ⟨by dsimp only [s₁, minIdxBase]; fits, hwf.mem_fits⟩ (by fits) (by fits) le_rfl
  obtain ⟨_, s₂, -, hs2_eq, hfill_eq, hmod_fill, hfr_fill, hwf₂, hvals_fill⟩ := hfill_ft.exists_eq
  have hin₂ : HoldsIndexedEdges edgeBase es s₂.mem :=
    hin.of_modifies_Ico (s := s₁) hmod_fill hin_lt (by dsimp only [s₁, minIdxBase]; omega)
  have hiter := boruvkaMin_iter_spec h16 hwf₂ hin₂ hin_lt (by rw [hfr_fill])
    hfit_m1 fun x => hvals_fill x.val x.isLt
  obtain ⟨_, s', -, -, hiter_eq, -, hsfr', hwf', hopt'⟩ := hiter.2.exists_eq
  refine ⟨hs2_eq ▸ hiter.1, ?_⟩
  apply Memory.FramedTriple.drop_fresh
  unfold boruvkaMinProg
  framed_triple
  exact ⟨rfl, hsfr'.trans hfr_fill, hwf', hopt'⟩

/-- Uniform `Realizes .exact` certificate for `boruvkaMinProg` with `work = 0`. -/
theorem realizes_boruvkaMinProg : Realizes .exact
    boruvkaMinProg WordEncoding.encode WordEncoding.encode
    (fun w g s => Fits w 16 ∧ g.edgeBase + 4 * g.numEdges ≤ s.frontier ∧
      Fits w (s.frontier + (g.numVertices + 1)) ∧
      ∀ j < g.numEdges,
        s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
        s.mem (g.edgeBase + 4 * j + 1) < g.numVertices)
    (fun _ _ => 0) := by
  have hraw : Realizes .exact boruvkaMinProg WordEncoding.encode WordEncoding.encode
      (fun w g s =>
        let minIdxBase := s.frontier
        let s₁ : Memory.State := ⟨s.mem, minIdxBase + g.numVertices⟩
        let s₂ := (Memory.spec 0).clientState s₁ (fillConstProg minIdxBase g.numEdges g.numVertices)
        iterationSafe boruvkaMinStep boruvkaMinStepSafe w
          (g.edgeBase, minIdxBase, g.numEdges) g.numEdges 0 s₂)
      (fun _ _ => 0) := by
    unfold boruvkaMinProg
    realize [realizes_allocBlockDirty, realizes_fillConstProg, realizes_boruvkaMinStep]
    · exact le_rfl
    · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  refine hraw.consequence (fun w g s _ hmem ⟨h16, hin_lt, hfit, hedges⟩ => ?_)
    (fun _ _ => le_rfl)
  obtain ⟨es, hlen, hin⟩ := exists_indexedEdges_of_mem_lt hedges
  have haux := boruvkaMinProg_aux h16 hmem hin (by rw [hlen]; exact hin_lt) hfit
  rw [← hlen]
  exact haux.1

/-- Framed specification for `boruvkaMinProg`: allocates a length-`n` array at `s.frontier`
recording each vertex's minimum-weight non-loop incident edge index (or `es.length`), leaving all
cells below `s.frontier` untouched, in at most `9 * es.length + n + 1` memory operations. -/
theorem boruvkaMinProg_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (n + 1))) :
    Memory.FramedTriple w s (boruvkaMinProg ⟨n, es.length, edgeBase⟩)
      (9 * es.length + n + 1) ∅ fun minIdxBase s' =>
        minIdxBase = s.frontier ∧
        s'.frontier = s.frontier + n ∧
        Memory.WellFormed w s' ∧
        ∀ x : Fin n,
          (s'.mem (minIdxBase + x.val) = es.length ∧
            ∀ j : Fin es.length, (es[j.val]).u ≠ (es[j.val]).v →
              (es[j.val]).u ≠ x ∧ (es[j.val]).v ≠ x) ∨
          ∃ idx : Fin es.length, s'.mem (minIdxBase + x.val) = idx.val ∧
            (es[idx.val]).u ≠ (es[idx.val]).v ∧
            ((es[idx.val]).u = x ∨ (es[idx.val]).v = x) ∧
            ∀ j : Fin es.length, (es[j.val]).u ≠ (es[j.val]).v →
              ((es[j.val]).u = x ∨ (es[j.val]).v = x) →
              (es[idx.val]).weight < (es[j.val]).weight ∨
                ((es[idx.val]).weight = (es[j.val]).weight ∧ idx.val ≤ j.val) :=
  (boruvkaMinProg_aux h16 hwf hin hin_lt hfit).2.mono le_rfl fun _ _ ⟨h1, h2, h3, hopt⟩ =>
    ⟨h1, h2, h3, fun x => match hopt x with
      | .inl ⟨heq, hnone⟩ => .inl ⟨heq, fun j => hnone j.val j.isLt j.isLt⟩
      | .inr ⟨i, hi, _, heq, hne, hinc, hbest⟩ =>
        .inr ⟨⟨i, hi⟩, heq, hne, hinc, fun j => hbest j.val j.isLt j.isLt⟩⟩

/-! ## Deduplicated Selection Materialization (`boruvkaSelectProg`) -/

private abbrev CollectCfg := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev CollectState := ℕ × ℕ

private def boruvkaCollectStep : CollectCfg × CollectState → Memory.Prog CollectState
  | ((edgeBase, minIdxBase, usedBase, selBase, numEdges), (vertIdx, selLen)) => do
    let idx ← Memory.read (minIdxBase + vertIdx)
    if idx < numEdges then do
      let flag ← Memory.read (usedBase + idx)
      if flag = 0 then do
        Memory.write (usedBase + idx) 1
        Memory.copy (edgeBase + 4 * idx) (selBase + 4 * selLen) 4
        pure (vertIdx + 1, selLen + 1)
      else
        pure (vertIdx + 1, selLen)
    else
      pure (vertIdx + 1, selLen)

private def boruvkaCollectStepSafe (w : ℕ) : CollectCfg × CollectState → Memory.State → Prop
  | ((edgeBase, minIdxBase, usedBase, selBase, numEdges), (vertIdx, selLen)), s =>
    Fits w 16 ∧ Fits w numEdges ∧ Fits w (vertIdx + 1) ∧ Fits w (selLen + 1) ∧
    minIdxBase + vertIdx < s.frontier ∧
    (s.mem (minIdxBase + vertIdx) < numEdges →
      usedBase + s.mem (minIdxBase + vertIdx) < s.frontier ∧
      (s.mem (usedBase + s.mem (minIdxBase + vertIdx)) = 0 →
        edgeBase + 4 * s.mem (minIdxBase + vertIdx) + 3 < s.frontier ∧
        selBase + 4 * selLen + 3 < s.frontier))

private theorem realizes_boruvkaCollectStep : Realizes .exact
    boruvkaCollectStep WordEncoding.encode WordEncoding.encode
    boruvkaCollectStepSafe (fun _ _ => 0) := by
  unfold boruvkaCollectStep
  realize [realizes_copy]
  all_goals
    rcases d with ⟨⟨edgeBase, minIdxBase, usedBase, selBase, numEdges⟩, vertIdx, selLen⟩
    dsimp only [boruvkaCollectStepSafe] at *
    obtain ⟨h16, hm, hu1, hsl1, hmin_lt, hguard⟩ := h
    first
    | (have hg := hguard (by assumption)
       have hc2 := hg.2 (by assumption)
       omega)
    | (have hg := hguard (by assumption)
       fits)
    | fits

private structure BoruvkaCollectInv (w n m edgeBase minIdxBase usedBase selBase : ℕ)
    (s : Memory.State) (k : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop where
  vert_eq : st.1 = k
  sel_le : st.2 ≤ k
  k_le : k ≤ n
  frontier_eq : t.frontier = s.frontier
  wf : Memory.WellFormed w t
  used_bit : ∀ j < m, t.mem (usedBase + j) = 0 ∨ t.mem (usedBase + j) = 1
  below_eq : ∀ a < usedBase, t.mem a = s.mem a
  sel_exists : ∃ selIdxs : List (Fin m),
    selIdxs.length = st.2 ∧ selIdxs.Nodup ∧
    (∀ i (hi : i < selIdxs.length), ∀ q < 4,
      t.mem (selBase + 4 * i + q) = s.mem (edgeBase + 4 * selIdxs[i].val + q)) ∧
    (∀ idx : Fin m, idx ∈ selIdxs ↔ t.mem (usedBase + idx.val) = 1) ∧
    (∀ idx ∈ selIdxs, ∃ x < k, s.mem (minIdxBase + x) = idx.val) ∧
    ∀ x < k, ∀ hlt : s.mem (minIdxBase + x) < m,
      (⟨s.mem (minIdxBase + x), hlt⟩ : Fin m) ∈ selIdxs

private theorem BoruvkaCollectInv.skip {w n m edgeBase minIdxBase usedBase selBase k selLen : ℕ}
    {s t : Memory.State} (hk : k < n)
    (hinv : BoruvkaCollectInv w n m edgeBase minIdxBase usedBase selBase s k (k, selLen) t)
    (hk_cov : ∀ {selIdxs : List (Fin m)},
      (∀ idx : Fin m, idx ∈ selIdxs ↔ t.mem (usedBase + idx.val) = 1) →
      ∀ hlt : s.mem (minIdxBase + k) < m, (⟨s.mem (minIdxBase + k), hlt⟩ : Fin m) ∈ selIdxs) :
    BoruvkaCollectInv w n m edgeBase minIdxBase usedBase selBase s (k + 1) (k + 1, selLen) t :=
  let ⟨selIdxs, hsl_len, hnd, hvals, hused_iff, hsrc, hcov⟩ := hinv.sel_exists
  ⟨rfl, Nat.le_succ_of_le hinv.sel_le, hk, hinv.frontier_eq, hinv.wf, hinv.used_bit, hinv.below_eq,
    selIdxs, hsl_len, hnd, hvals, hused_iff,
    fun id' hid' => let ⟨x, hx, hmx⟩ := hsrc id' hid'; ⟨x, Nat.lt_succ_of_lt hx, hmx⟩,
    fun x hx hlt => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx)).elim (hcov x · hlt)
      (fun h => h ▸ hk_cov hused_iff (h ▸ hlt))⟩

private theorem boruvkaCollect_iter_word_spec {w n m edgeBase minIdxBase usedBase selBase : ℕ}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hmin_lt : minIdxBase + n ≤ s.frontier)
    (hused_lt : usedBase + m ≤ s.frontier)
    (hused_disj_in : edgeBase + 4 * m ≤ usedBase)
    (hused_disj_min : minIdxBase + n ≤ usedBase)
    (hused_init : ∀ j < m, s.mem (usedBase + j) = 0)
    (hsel_lt : selBase + 4 * n ≤ s.frontier)
    (hsel_disj_used : usedBase + m ≤ selBase)
    (hsel_disj_in : edgeBase + 4 * m ≤ selBase)
    (hfit_n1 : Fits w (n + 1)) (hfit_m1 : Fits w (m + 1)) :
    let cfg : CollectCfg := ⟨edgeBase, minIdxBase, usedBase, selBase, m⟩
    let S := Set.Ico usedBase (usedBase + m) ∪ Set.Ico selBase (selBase + 4 * n)
    iterationSafe boruvkaCollectStep boruvkaCollectStepSafe w cfg n (0, 0) s ∧
    Memory.FramedTriple w s (iterate boruvkaCollectStep cfg n (0, 0)) (11 * n) S fun res s' =>
      res.1 = n ∧ res.2 ≤ n ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      ∃ selIdxs : List (Fin m),
        selIdxs.length = res.2 ∧
        selIdxs.Nodup ∧
        (∀ i (hi : i < selIdxs.length), ∀ q < 4,
          s'.mem (selBase + 4 * i + q) = s.mem (edgeBase + 4 * selIdxs[i].val + q)) ∧
        (∀ idx ∈ selIdxs, ∃ x < n, s.mem (minIdxBase + x) = idx.val) ∧
        ∀ x < n, ∀ hlt : s.mem (minIdxBase + x) < m,
          (⟨s.mem (minIdxBase + x), hlt⟩ : Fin m) ∈ selIdxs := by
  let cfg : CollectCfg := ⟨edgeBase, minIdxBase, usedBase, selBase, m⟩
  let S := Set.Ico usedBase (usedBase + m) ∪ Set.Ico selBase (selBase + 4 * n)
  let inv := BoruvkaCollectInv w n m edgeBase minIdxBase usedBase selBase s
  have hinv0 : inv 0 (0, 0) s :=
    ⟨rfl, Nat.zero_le 0, Nat.zero_le n, rfl, hwf, fun j hj => .inl (hused_init j hj),
      fun _ _ => rfl, [], rfl, List.nodup_nil, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun idx => ⟨fun h => (by cases h), fun h => by have := hused_init idx.val idx.isLt; omega⟩,
      fun _ h => (by cases h), fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
  refine Memory.FramedTriple.iterate (S := S) (c := 11) inv hinv0 (fun k hk st t hinv _ => ?_)
    fun _ _ hinv _ =>
      let ⟨selIdxs, hsl_len, hnd, hvals, _, hsrc, hcov⟩ := hinv.sel_exists
      ⟨hinv.vert_eq, hinv.sel_le, hinv.frontier_eq, hinv.wf,
        selIdxs, hsl_len, hnd, hvals, hsrc, hcov⟩
  rcases st with ⟨u_st, selLen⟩
  have hu_eq : u_st = k := hinv.vert_eq
  subst u_st
  have hsl_le := hinv.sel_le
  have htfr := hinv.frontier_eq
  have hidx_eq : t.mem (minIdxBase + k) = s.mem (minIdxBase + k) := hinv.below_eq _ (by omega)
  let idx := s.mem (minIdxBase + k)
  refine ⟨by
    dsimp only [boruvkaCollectStepSafe, cfg]
    refine ⟨h16, by fits, by fits, by fits, by rw [htfr]; omega, fun hlt => ?_⟩
    rw [hidx_eq] at hlt ⊢
    exact ⟨by rw [htfr]; omega, fun _ => ⟨by rw [htfr]; omega, by rw [htfr]; omega⟩⟩, ?_⟩
  by_cases hlt_m : idx < m
  · by_cases hflag0 : t.mem (usedBase + idx) = 0
    · let t₁ : Memory.State := ⟨Function.update t.mem (usedBase + idx) 1, t.frontier⟩
      have hwf_t1 : Memory.WellFormed w t₁ :=
        hinv.wf.step (o := .write (usedBase + idx) 1) ⟨by rw [htfr]; omega, by fits⟩
      obtain ⟨_, t₂, -, -, hcopy_eq, hmod_c, ⟨htfr₂, hvals₂⟩, hwf₂⟩ :=
        ((Memory.FramedTriple.copy (.inl (by omega)) (by wram_omega [htfr])
          (by wram_omega [htfr]) (fun _ _ => hwf_t1.mem_fits _)
          (Q := fun _ s' => s'.frontier = t₁.frontier ∧ ∀ q < 4,
            s'.mem (selBase + 4 * selLen + q) = t₁.mem (edgeBase + 4 * idx + q))
          ⟨rfl, fun q hq => ArrayCopy.copyPrefix_read hq⟩).wellFormed hwf_t1).exists_eq
      unfold boruvkaCollectStep
      framed_triple [cfg, idx, hidx_eq, hlt_m, hflag0]
      let idxFin : Fin m := ⟨idx, hlt_m⟩
      obtain ⟨selIdxs, hsl_len, hnd, hsel_vals, hused_iff, hsrc, hcov⟩ := hinv.sel_exists
      have ht2_t1 {a} (ha : a < selBase + 4 * selLen) :
          t₂.mem a = Function.update t.mem (usedBase + idx) 1 a :=
        hmod_c.mem_eq_of_not_mem (by dsimp only [t₁]; wram_omega [htfr]) (by region_omega)
      refine ⟨rfl, Nat.succ_le_succ hsl_le, hk, htfr₂.trans htfr, hwf₂,
        fun j hj => by
          rw [ht2_t1 (by omega)]
          by_cases hji : j = idx
          · subst hji; update_simp; exact .inr rfl
          · update_simp; exact hinv.used_bit j hj,
        fun a ha => by rw [ht2_t1 (by omega)]; update_simp; exact hinv.below_eq a ha,
        selIdxs ++ [idxFin], by simp [hsl_len],
        List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun _ ha _ hb hab => by
          have := (hused_iff idxFin).mp (List.mem_singleton.mp hb ▸ hab ▸ ha); wram_omega⟩,
        fun i hi q hq => by
          rw [List.length_append, List.length_singleton, hsl_len] at hi
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hil | rfl
          · rw [List.getElem_append_left (hsl_len ▸ hil), ht2_t1 (by omega)]
            update_simp; exact hsel_vals i (hsl_len ▸ hil) q hq
          · rw [List.getElem_append_right hsl_len.le]
            simp only [hsl_len, Nat.sub_self, List.getElem_singleton, hvals₂ q hq, t₁]
            update_simp; exact hinv.below_eq _ (by omega),
        fun id' => by
          rw [List.mem_append, List.mem_singleton, ht2_t1 (by omega)]
          by_cases hji : id'.val = idx
          · obtain rfl : id' = idxFin := Fin.ext hji; update_simp [idxFin]; simp
          · update_simp; grind [hused_iff id', Fin.ext_iff],
        fun id' hid' => (List.mem_append.mp hid').elim
          (fun h1 => let ⟨x, hx, hmx⟩ := hsrc id' h1; ⟨x, Nat.lt_succ_of_lt hx, hmx⟩)
          (fun h2 => List.mem_singleton.mp h2 ▸ ⟨k, Nat.lt_succ_self k, rfl⟩),
        fun x hx hlt => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx)).elim
          (fun h => List.mem_append_left _ (hcov x h hlt))
          (fun h => by
            subst h; exact List.mem_append_right _ (List.mem_singleton.mpr (Fin.ext rfl)))⟩
    · unfold boruvkaCollectStep
      framed_triple [cfg, idx, hidx_eq, hlt_m, hflag0]
      exact hinv.skip hk fun hused_iff hlt =>
        (hused_iff ⟨idx, hlt⟩).mpr ((hinv.used_bit idx hlt_m).resolve_left hflag0)
  · unfold boruvkaCollectStep
    framed_triple [cfg, idx, hidx_eq, hlt_m]
    exact hinv.skip hk fun _ hlt => absurd hlt hlt_m

/-- Allocates and materializes deduplicated Borůvka-selected edges in `O(m + n)` time. -/
def boruvkaSelectProg (a : BoruvkaSelectArgs) : Memory.Prog BoruvkaSelectResult := do
  let usedBlk ← Memory.allocBlock a.numEdges
  let selBlk ← Memory.allocBlockDirty (4 * a.numVertices)
  let res ← iterate boruvkaCollectStep
    ⟨a.edgeBase, a.minIdxBase, usedBlk.base, selBlk.base, a.numEdges⟩ a.numVertices (0, 0)
  pure ⟨selBlk.base, res.2⟩

private theorem boruvkaSelectProg_word_spec {w n m edgeBase minIdxBase : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin_lt : edgeBase + 4 * m ≤ s.frontier) (hmin_lt : minIdxBase + n ≤ s.frontier)
    (hfit : Fits w (s.frontier + (m + 4 * n + 1))) :
    let usedBase := s.frontier
    let selBase := usedBase + m
    let s₂ : Memory.State := ⟨clear s.mem usedBase m, selBase + 4 * n⟩
    iterationSafe boruvkaCollectStep boruvkaCollectStepSafe w
      ⟨edgeBase, minIdxBase, usedBase, selBase, m⟩ n ⟨0, 0⟩ s₂ ∧
    Memory.FramedTriple w s (boruvkaSelectProg ⟨n, m, edgeBase, minIdxBase⟩) (m + 11 * n + 2) ∅
      fun res s' =>
        res.selBase = s.frontier + m ∧ res.selCount ≤ n ∧ res.selCount ≤ m ∧
        s'.frontier = s.frontier + m + 4 * n ∧ Memory.WellFormed w s' ∧
        ∃ selIdxs : List (Fin m), selIdxs.length = res.selCount ∧ selIdxs.Nodup ∧
          (∀ i (hi : i < selIdxs.length), ∀ q < 4,
            s'.mem (res.selBase + 4 * i + q) = s.mem (edgeBase + 4 * selIdxs[i].val + q)) ∧
          (∀ idx ∈ selIdxs, ∃ x < n, s.mem (minIdxBase + x) = idx.val) ∧
          ∀ x < n, ∀ hlt : s.mem (minIdxBase + x) < m,
            (⟨s.mem (minIdxBase + x), hlt⟩ : Fin m) ∈ selIdxs := by
  let usedBase := s.frontier
  let s₁ : Memory.State := ⟨clear s.mem usedBase m, usedBase + m⟩
  let selBase := usedBase + m
  let s₂ : Memory.State := ⟨s₁.mem, selBase + 4 * n⟩
  have hs1_lt : ∀ a < s.frontier, s₁.mem a = s.mem a := fun a ha =>
    clear_of_not_owns (by dsimp only [Block.Owns]; omega)
  have hwf₁ : Memory.WellFormed w s₁ :=
    hwf.step (o := .alloc m) (show Fits w (s.frontier + m) by fits)
  have hcol := boruvkaCollect_iter_word_spec (n := n) (m := m) (edgeBase := edgeBase)
    (minIdxBase := minIdxBase) (usedBase := usedBase) (selBase := selBase) (s := s₂) h16
    ⟨by dsimp only [s₂, selBase, usedBase]; fits, hwf₁.mem_fits⟩
    (by dsimp only [s₂, selBase]; omega) (by dsimp only [s₂, selBase]; omega) hin_lt (by omega)
    (fun j hj => clear_of_owns (Block.owns_add (b := ⟨usedBase, m⟩) hj)) le_rfl le_rfl
    (by omega) (by fits) (fits_edges_succ h16 hin_lt hfit)
  obtain ⟨res, s', -, -, hcol_eq, -, _, hlen_le, hfr', hwf', selIdxs, hsl_len, hnd, hvals,
    hsrc, hcov⟩ := hcol.2.exists_eq
  refine ⟨hcol.1, Memory.FramedTriple.drop_fresh ?_⟩
  unfold boruvkaSelectProg
  framed_triple
  exact ⟨rfl, hlen_le, by
    simpa only [hsl_len, List.length_finRange] using
      (List.subperm_of_subset hnd fun i _ => List.mem_finRange i).length_le,
    hfr', hwf', selIdxs, hsl_len, hnd,
    fun i hi q hq => (hvals i hi q hq).trans (hs1_lt _ (by omega)),
    fun idx hidx => let ⟨x, hx, hmx⟩ := hsrc idx hidx
      ⟨x, hx, (hs1_lt _ (by omega)).symm.trans hmx⟩,
    fun x hx hlt => by
      have heq : s₂.mem (minIdxBase + x) = s.mem (minIdxBase + x) := hs1_lt _ (by omega)
      convert hcov x hx (heq.symm ▸ hlt) using 1
      exact Fin.ext heq.symm⟩

/-- Uniform `Realizes .exact` certificate for `boruvkaSelectProg` with `work = 0`. -/
theorem realizes_boruvkaSelectProg : Realizes .exact
    boruvkaSelectProg WordEncoding.encode WordEncoding.encode
    (fun w a s => Fits w 16 ∧ a.edgeBase + 4 * a.numEdges ≤ s.frontier ∧
      a.minIdxBase + a.numVertices ≤ s.frontier ∧
      Fits w (s.frontier + (a.numEdges + 4 * a.numVertices + 1)))
    (fun _ _ => 0) := by
  have hraw : Realizes .exact boruvkaSelectProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        let usedBlk := (Memory.spec 0).clientResult s (Memory.allocBlock a.numEdges)
        let s₁ := (Memory.spec 0).clientState s (Memory.allocBlock a.numEdges)
        let selBlk := (Memory.spec 0).clientResult s₁ (Memory.allocBlockDirty (4 * a.numVertices))
        let s₂ := (Memory.spec 0).clientState s₁ (Memory.allocBlockDirty (4 * a.numVertices))
        Fits w 4 ∧ Fits w (4 * a.numVertices) ∧
        iterationSafe boruvkaCollectStep boruvkaCollectStepSafe w
          ⟨a.edgeBase, a.minIdxBase, usedBlk.base, selBlk.base, a.numEdges⟩
          a.numVertices ⟨0, 0⟩ s₂) (fun _ _ => 0) := by
    unfold boruvkaSelectProg
    realize [realizes_allocBlock, realizes_allocBlockDirty, realizes_boruvkaCollectStep]
    · exact h.2.1
    · exact iterationSafe_imp h.2.2 (fun _ => rfl) (fun _ _ hs => hs)
  refine hraw.consequence (fun w a s _ hmem ⟨h16, hin_lt, hmin_lt, hfit⟩ =>
    ⟨by fits, by fits, (boruvkaSelectProg_word_spec h16 hmem hin_lt hmin_lt hfit).1⟩)
    (fun _ _ => le_rfl)

/-- Framed specification for `boruvkaSelectProg`: collects unique incident edges from
`minIdxBase` into a newly allocated `res.selBase` array, leaving all cells below `s.frontier`
untouched, in at most `es.length + 11 * n + 2` memory operations. -/
theorem boruvkaSelectProg_spec {w n edgeBase minIdxBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hmin_lt : minIdxBase + n ≤ s.frontier)
    (hfit : Fits w (s.frontier + (es.length + 4 * n + 1))) :
    Memory.FramedTriple w s (boruvkaSelectProg ⟨n, es.length, edgeBase, minIdxBase⟩)
      (es.length + 11 * n + 2) ∅ fun res s' =>
        res.selBase = s.frontier + es.length ∧
        res.selCount ≤ n ∧
        res.selCount ≤ es.length ∧
        s'.frontier = s.frontier + es.length + 4 * n ∧
        Memory.WellFormed w s' ∧
        ∃ selIdxs : List (Fin es.length),
          selIdxs.length = res.selCount ∧
          selIdxs.Nodup ∧
          HoldsIndexedEdges res.selBase (selIdxs.map fun i => es[i.val]) s'.mem ∧
          (∀ idx ∈ selIdxs, ∃ x : Fin n, s.mem (minIdxBase + x.val) = idx.val) ∧
          ∀ x : Fin n, ∀ hlt : s.mem (minIdxBase + x.val) < es.length,
            (⟨s.mem (minIdxBase + x.val), hlt⟩ : Fin es.length) ∈ selIdxs :=
  (boruvkaSelectProg_word_spec h16 hwf hin_lt hmin_lt hfit).2.mono le_rfl fun _ _
      ⟨hsb, hcn, hcm, hfr, hwf', selIdxs, hsl_len, hnd, hvals, hsrc, hcov⟩ =>
    ⟨hsb, hcn, hcm, hfr, hwf', selIdxs, hsl_len, hnd, hin.map_getElem_of_copy hvals,
      fun idx hidx => let ⟨x, hx, hmx⟩ := hsrc idx hidx; ⟨⟨x, hx⟩, hmx⟩,
      fun x hlt => hcov x.val x.isLt hlt⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
