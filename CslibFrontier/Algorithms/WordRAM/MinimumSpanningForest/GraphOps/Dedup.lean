/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.IndexedEdges
public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Contraction.Robust
import CslibFrontier.Algorithms.WordRAM.CountingSort
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.DedupTheory
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp

/-!
# Edge deduplication on WordRAM

Linear-time WordRAM edge normalization and deduplication over stride-4 `IndexedEdge` arrays
(`GraphSlice`), realizing `dedupSimpleEdges` in `O(m + n)` memory operations.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.dedupSimpleEdgesProg`: self-loop filter,
  stable two-pass `countingSortProg`, and min scan.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_dedupSimpleEdgesProg`,
  `dedupSimpleEdgesProg_spec`: `Realizes .exact` and `O(m + n)` framed specification matching
  `dedupSimpleEdges`.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.Kruskal (WeightedEdge)
open Cslib.Query.MinimumSpanningForest
open Cslib.Algorithms.WordRAM
  (CountingSortArgs countingSortArgsWords countingSortPure countingSortPure_perm
    countingSortPure_stable countingSortProg countingSortProg_spec realizes_countingSortProg)

private theorem holdsRecords_zero_mem {base : ℕ} {rows : List (Fin 3 → ℕ)} {mem : ℕ → ℕ}
    (hrows : HoldsRecords 3 base rows mem) (hk : 0 < rows.length) :
    mem base = rows[0] 0 ∧ mem (base + 1) = rows[0] 1 ∧ mem (base + 2) = rows[0] 2 :=
  ⟨by simpa using hrows 0 hk ⟨0, by decide⟩,
   by simpa using hrows 0 hk ⟨1, by decide⟩,
   by simpa using hrows 0 hk ⟨2, by decide⟩⟩

/-! ## Pass 1: Edge normalization and self-loop filtering (`dedupPrepStep`) -/

private structure DedupPrepEnv where
  edgeBase : ℕ
  normBase : ℕ

private word_enc_structure encDedupPrepEnv : DedupPrepEnv where
  edgeBase : wordWords,
  normBase : wordWords

private instance : WordEncoding DedupPrepEnv := ⟨2, encDedupPrepEnv⟩

private structure DedupPrepState where
  idx : ℕ
  outCount : ℕ

private word_enc_structure encDedupPrepState : DedupPrepState where
  idx : wordWords,
  outCount : wordWords

private instance : WordEncoding DedupPrepState := ⟨2, encDedupPrepState⟩

private def dedupPrepStep (x : DedupPrepEnv × DedupPrepState) : Memory.Prog DedupPrepState := do
  let env := x.1
  let st := x.2
  let u ← Memory.read (env.edgeBase + 4 * st.idx)
  let v ← Memory.read (env.edgeBase + 4 * st.idx + 1)
  if u = v then
    pure ⟨st.idx + 1, st.outCount⟩
  else if u < v then do
    Memory.write (env.normBase + 3 * st.outCount) u
    Memory.write (env.normBase + 3 * st.outCount + 1) v
    Memory.write (env.normBase + 3 * st.outCount + 2) st.idx
    pure ⟨st.idx + 1, st.outCount + 1⟩
  else do
    Memory.write (env.normBase + 3 * st.outCount) v
    Memory.write (env.normBase + 3 * st.outCount + 1) u
    Memory.write (env.normBase + 3 * st.outCount + 2) st.idx
    pure ⟨st.idx + 1, st.outCount + 1⟩

private def dedupPrepStepSafe (w : ℕ) (x : DedupPrepEnv × DedupPrepState)
    (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (x.2.idx + 1) ∧ Fits w (x.2.outCount + 1) ∧
    x.1.edgeBase + 4 * x.2.idx + 1 < s.frontier ∧
    x.1.normBase + 3 * x.2.outCount + 2 < s.frontier

private theorem realizes_dedupPrepStep : Realizes .exact
    dedupPrepStep (appendWords encDedupPrepEnv encDedupPrepState) encDedupPrepState
    dedupPrepStepSafe (fun _ _ => 0) := by
  unfold dedupPrepStep
  realize
  all_goals
    rcases h with ⟨h16, h1, h2, h3, h4⟩
    fits

private theorem holdsRecords_append_triple {normBase a b idx : ℕ} {rows : List (Fin 3 → ℕ)}
    {mem : ℕ → ℕ} (hrows : HoldsRecords 3 normBase rows mem) :
    HoldsRecords 3 normBase (rows ++ [![a, b, idx]])
      (Function.update (Function.update (Function.update mem (normBase + 3 * rows.length) a)
        (normBase + 3 * rows.length + 1) b) (normBase + 3 * rows.length + 2) idx) :=
  HoldsRecords.append_iff.2 ⟨hrows.congr fun _ _ _ => by update_simp,
    HoldsRecords.singleton fun ⟨j, hj⟩ => by
      rcases j with _ | _ | _ | j <;> first | exact absurd hj (by omega) | update_simp⟩

private theorem dedupPrep_framed {w n edgeBase normBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hnorm_lt : normBase + 3 * es.length ≤ s.frontier)
    (hdisj : edgeBase + 4 * es.length ≤ normBase)
    (hfit_m1 : Fits w (es.length + 1)) :
    let prog := iterate dedupPrepStep ⟨edgeBase, normBase⟩ es.length ⟨0, 0⟩
    iterationSafe dedupPrepStep dedupPrepStepSafe w ⟨edgeBase, normBase⟩ es.length ⟨0, 0⟩ s ∧
    Memory.FramedTriple w s prog (5 * es.length)
      (Set.Ico normBase (normBase + 3 * es.length)) fun res s' =>
        res = ⟨es.length, (prepRows es es.length).length⟩ ∧
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        HoldsRecords 3 normBase (prepRows es es.length) s'.mem := by
  let m := es.length; let S := Set.Ico normBase (normBase + 3 * m)
  let inv (i : ℕ) (st : DedupPrepState) (t : Memory.State) : Prop :=
    i ≤ m ∧ st = ⟨i, (prepRows es i).length⟩ ∧ t.frontier = s.frontier ∧
    Memory.WellFormed w t ∧ HoldsIndexedEdges edgeBase es t.mem ∧
    HoldsRecords 3 normBase (prepRows es i) t.mem
  refine Memory.FramedTriple.iterate (S := S) inv
    ⟨Nat.zero_le m, rfl, rfl, hwf, hin, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun i hi st t ⟨hi_le, hst_eq, htfr, hwt, hin_t, hrows⟩ _ => ?_)
    fun _ _ ⟨_, hres, hfr, hwf', _, hrows'⟩ _ => ⟨hres, hfr, hwf', hrows'⟩
  subst hst_eq
  have hplen := prepRows_length_le es i; obtain ⟨hu, hv, _, _⟩ := hin_t i hi
  have hfu : Fits w es[i].u.val := hu ▸ hwt.mem_fits _
  have hfv : Fits w es[i].v.val := hv ▸ hwt.mem_fits _
  have hm : m = es.length := rfl
  have hsafe : dedupPrepStepSafe w (⟨edgeBase, normBase⟩, ⟨i, (prepRows es i).length⟩) t :=
    ⟨h16, show Fits w (i + 1) by fits, show Fits w ((prepRows es i).length + 1) by fits,
      by rw [htfr]; dsimp only [m] at *; omega, by rw [htfr]; dsimp only [m] at *; omega⟩
  have hft_step : Memory.FramedTriple w t
      (dedupPrepStep (⟨edgeBase, normBase⟩, ⟨i, (prepRows es i).length⟩)) 5 S fun res t' =>
        res = ⟨i + 1, (prepRows es (i + 1)).length⟩ ∧ t'.frontier = s.frontier ∧
        HoldsRecords 3 normBase (prepRows es (i + 1)) t'.mem := by
    have hsucc := prepRows_succ es hi
    unfold dedupPrepStep
    by_cases huv : es[i].u.val = es[i].v.val
    · have hrows_eq : prepRows es (i + 1) = prepRows es i := by rw [hsucc]; simp [Fin.ext huv]
      framed_walk [hu, hv, ite_eq_left huv]
      exact ⟨by rw [hrows_eq], htfr, hrows_eq ▸ hrows⟩
    · have hne_u : es[i].u ≠ es[i].v := fun h => huv (congrArg Fin.val h)
      by_cases huv_lt : es[i].u.val < es[i].v.val
      · have hrows_eq :
            prepRows es (i + 1) = prepRows es i ++ [![es[i].u.val, es[i].v.val, i]] := by
          rw [hsucc]; simp [hne_u, edgeRow, edgePairNat, huv_lt]
        framed_walk [hu, hv, ite_eq_right huv, ite_eq_left huv_lt]
        exact ⟨by simp [hrows_eq], htfr, hrows_eq ▸ holdsRecords_append_triple hrows⟩
      · have hrows_eq :
            prepRows es (i + 1) = prepRows es i ++ [![es[i].v.val, es[i].u.val, i]] := by
          rw [hsucc]; simp [hne_u, edgeRow, edgePairNat, huv_lt]
        framed_walk [hu, hv, ite_eq_right huv, ite_eq_right huv_lt]
        exact ⟨by simp [hrows_eq], htfr, hrows_eq ▸ holdsRecords_append_triple hrows⟩
  exact ⟨hsafe, (hft_step.wellFormed hwt).weaken subset_rfl
    fun _ _ ⟨⟨hres, ht'fr, ht'rows⟩, ht'wf⟩ hmod_step =>
      ⟨by omega, hres, ht'fr, ht'wf,
        hin_t.of_modifies_Ico hmod_step hdisj (by rw [htfr]; exact hin_lt), ht'rows⟩⟩

/-! ## Pass 2: Scanning pair-sorted triples (`dedupScanStep`, `dedupSortedProg`) -/

private structure DedupScanEnv where
  edgeBase : ℕ
  sortedBase : ℕ
  outBase : ℕ

private word_enc_structure encDedupScanEnv : DedupScanEnv where
  edgeBase : wordWords,
  sortedBase : wordWords,
  outBase : wordWords

private instance : WordEncoding DedupScanEnv := ⟨3, encDedupScanEnv⟩

private structure DedupScanState where
  idx : ℕ
  curA : ℕ
  curB : ℕ
  bestIdx : ℕ
  bestWeight : ℕ
  outCount : ℕ

private word_enc_structure encDedupScanState : DedupScanState where
  idx : wordWords,
  curA : wordWords,
  curB : wordWords,
  bestIdx : wordWords,
  bestWeight : wordWords,
  outCount : wordWords

private instance : WordEncoding DedupScanState := ⟨6, encDedupScanState⟩

private def dedupScanStep (x : DedupScanEnv × DedupScanState) : Memory.Prog DedupScanState := do
  let env := x.1
  let st := x.2
  let a ← Memory.read (env.sortedBase + 3 * st.idx)
  let b ← Memory.read (env.sortedBase + 3 * st.idx + 1)
  let idx ← Memory.read (env.sortedBase + 3 * st.idx + 2)
  let wEdge ← Memory.read (env.edgeBase + 4 * idx + 2)
  if a = st.curA then
    if b = st.curB then
      if wEdge < st.bestWeight then
        pure ⟨st.idx + 1, st.curA, st.curB, idx, wEdge, st.outCount⟩
      else
        pure ⟨st.idx + 1, st.curA, st.curB, st.bestIdx, st.bestWeight, st.outCount⟩
    else do
      copyIndexedEdge ⟨env.edgeBase, env.outBase, st.bestIdx, st.outCount⟩
      pure ⟨st.idx + 1, a, b, idx, wEdge, st.outCount + 1⟩
  else do
    copyIndexedEdge ⟨env.edgeBase, env.outBase, st.bestIdx, st.outCount⟩
    pure ⟨st.idx + 1, a, b, idx, wEdge, st.outCount + 1⟩

private def dedupScanStepSafe (w : ℕ) (x : DedupScanEnv × DedupScanState)
    (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (x.2.idx + 1) ∧ Fits w (x.2.outCount + 1) ∧
    x.1.sortedBase + 3 * x.2.idx + 2 < s.frontier ∧
    x.1.edgeBase + 4 * x.2.bestIdx + 4 ≤ s.frontier ∧
    x.1.outBase + 4 * x.2.outCount + 4 ≤ s.frontier ∧
    x.1.edgeBase + 4 * s.mem (x.1.sortedBase + 3 * x.2.idx + 2) + 2 < s.frontier

private theorem realizes_dedupScanStep : Realizes .exact
    dedupScanStep (appendWords encDedupScanEnv encDedupScanState) encDedupScanState
    dedupScanStepSafe (fun _ _ => 0) := by
  unfold dedupScanStep
  realize [realizes_copyIndexedEdge]
  all_goals
    rcases h with ⟨h16, h1, h2, h3, h4, h5, h6⟩
    first | exact h16 | exact h4 | exact h5 | fits

private structure DedupSortedArgs where
  numVertices : ℕ
  edgeBase : ℕ
  sortedBase : ℕ
  count : ℕ

private word_enc_structure encDedupSortedArgs : DedupSortedArgs where
  numVertices : wordWords,
  edgeBase : wordWords,
  sortedBase : wordWords,
  count : wordWords

private instance : WordEncoding DedupSortedArgs := ⟨4, encDedupSortedArgs⟩

private def dedupSortedProg (a : DedupSortedArgs) : Memory.Prog GraphSlice := do
  let out ← Memory.allocBlockDirty (4 * a.count)
  let curA0 ← Memory.read a.sortedBase
  let curB0 ← Memory.read (a.sortedBase + 1)
  let bestIdx0 ← Memory.read (a.sortedBase + 2)
  let bestW0 ← Memory.read (a.edgeBase + 4 * bestIdx0 + 2)
  let stScan ← iterate dedupScanStep ⟨a.edgeBase, a.sortedBase, out.base⟩ (a.count - 1)
    ⟨1, curA0, curB0, bestIdx0, bestW0, 0⟩
  copyIndexedEdge ⟨a.edgeBase, out.base, stScan.bestIdx, stScan.outCount⟩
  pure ⟨a.numVertices, stScan.outCount + 1, out.base⟩

private def dedupSortedProgSafe (w : ℕ) (a : DedupSortedArgs) (s : Memory.State) : Prop :=
  let outBase := s.frontier
  let s₀ : Memory.State := ⟨s.mem, outBase + 4 * a.count⟩
  let st₀ : DedupScanState :=
    ⟨1, s.mem a.sortedBase, s.mem (a.sortedBase + 1), s.mem (a.sortedBase + 2),
      s.mem (a.edgeBase + 4 * s.mem (a.sortedBase + 2) + 2), 0⟩
  let it := iterate dedupScanStep ⟨a.edgeBase, a.sortedBase, outBase⟩ (a.count - 1) st₀
  let stEnd := (Memory.spec 0).clientResult s₀ it
  let s₁ := (Memory.spec 0).clientState s₀ it
  Fits w 16 ∧ Fits w (a.count + 1) ∧ Fits w (4 * a.count) ∧ Fits w (outBase + 4 * a.count) ∧
    a.sortedBase + 2 < outBase + 4 * a.count ∧
    a.edgeBase + 4 * s.mem (a.sortedBase + 2) + 2 < outBase + 4 * a.count ∧
    Fits w (stEnd.outCount + 1) ∧
    a.edgeBase + 4 * stEnd.bestIdx + 4 ≤ s₁.frontier ∧
    outBase + 4 * stEnd.outCount + 4 ≤ s₁.frontier ∧
    iterationSafe dedupScanStep dedupScanStepSafe w ⟨a.edgeBase, a.sortedBase, outBase⟩
      (a.count - 1) st₀ s₀ ∧
    1 ≤ a.count

private theorem realizes_dedupSortedProg : Realizes .exact
    dedupSortedProg encDedupSortedArgs encGraphSlice dedupSortedProgSafe (fun _ _ => 0) := by
  unfold dedupSortedProg
  realize [realizes_dedupScanStep, realizes_copyIndexedEdge]
  all_goals
    rcases h with ⟨h16, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    repeat rw [Memory.clientState_allocBlockDirty] at *
    try simp only [Memory.clientResult_allocBlockDirty] at h9 h7 h8 ⊢
    first
    | exact h10 | exact iterationSafe_imp h9 (fun _ => rfl) (fun _ _ hs => hs)
    | exact h16 | exact h7 | exact h8 | fits [h1, h2, h3, h6]

private theorem copy_append_pref_framed {w n edgeBase outBase rowsLen : ℕ}
    {es : List (IndexedEdge n)} {idPref : List (Fin es.length)} {bestIdx : Fin es.length}
    {t : Memory.State} (hwf : Memory.WellFormed w t)
    (hpref : HoldsIndexedEdges outBase (idPref.map fun q => es[q.val]) t.mem)
    (hin : HoldsIndexedEdges edgeBase es t.mem)
    (hed_lt : edgeBase + 4 * es.length ≤ outBase) (hout_lt : outBase + 4 * rowsLen ≤ t.frontier)
    (hlen : idPref.length < rowsLen) :
    Memory.FramedTriple w t (copyIndexedEdge ⟨edgeBase, outBase, bestIdx.val, idPref.length⟩) 8
      (Set.Ico outBase (outBase + 4 * rowsLen)) fun _ t' =>
        t'.frontier = t.frontier ∧ Memory.WellFormed w t' ∧
        HoldsIndexedEdges outBase ((idPref ++ [bestIdx]).map fun q => es[q.val]) t'.mem := by
  have hb_lt := bestIdx.isLt
  have hlen_m : (idPref.map fun q => es[q.val]).length = idPref.length := List.length_map _
  have hcp := (holdsIndexedEdges_frame_mem
    (copyIndexedEdge_spec hwf (srcBase := edgeBase) (dstBase := outBase)
      (srcIdx := bestIdx.val) (dstIdx := idPref.length) (by omega) (by omega) (.inl (by omega)))
    hpref (Set.disjoint_left.mpr fun _ _ _ => by region_omega)
    (by omega)).frame_mono
    (S' := Set.Ico outBase (outBase + 4 * rowsLen)) (fun _ _ => by region_omega)
  obtain ⟨hbu, hbv, hbw, hbid⟩ := hin bestIdx.val hb_lt
  exact hcp.mono le_rfl fun _ t' ⟨⟨ht'fr, ht'wf, ht'copy⟩, ht'pref⟩ => ⟨ht'fr, ht'wf, by
    rw [List.map_append, List.map_singleton]
    exact ht'pref.append_singleton
      (by simpa only [hlen_m, Nat.add_zero] using (ht'copy 0 (by decide)).trans hbu)
      (hlen_m.symm ▸ (ht'copy 1 (by decide)).trans hbv)
      (hlen_m.symm ▸ (ht'copy 2 (by decide)).trans hbw)
      (hlen_m.symm ▸ (ht'copy 3 (by decide)).trans hbid)⟩

private def dedupScanInv {n : ℕ} (outBase : ℕ) (es : List (IndexedEdge n))
    (rows : List (Fin 3 → ℕ)) (r : ℕ) (hr : r < rows.length)
    (st : DedupScanState) (mem : ℕ → ℕ) : Prop :=
  ∃ (idPref : List (Fin es.length)) (bestIdx : Fin es.length) (bestPos : ℕ),
    st = ⟨r + 1, (rows[r]'hr) 0, (rows[r]'hr) 1, bestIdx.val,
      es[bestIdx.val].weight, idPref.length⟩ ∧
    HoldsIndexedEdges outBase (idPref.map fun q => es[q.val]) mem ∧
    DedupScanPrefix es rows r hr idPref bestIdx bestPos

private theorem dedupScanStep_framed {w n edgeBase sortedBase outBase s0Front r : ℕ}
    {es : List (IndexedEdge n)} {rows : List (Fin 3 → ℕ)} {st : DedupScanState}
    {t : Memory.State}
    (h16 : Fits w 16) (hwt : Memory.WellFormed w t) (htfr : t.frontier = s0Front)
    (hrows_t : HoldsRecords 3 sortedBase rows t.mem)
    (hin_t : HoldsIndexedEdges edgeBase es t.mem)
    (hed_lt : edgeBase + 4 * es.length ≤ outBase)
    (hxs_lt : sortedBase + 3 * rows.length ≤ outBase)
    (hout_lt : outBase + 4 * rows.length ≤ s0Front)
    (hfit_k1 : Fits w (rows.length + 1))
    (hperm : rows.Perm (prepRows es es.length))
    (hsorted : rows.Pairwise pairIdxLT)
    (hcorr : ∀ x ∈ rows, ∃ hlt : x 2 < es.length, es[x 2].u ≠ es[x 2].v ∧
      edgePairNat es[x 2] = (x 0, x 1) ∧ x 0 < x 1)
    (hr1_lt : r + 1 < rows.length)
    (hinv : dedupScanInv outBase es rows r (Nat.lt_of_succ_lt hr1_lt) st t.mem) :
    let S := Set.Ico outBase (outBase + 4 * rows.length)
    dedupScanStepSafe w (⟨edgeBase, sortedBase, outBase⟩, st) t ∧
    Memory.FramedTriple w t (dedupScanStep (⟨edgeBase, sortedBase, outBase⟩, st)) 12 S
      fun st' t' =>
        Memory.WellFormed w t' ∧ t'.frontier = s0Front ∧
        dedupScanInv outBase es rows (r + 1) hr1_lt st' t'.mem := by
  have hr_lt : r < rows.length := Nat.lt_of_succ_lt hr1_lt
  let S := Set.Ico outBase (outBase + 4 * rows.length)
  obtain ⟨idPref, bestIdx, bestPos, hst_eq, hpref_mem, hpre⟩ := hinv
  subst hst_eq
  have hbp_lt : bestPos < rows.length := Nat.lt_of_le_of_lt hpre.bp_le hr_lt
  have hbp_corr := hcorr (rows[bestPos]'hbp_lt) (List.getElem_mem hbp_lt)
  have hbp_pair_row : rowPair (rows[bestPos]'hbp_lt) = edgePairNat es[bestIdx.val] := by
    simpa only [hpre.bp_idx] using hbp_corr.2.2.1.symm
  let nextRow := rows[r + 1]'hr1_lt
  obtain ⟨hx_lt, _, hx_cp, _⟩ := hcorr nextRow (List.getElem_mem hr1_lt)
  let nextIdx : Fin es.length := ⟨nextRow 2, hx_lt⟩
  have ha := hrows_t (r + 1) hr1_lt 0
  have hb := hrows_t (r + 1) hr1_lt 1
  have hi := hrows_t (r + 1) hr1_lt 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at ha hb hi
  obtain ⟨_, _, hw_next, _⟩ := hin_t nextIdx.val hx_lt
  have hlen_le := hpre.len_le
  dsimp only [dedupScanStepSafe]
  refine ⟨⟨h16, by fits, by fits, by rw [htfr]; omega,
    by have := bestIdx.isLt; rw [htfr]; omega, by rw [htfr]; omega,
    by rw [htfr, hi]; have : (rows[r + 1]'hr1_lt) 2 < es.length := hx_lt; omega⟩, ?_⟩
  have hwn : t.mem (edgeBase + 4 * (rows[r + 1]'hr1_lt) 2 + 2) = es[nextIdx.val].weight := hw_next
  unfold dedupScanStep
  by_cases heq_pair : rowPair nextRow = rowPair (rows[r]'hr_lt)
  · have hnr0 : (rows[r + 1]'hr1_lt) 0 = (rows[r]'hr_lt) 0 := congrArg Prod.fst heq_pair
    have hnr1 : (rows[r + 1]'hr1_lt) 1 = (rows[r]'hr_lt) 1 := congrArg Prod.snd heq_pair
    have hnext_pre :=
      hpre.step_samePair hsorted hbp_pair_row (nextIdx := nextIdx) rfl hx_cp heq_pair
    framed_walk [ha, hb, hi, hwn, hnr0, hnr1]
    · rename_i hw_lt
      simp only [hw_lt, not_true_eq_false, ↓reduceIte] at hnext_pre
      exact ⟨hwt, htfr, idPref, nextIdx, r + 1, by rw [hnr0, hnr1], hpref_mem, hnext_pre⟩
    · rename_i hw_lt
      simp only [hw_lt, not_false_eq_true, ↓reduceIte] at hnext_pre
      exact ⟨hwt, htfr, idPref, bestIdx, bestPos, by rw [hnr0, hnr1], hpref_mem, hnext_pre⟩
  · obtain ⟨_, t', -, -, hcp_eq, -, ht'fr, ht'wf, ht'pref⟩ :=
      (copy_append_pref_framed (bestIdx := bestIdx) hwt hpref_mem hin_t hed_lt
        (by rw [htfr]; omega) (Nat.lt_of_le_of_lt hlen_le hr_lt)).exists_eq
    have hnext_pre := hpre.step_newPair hperm hsorted (nextIdx := nextIdx) rfl heq_pair
    have hpost : Memory.WellFormed w t' ∧ t'.frontier = s0Front ∧
        dedupScanInv outBase es rows (r + 1) hr1_lt
          ⟨r + 2, nextRow 0, nextRow 1, nextIdx.val, es[nextIdx.val].weight, idPref.length + 1⟩
          t'.mem :=
      ⟨ht'wf, ht'fr.trans htfr, idPref ++ [bestIdx], nextIdx, r + 1,
        by simp only [List.length_append, List.length_singleton]; rfl, ht'pref, hnext_pre⟩
    by_cases h1 : (rows[r + 1]'hr1_lt) 0 = (rows[r]'hr_lt) 0
    · have h2 : (rows[r + 1]'hr1_lt) 1 ≠ (rows[r]'hr_lt) 1 := fun h => heq_pair (Prod.ext h1 h)
      framed_walk [ha, hb, hi, hwn, h1, h2]
      exact h1 ▸ hpost
    · framed_walk [ha, hb, hi, hwn, h1]
      exact hpost

private theorem dedupScan_framed {w n edgeBase sortedBase outBase : ℕ} {es : List (IndexedEdge n)}
    {rows : List (Fin 3 → ℕ)} {s₀ : Memory.State}
    (h16 : Fits w 16) (hwf₀ : Memory.WellFormed w s₀)
    (hrows : HoldsRecords 3 sortedBase rows s₀.mem)
    (hin : HoldsIndexedEdges edgeBase es s₀.mem) (hk_pos : 0 < rows.length)
    (hed_lt : edgeBase + 4 * es.length ≤ outBase) (hxs_lt : sortedBase + 3 * rows.length ≤ outBase)
    (hout_lt : outBase + 4 * rows.length ≤ s₀.frontier) (hfit_k1 : Fits w (rows.length + 1))
    (hperm : rows.Perm (prepRows es es.length)) (hsorted : rows.Pairwise pairIdxLT)
    (hcorr : ∀ x ∈ rows, ∃ hlt : x 2 < es.length, es[x 2].u ≠ es[x 2].v ∧
      edgePairNat es[x 2] = (x 0, x 1) ∧ x 0 < x 1) :
    let st₀ : DedupScanState := ⟨1, rows[0] 0, rows[0] 1, rows[0] 2,
      (es[rows[0] 2]'(hcorr rows[0] (List.getElem_mem hk_pos)).1).weight, 0⟩
    let prog := iterate dedupScanStep ⟨edgeBase, sortedBase, outBase⟩ (rows.length - 1) st₀
    let S := Set.Ico outBase (outBase + 4 * rows.length)
    iterationSafe dedupScanStep dedupScanStepSafe w ⟨edgeBase, sortedBase, outBase⟩
      (rows.length - 1) st₀ s₀ ∧
    Memory.FramedTriple w s₀ prog (12 * (rows.length - 1)) S fun st' s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧ HoldsIndexedEdges edgeBase es s'.mem ∧
      ∃ (idPref : List (Fin es.length)) (bestIdx : Fin es.length),
        st' = ⟨rows.length, (rows[rows.length - 1]'(Nat.sub_lt hk_pos Nat.one_pos)) 0,
          (rows[rows.length - 1]'(Nat.sub_lt hk_pos Nat.one_pos)) 1,
          bestIdx.val, es[bestIdx.val].weight, idPref.length⟩ ∧
        idPref.length ≤ rows.length - 1 ∧
        HoldsIndexedEdges outBase (idPref.map fun q => es[q.val]) s'.mem ∧
        idPref.Pairwise (fun q₁ q₂ => pairOrderLT (edgePairNat es[q₁.val])
          (edgePairNat es[q₂.val])) ∧
        (∀ q ∈ idPref, pairOrderLT (edgePairNat es[q.val])
          (rowPair (rows[rows.length - 1]'(Nat.sub_lt hk_pos Nat.one_pos)))) ∧
        (∀ q ∈ idPref, IsPairMin es (edgePairNat es[q.val]) q) ∧
        IsPairMin es (edgePairNat es[bestIdx.val]) bestIdx ∧
        edgePairNat es[bestIdx.val] =
          rowPair (rows[rows.length - 1]'(Nat.sub_lt hk_pos Nat.one_pos)) ∧
        ∀ i : Fin es.length, es[i.val].u ≠ es[i.val].v →
          ∃ q ∈ idPref ++ [bestIdx], edgePairNat es[q.val] = edgePairNat es[i.val] := by
  let k := rows.length
  let S := Set.Ico outBase (outBase + 4 * k)
  let h0 := (hcorr rows[0] (List.getElem_mem hk_pos)).1
  let st₀ : DedupScanState := ⟨1, rows[0] 0, rows[0] 1, rows[0] 2, es[rows[0] 2].weight, 0⟩
  let inv (r : ℕ) (st : DedupScanState) (t : Memory.State) : Prop :=
    ∃ hr : r < k, t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
    HoldsIndexedEdges edgeBase es t.mem ∧ HoldsRecords 3 sortedBase rows t.mem ∧
    dedupScanInv outBase es rows r hr st t.mem
  have hstep : ∀ r < k - 1, ∀ st t, inv r st t → Memory.Modifies S s₀ t →
      dedupScanStepSafe w (⟨edgeBase, sortedBase, outBase⟩, st) t ∧ Memory.FramedTriple w t
        (dedupScanStep (⟨edgeBase, sortedBase, outBase⟩, st)) 12 S (inv (r + 1)) := by
    intro r hr st t ⟨hr_lt, htfr, hwt, hin_t, hrows_t, hinv_r⟩ _
    have hr1_lt : r + 1 < k := by omega
    obtain ⟨hsafe, hft_step⟩ := dedupScanStep_framed h16 hwt htfr hrows_t hin_t hed_lt hxs_lt
      hout_lt hfit_k1 hperm hsorted hcorr hr1_lt hinv_r
    exact ⟨hsafe, hft_step.weaken subset_rfl fun _ _ ⟨hwt', ht'fr, hinv'⟩ hm => ⟨hr1_lt, ht'fr,
      hwt', hin_t.of_modifies_Ico hm (by omega) (by rw [htfr]; omega),
      hrows_t.congr (fun _ _ _ => hm.mem_eq_of_not_mem (by rw [htfr]; omega) (by region_omega)),
      hinv'⟩⟩
  have hinv0 : inv 0 st₀ s₀ :=
    ⟨hk_pos, rfl, hwf₀, hin, hrows, [], ⟨rows[0] 2, h0⟩, 0, rfl,
      fun _ h => by simp at h,
      DedupScanPrefix.init hk_pos h0 (hcorr rows[0] (List.getElem_mem hk_pos)).2.2.1⟩
  refine Memory.FramedTriple.iterate inv hinv0 hstep fun st' s' hinv_end _ => ?_
  obtain ⟨_, htfr_end, hwf_end, hin_end, _, idPref, bestIdx, bestPos, hst_end, hpref_mem, hpre⟩ :=
    hinv_end
  obtain ⟨hbi_min, hcov⟩ := hpre.finish hk_pos hperm
  exact ⟨htfr_end, hwf_end, hin_end, idPref, bestIdx,
    by simpa [k, Nat.sub_add_cancel hk_pos] using hst_end,
    by simpa [k] using hpre.len_le, hpref_mem, hpre.pref_pairwise, hpre.pref_lt,
    hpre.pref_min, hbi_min, hpre.best_pair, hcov⟩

private abbrev dedupSortedOutPost (w n maxLen outBase : ℕ) (es : List (IndexedEdge n))
    (out : GraphSlice) (s' : Memory.State) : Prop :=
  out.numVertices = n ∧ out.edgeBase = outBase ∧ s'.frontier = outBase + 4 * maxLen ∧
  Memory.WellFormed w s' ∧ out.numEdges ≤ maxLen ∧
  ∃ esOut : List (IndexedEdge n), esOut.length = out.numEdges ∧ esOut.Subperm es ∧
    HoldsIndexedEdges out.edgeBase esOut s'.mem ∧
    esOut.map IndexedEdge.toWeighted = dedupSimpleEdges (es.map IndexedEdge.toWeighted) ∧
    ∀ e ∈ es, e.u ≠ e.v → ∃ e' ∈ esOut, s(e'.u, e'.v) = s(e.u, e.v) ∧ e'.weight ≤ e.weight

private theorem dedupSortedProg_framed {w n edgeBase sortedBase : ℕ} {es : List (IndexedEdge n)}
    {rows : List (Fin 3 → ℕ)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hrows : HoldsRecords 3 sortedBase rows s.mem)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hk_pos : 0 < rows.length)
    (hed_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hxs_lt : sortedBase + 3 * rows.length ≤ s.frontier)
    (hfit_k1 : Fits w (rows.length + 1)) (hfit_4k : Fits w (4 * rows.length))
    (hfit : Fits w (s.frontier + 4 * rows.length))
    (hperm : rows.Perm (prepRows es es.length))
    (hsorted : rows.Pairwise pairIdxLT)
    (hcorr : ∀ x ∈ rows, ∃ hlt : x 2 < es.length, es[x 2].u ≠ es[x 2].v ∧
      edgePairNat es[x 2] = (x 0, x 1) ∧ x 0 < x 1) :
    dedupSortedProgSafe w ⟨n, edgeBase, sortedBase, rows.length⟩ s ∧
    Memory.FramedTriple w s (dedupSortedProg ⟨n, edgeBase, sortedBase, rows.length⟩)
      (12 * rows.length + 1) ∅ (dedupSortedOutPost w n rows.length s.frontier es) := by
  let k := rows.length
  let outBase := s.frontier
  let fEnd := outBase + 4 * k
  let s₀ : Memory.State := ⟨s.mem, fEnd⟩
  have hwf₀ : Memory.WellFormed w s₀ := ⟨hfit, fun a => hwf.mem_fits a⟩
  obtain ⟨hidx0_lt, _⟩ := hcorr rows[0] (List.getElem_mem hk_pos)
  obtain ⟨ha0, hb0, hi0⟩ := holdsRecords_zero_mem hrows hk_pos
  obtain ⟨_, _, hw0, _⟩ := hin _ hidx0_lt
  obtain ⟨hsafe_it, hft_scan⟩ := dedupScan_framed h16 hwf₀ hrows hin hk_pos
    (by omega) (by omega) (le_refl fEnd)
    hfit_k1 hperm hsorted hcorr
  obtain ⟨stScan, tScan, hst_def, ht_def, hft_scan_eq, -, htfr_s, hwf_s, hin_s, idPref, bestIdx,
      hst_s, hlen_s, hpref_mem, hpw_lt, hall_lt, hpref_min, hbi_min, hbi_cp, hcov_all⟩ :=
    hft_scan.exists_eq
  have hsafe_prog : dedupSortedProgSafe w ⟨n, edgeBase, sortedBase, k⟩ s := by
    dsimp only [dedupSortedProgSafe]
    dsimp only [outBase, fEnd, s₀] at hsafe_it hst_s htfr_s
    have hst0_eq : (⟨1, s.mem sortedBase, s.mem (sortedBase + 1), s.mem (sortedBase + 2),
        s.mem (edgeBase + 4 * s.mem (sortedBase + 2) + 2), 0⟩ : DedupScanState) =
        ⟨1, rows[0] 0, rows[0] 1, rows[0] 2, es[rows[0] 2].weight, 0⟩ := by
      simp only [ha0, hb0, hi0, hw0]
    refine ⟨h16, hfit_k1, hfit_4k, hfit, by omega,
      by rw [hi0]; omega,
      by rw [hst0_eq, hst_def, hst_s]; wram_omega [hlen_s], ?_, ?_,
      hst0_eq ▸ hsafe_it, Nat.succ_le_of_lt hk_pos⟩
    · rw [hst0_eq, hst_def, hst_s, ht_def, htfr_s]; wram_omega [bestIdx.isLt]
    · rw [hst0_eq, hst_def, hst_s, ht_def, htfr_s]; wram_omega
  refine ⟨hsafe_prog, ?_⟩
  obtain ⟨_, _, -, -, hcp_eq, -, htfr_f, hwf_f, hholds_f⟩ :=
    (copy_append_pref_framed (bestIdx := bestIdx) hwf_s hpref_mem hin_s
      (by omega) (by rw [htfr_s]) (by omega)).exists_eq
  obtain ⟨hsub_es, hded_eq, hwit⟩ :=
    dedup_out_spec_of_scan hpw_lt hall_lt hpref_min hbi_min hbi_cp hcov_all
  dsimp only [dedupSortedProg]
  apply Memory.FramedTriple.drop_fresh
  framed_triple [ha0, hb0, hi0, hw0, hst_s]
  exact ⟨rfl, rfl, htfr_f.trans htfr_s, hwf_f,
    by wram_omega, _, by simp, hsub_es, hholds_f, hded_eq, hwit⟩

/-! ## Main program, realization, and specification -/

/-- Remove self-loops and parallel edges (retaining the first minimum-weight edge per unordered
vertex pair in canonical `dedupSimpleEdges` order) from the stride-4 `IndexedEdge` array
described by `g : GraphSlice` in `O(m + n)` memory operations. -/
def dedupSimpleEdgesProg (g : GraphSlice) : Memory.Prog GraphSlice := do
  let norm ← Memory.allocBlockDirty (3 * g.numEdges)
  let stPrep ← iterate dedupPrepStep ⟨g.edgeBase, norm.base⟩ g.numEdges ⟨0, 0⟩
  if stPrep.outCount = 0 then pure ⟨g.numVertices, 0, norm.base⟩
  else do
    let b1 ← countingSortProg ⟨g.numVertices, stPrep.outCount, 3, 0, norm.base⟩
    let b2 ← countingSortProg ⟨g.numVertices, stPrep.outCount, 3, 1, b1.base⟩
    dedupSortedProg ⟨g.numVertices, g.edgeBase, b2.base, stPrep.outCount⟩

private abbrev csOutPost (w n k edgeBase front : ℕ) (rowsOut : List (Fin 3 → ℕ))
    (es : List (IndexedEdge n)) (out : Block) (s' : Memory.State) : Prop :=
  out = ⟨front + n, 3 * k⟩ ∧ s'.frontier = front + n + 3 * k ∧
  Memory.WellFormed w s' ∧ HoldsRecords 3 out.base rowsOut s'.mem ∧
  HoldsIndexedEdges edgeBase es s'.mem

private theorem countingSort_pass_framed {w n edgeBase inBase : ℕ} {es : List (IndexedEdge n)}
    {rowsIn : List (Fin 3 → ℕ)} {t : Memory.State} (keyCol : Fin 3)
    (hwf : Memory.WellFormed w t) (hrows : HoldsRecords 3 inBase rowsIn t.mem)
    (hin : HoldsIndexedEdges edgeBase es t.mem)
    (hed_lt : edgeBase + 4 * es.length ≤ t.frontier)
    (hin_lt : inBase + 3 * rowsIn.length ≤ t.frontier)
    (hbound : ∀ r ∈ rowsIn, r keyCol < n)
    (hfit : Fits w (t.frontier + n + 3 * rowsIn.length)) :
    Memory.FramedTriple w t (countingSortProg ⟨n, rowsIn.length, 3, keyCol.val, inBase⟩)
      (12 * rowsIn.length + 3 * n + 2) ∅
      (csOutPost w n rowsIn.length edgeBase t.frontier
        (countingSortPure n (fun r => r keyCol) rowsIn) es) := by
  have hf := holdsIndexedEdges_frame_mem
    (countingSortProg_spec hwf hrows hin_lt keyCol.isLt hbound hfit) hin
    (Set.empty_disjoint _) hed_lt
  exact hf.mono (by omega) fun _ _ ⟨⟨h1, _, h3, h4, h5⟩, h6⟩ => ⟨h1, h3, h4, h5, h6⟩

private abbrev dedupSimpleEdgesPost (w n m front : ℕ) (es : List (IndexedEdge n))
    (out : GraphSlice) (s' : Memory.State) : Prop :=
  out.numVertices = n ∧ out.edgeBase + 4 * out.numEdges ≤ s'.frontier ∧
  s'.frontier ≤ front + (13 * m + 2 * n) ∧ Memory.WellFormed w s' ∧
  ∃ esOut : List (IndexedEdge n), esOut.length = out.numEdges ∧ esOut.Subperm es ∧
    HoldsIndexedEdges out.edgeBase esOut s'.mem ∧
    esOut.map IndexedEdge.toWeighted = dedupSimpleEdges (es.map IndexedEdge.toWeighted) ∧
    IsSimple (edgeEnds (esOut.map IndexedEdge.toWeighted)) ∧
    ∀ e ∈ es, e.u ≠ e.v → ∃ e' ∈ esOut, s(e'.u, e'.v) = s(e.u, e.v) ∧ e'.weight ≤ e.weight

private abbrev dedupSimpleEdgesPre (w : ℕ) (g : GraphSlice) (s : Memory.State) : Prop :=
  let normBase := s.frontier; let s₀ : Memory.State := ⟨s.mem, normBase + 3 * g.numEdges⟩
  let itPrep := iterate dedupPrepStep ⟨g.edgeBase, normBase⟩ g.numEdges ⟨0, 0⟩
  let stPrep := (Memory.spec 0).clientResult s₀ itPrep
  let s₁ := (Memory.spec 0).clientState s₀ itPrep
  let cs0 := countingSortProg ⟨g.numVertices, stPrep.outCount, 3, 0, normBase⟩
  let b1 := (Memory.spec 0).clientResult s₁ cs0
  let s₂ := (Memory.spec 0).clientState s₁ cs0
  let cs1 := countingSortProg ⟨g.numVertices, stPrep.outCount, 3, 1, b1.base⟩
  let b2 := (Memory.spec 0).clientResult s₂ cs1
  let s₃ := (Memory.spec 0).clientState s₂ cs1
  Fits w 16 ∧ Fits w (3 * g.numEdges) ∧ Fits w (normBase + 3 * g.numEdges) ∧
    iterationSafe dedupPrepStep dedupPrepStepSafe w ⟨g.edgeBase, normBase⟩
      g.numEdges ⟨0, 0⟩ s₀ ∧
    (stPrep.outCount ≠ 0 →
      (normBase + 3 * stPrep.outCount ≤ s₁.frontier ∧
        Fits w (s₁.frontier + g.numVertices + 3 * stPrep.outCount) ∧
        ∀ i < stPrep.outCount, s₁.mem (normBase + 3 * i + 0) < g.numVertices) ∧
      (b1.base + 3 * stPrep.outCount ≤ s₂.frontier ∧
        Fits w (s₂.frontier + g.numVertices + 3 * stPrep.outCount) ∧
        ∀ i < stPrep.outCount, s₂.mem (b1.base + 3 * i + 1) < g.numVertices) ∧
      dedupSortedProgSafe w ⟨g.numVertices, g.edgeBase, b2.base, stPrep.outCount⟩ s₃)

private theorem dedupTail_framed {w n edgeBase normBase : ℕ} {es : List (IndexedEdge n)}
    {t : Memory.State}
    (h16 : Fits w 16) (htwf : Memory.WellFormed w t)
    (htfr : t.frontier = normBase + 3 * es.length)
    (htrows : HoldsRecords 3 normBase (prepRows es es.length) t.mem)
    (htin : HoldsIndexedEdges edgeBase es t.mem)
    (hed_lt : edgeBase + 4 * es.length ≤ normBase)
    (hfit : Fits w (normBase + (13 * es.length + 2 * n)))
    (hk_pos : 0 < (prepRows es es.length).length) :
    let m := es.length
    let k := (prepRows es m).length
    let b1 := (Memory.spec 0).clientResult t (countingSortProg ⟨n, k, 3, 0, normBase⟩)
    let s₂ := (Memory.spec 0).clientState t (countingSortProg ⟨n, k, 3, 0, normBase⟩)
    let b2 := (Memory.spec 0).clientResult s₂ (countingSortProg ⟨n, k, 3, 1, b1.base⟩)
    let s₃ := (Memory.spec 0).clientState s₂ (countingSortProg ⟨n, k, 3, 1, b1.base⟩)
    (normBase + 3 * k ≤ t.frontier ∧ Fits w (t.frontier + n + 3 * k) ∧
      ∀ i < k, t.mem (normBase + 3 * i + 0) < n) ∧
    (b1.base + 3 * k ≤ s₂.frontier ∧ Fits w (s₂.frontier + n + 3 * k) ∧
      ∀ i < k, s₂.mem (b1.base + 3 * i + 1) < n) ∧
    dedupSortedProgSafe w ⟨n, edgeBase, b2.base, k⟩ s₃ ∧
    Memory.FramedTriple w t
      (countingSortProg ⟨n, k, 3, 0, normBase⟩ >>= fun b1' =>
        countingSortProg ⟨n, k, 3, 1, b1'.base⟩ >>= fun b2' =>
          dedupSortedProg ⟨n, edgeBase, b2'.base, k⟩)
      ((12 * k + 3 * n + 2) + ((12 * k + 3 * n + 2) + (12 * k + 1))) ∅
      (dedupSimpleEdgesPost w n m normBase es) := by
  have hprep_le : (prepRows es es.length).length ≤ es.length := prepRows_length_le es es.length
  let m := es.length; let rows₀ := prepRows es m; let k := rows₀.length
  have hk_es : k ≤ es.length := hprep_le
  have hbound₀ : ∀ r ∈ rows₀, r ⟨0, by decide⟩ < n := fun r hr => (prepRows_mem hr).2.2.2.2.1
  let rows₁ := countingSortPure n (fun r => r ⟨0, by decide⟩) rows₀
  have hperm₁ : rows₁.Perm rows₀ := countingSortPure_perm n _ rows₀ hbound₀
  have hlen₁ : rows₁.length = k := hperm₁.length_eq
  have hbound₁ : ∀ r ∈ rows₁, r ⟨1, by decide⟩ < n := fun r hr =>
    (prepRows_mem (hperm₁.subset hr)).2.2.2.2.2
  let rows₂ := countingSortPure n (fun r => r ⟨1, by decide⟩) rows₁
  have hperm₂₀ : rows₂.Perm rows₀ := (countingSortPure_perm n _ rows₁ hbound₁).trans hperm₁
  have hlen₂ : rows₂.length = k := hperm₂₀.length_eq
  have hsorted₂ : rows₂.Pairwise pairIdxLT := by
    refine List.Pairwise.imp (fun {r₁ r₂} h => ?_)
      (countingSortPure_stable n (fun r => r ⟨1, by decide⟩)
        (countingSortPure_stable n (fun r => r ⟨0, by decide⟩) (prepRows_pairwise_idx es)))
    rcases h with h | ⟨h1, h0 | ⟨h2, h3⟩⟩ <;>
      [exact .inl (.inl h); exact .inl (.inr ⟨h1, h0⟩); exact .inr ⟨Prod.ext h2 h1, h3⟩]
  have hcorr₂ : ∀ x ∈ rows₂, ∃ hlt : x 2 < m, es[x 2].u ≠ es[x 2].v ∧
      edgePairNat es[x 2] = (x 0, x 1) ∧ x 0 < x 1 := fun x hx => by
    obtain ⟨hlt, hne, hcp, h01, _, _⟩ := prepRows_mem (hperm₂₀.subset hx)
    exact ⟨hlt, hne, hcp, h01⟩
  obtain ⟨b1, s₂, hb1_def, hs2_def, hft_cs1_eq, -, hb1_eq, hs2_fr, hwf₂, hrows₂, hin_s2⟩ :=
    (countingSort_pass_framed ⟨0, by decide⟩ htwf htrows htin
      (by rw [htfr]; omega) (by rw [htfr]; omega) hbound₀ (by rw [htfr]; fits)).exists_eq
  have hft_cs2 := countingSort_pass_framed ⟨1, by decide⟩ hwf₂ hrows₂ hin_s2
    (by rw [hs2_fr, htfr]; omega) (by rw [hb1_eq, hs2_fr, hlen₁]) hbound₁
    (by rw [hs2_fr, htfr, hlen₁]; fits [hk_es])
  rw [hlen₁] at hft_cs2
  obtain ⟨b2, s₃, hb2_def, hs3_def, hft_cs2_eq, -, hb2_eq, hs3_fr, hwf₃, hrows₃, hin_s3⟩ :=
    hft_cs2.exists_eq
  have hds := dedupSortedProg_framed h16 hwf₃ hrows₃ hin_s3 (hlen₂.symm ▸ hk_pos)
    (by rw [hs3_fr, hs2_fr, htfr]; omega) (by rw [hb2_eq, hs3_fr, hlen₂])
    (by rw [hlen₂]; fits [hk_es]) (by rw [hlen₂]; fits [hk_es])
    (by rw [hs3_fr, hs2_fr, htfr, hlen₂]; fits [hk_es]) hperm₂₀ hsorted₂ hcorr₂
  rw [hlen₂] at hds
  obtain ⟨hds_safe, hds_ft⟩ := hds
  obtain ⟨_, _, -, -, hds_eq, -, hvn, heb, hs'fr, hwf', _, esOut, hlen_out,
      hsub_out, hholds_out, hded_out, hwit_out⟩ := hds_ft.exists_eq
  refine ⟨⟨by rw [htfr]; omega, by rw [htfr]; fits,
    fun i hi => by rw [htrows i hi ⟨0, by decide⟩]; exact hbound₀ _ (List.getElem_mem hi)⟩,
    ⟨by rw [hb1_def, hs2_def, hb1_eq, hs2_fr],
      by rw [hs2_def, hs2_fr, htfr]; fits [hk_es],
      fun i hi => by rw [hs2_def, hb1_def, hrows₂ i (hlen₁ ▸ hi) ⟨1, by decide⟩]
                     exact hbound₁ _ (List.getElem_mem (hlen₁ ▸ hi))⟩,
    by rw [hb1_def, hs2_def, hb2_def, hs3_def]; exact hds_safe, ?_⟩
  framed_triple
  exact ⟨hvn, by rw [heb, hs'fr]; omega, by rw [hs'fr, hs3_fr, hs2_fr, htfr]; omega, hwf',
    esOut, hlen_out, hsub_out, hholds_out, hded_out,
    hded_out ▸ dedupSimpleEdges_isSimple _, hwit_out⟩

private theorem dedupSimpleEdgesProg_word_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem) (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (13 * es.length + 2 * n))) :
    dedupSimpleEdgesPre w ⟨n, es.length, edgeBase⟩ s ∧
    Memory.FramedTriple w s (dedupSimpleEdgesProg ⟨n, es.length, edgeBase⟩)
      (41 * es.length + 6 * n + 6) ∅ (dedupSimpleEdgesPost w n es.length s.frontier es) := by
  let m := es.length; let normBase := s.frontier; let s₀ : Memory.State := ⟨s.mem, normBase + 3 * m⟩
  let rows₀ := prepRows es m; let k := rows₀.length
  have hk_le : (prepRows es es.length).length ≤ es.length := prepRows_length_le es es.length
  have hfit_3m : Fits w (s.frontier + 3 * m) := by fits [show m = es.length from rfl]
  have hwf₀ : Memory.WellFormed w s₀ := ⟨hfit_3m, fun a => hwf.mem_fits a⟩
  obtain ⟨hsafe_p, hft_p⟩ := dedupPrep_framed h16 hwf₀ hin (by wram_omega)
    (le_refl (normBase + 3 * m)) hin_lt (by fits)
  let itPrep := iterate dedupPrepStep ⟨edgeBase, normBase⟩ m ⟨0, 0⟩
  obtain ⟨st, t, hst_def, ht_def, hft_p_eq, hmod_p, hst, htfr, htwf, htrows⟩ := hft_p.exists_eq
  have hst_count : ((Memory.spec 0).clientResult s₀ itPrep).outCount = k := by
    rw [hst_def, hst]
  by_cases hk0 : k = 0
  · have hded_nil := dedupSimpleEdges_nil_of_prepRows_empty hk0
    have hcnt0 : st.outCount = 0 := by rw [hst]; exact hk0
    refine ⟨⟨h16, by dsimp only; fits, hfit_3m, hsafe_p, fun hc => absurd (hst_count.trans hk0) hc⟩,
      ?_⟩
    apply Memory.FramedTriple.drop_fresh
    unfold dedupSimpleEdgesProg
    framed_triple [hfit_3m, ite_eq_left hcnt0]
    refine ⟨rfl, by wram_omega [htfr], by wram_omega [htfr], htwf, [], rfl, List.nil_subperm,
      fun _ h => absurd h (Nat.not_lt_zero _), hded_nil,
      hded_nil ▸ dedupSimpleEdges_isSimple _, fun e he hne => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have := List.length_pos_of_mem (mem_prepRows_of_ne ⟨i, hi⟩ hne)
    wram_omega
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hcnt_eq : st.outCount = k := by rw [hst]
    have hcnt_ne : st.outCount ≠ 0 := hcnt_eq ▸ hk0
    have htin : HoldsIndexedEdges edgeBase es t.mem :=
      hin.of_modifies_Ico (s := s₀) hmod_p hin_lt (by dsimp only [s₀, normBase]; omega)
    obtain ⟨hs1, hs2, hs3, htail⟩ := dedupTail_framed h16 htwf htfr htrows htin hin_lt hfit hk_pos
    obtain ⟨_, _, -, -, htail_eq, -, htail_post⟩ := htail.exists_eq
    refine ⟨⟨h16, by dsimp only; fits, hfit_3m, hsafe_p,
      fun _ => ⟨hst_count ▸ ht_def ▸ hs1, hst_count ▸ ht_def ▸ hs2, hst_count ▸ ht_def ▸ hs3⟩⟩, ?_⟩
    apply Memory.FramedTriple.drop_fresh
    unfold dedupSimpleEdgesProg
    framed_triple [hfit_3m, ite_eq_right hcnt_ne, hcnt_eq]

/-- Uniform `Realizes .exact` certificate for `dedupSimpleEdgesProg` with `work = 0`. -/
theorem realizes_dedupSimpleEdgesProg : Realizes .exact
    dedupSimpleEdgesProg WordEncoding.encode WordEncoding.encode
    (fun w g s => Fits w 16 ∧ g.edgeBase + 4 * g.numEdges ≤ s.frontier ∧
      Fits w (s.frontier + (13 * g.numEdges + 2 * g.numVertices)) ∧
      ∀ j < g.numEdges,
        s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
        s.mem (g.edgeBase + 4 * j + 1) < g.numVertices)
    (fun _ _ => 0) := by
  have hraw : Realizes .exact dedupSimpleEdgesProg WordEncoding.encode WordEncoding.encode
      dedupSimpleEdgesPre (fun _ _ => 0) := by
    unfold dedupSimpleEdgesProg
    realize [realizes_allocBlockDirty, realizes_dedupPrepStep, realizes_countingSortProg,
      realizes_dedupSortedProg]
    all_goals
      try simp only [Memory.clientResult_allocBlockDirty] at *
      rcases h with ⟨h16, h3m, hnm, hsafe_p, hnz⟩
      first
      | decide | exact h3m | exact iterationSafe_imp hsafe_p (fun _ => rfl) (fun _ _ hs => hs)
      | exact (hnz hc).1.1 | exact (hnz hc).1.2.1 | exact (hnz hc).1.2.2
      | exact (hnz hc).2.1.1 | exact (hnz hc).2.1.2.1 | exact (hnz hc).2.1.2.2
      | exact (hnz hc).2.2 | fits [h3m, hnm]
  refine hraw.consequence (fun w ⟨_, _, _⟩ s _ hmem ⟨h16, hin_lt, hfit, hedges⟩ => ?_)
    (fun _ _ => le_rfl)
  obtain ⟨es, hes_len, hin⟩ := exists_indexedEdges_of_mem_lt hedges
  dsimp only at hes_len hin_lt hfit
  rw [← hes_len] at hin_lt hfit ⊢; exact (dedupSimpleEdgesProg_word_spec h16 hmem hin hin_lt hfit).1

/-- Framed `O(m + n)` specification for `dedupSimpleEdgesProg`: removes self-loops and duplicate
parallel edges (retaining the first minimum-weight edge per unordered vertex pair matching
`dedupSimpleEdges`) from the `IndexedEdge` array at `edgeBase`, leaving all cells below
`s.frontier` untouched, in at most `41 * es.length + 6 * n + 6` memory operations. -/
theorem dedupSimpleEdgesProg_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (13 * es.length + 2 * n))) :
    Memory.FramedTriple w s (dedupSimpleEdgesProg ⟨n, es.length, edgeBase⟩)
      (41 * es.length + 6 * n + 6) ∅ fun out s' =>
        out.numVertices = n ∧
        out.edgeBase + 4 * out.numEdges ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + (13 * es.length + 2 * n) ∧
        Memory.WellFormed w s' ∧
        ∃ esOut : List (IndexedEdge n),
          esOut.length = out.numEdges ∧
          esOut.Subperm es ∧
          HoldsIndexedEdges out.edgeBase esOut s'.mem ∧
          esOut.map IndexedEdge.toWeighted = dedupSimpleEdges (es.map IndexedEdge.toWeighted) ∧
          IsSimple (edgeEnds (esOut.map IndexedEdge.toWeighted)) ∧
          ∀ e ∈ es, e.u ≠ e.v →
            ∃ e' ∈ esOut, s(e'.u, e'.v) = s(e.u, e.v) ∧ e'.weight ≤ e.weight :=
  (dedupSimpleEdgesProg_word_spec h16 hwf hin hin_lt hfit).2

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
