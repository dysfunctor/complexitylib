/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.InstDP
public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.Scan
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Pairwise bag-independence Word-RAM scan (`indepBagProg`)

This module certifies the pairwise adjacency-matrix scan testing whether a bit-mask-selected subset
of a materialized bag slice is independent under a flattened `m × m` row-major adjacency matrix:

* `noAdjScanProg` (private): tests non-adjacency of a single vertex `x` against a masked bag tail.
* `indepBagProg`: tests pairwise independence (`indepInst`) across a masked bag slice in
  `bagLen * (2 * bagLen + 1)` memory operations.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.IndepBagArgs`: register arguments for `indepBagProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.indepBagProg`: pairwise bag-independence check.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.indepBagProg_state`: `indepBagProg` leaves memory
  unchanged.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.indepBagProg_spec`: validity, functional correctness
  against `indepInst`, and `bagLen * (2 * bagLen + 1)` cost bound.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.indepBagProg_realizes`: exact-basis Word-RAM
  realization certificate.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Single-vertex non-adjacency scan (`noAdjScanProg`) -/

private structure NoAdjArgs where
  numVerts : ℕ
  adjPtr : ℕ
  x : ℕ
  ptr : ℕ
  len : ℕ
  mask : ℕ

private word_enc_structure encNoAdjArgs : NoAdjArgs where
  numVerts : wordWords, adjPtr : wordWords, x : wordWords, ptr : wordWords, len : wordWords,
  mask : wordWords

private instance : WordEncoding NoAdjArgs := ⟨6, encNoAdjArgs⟩

private structure NoAdjEnv where
  numVerts : ℕ
  adjPtr : ℕ
  x : ℕ

private word_enc_structure encNoAdjEnv : NoAdjEnv where
  numVerts : wordWords, adjPtr : wordWords, x : wordWords

private instance : WordEncoding NoAdjEnv := ⟨3, encNoAdjEnv⟩

private def noAdjStep (p : (NoAdjEnv × (ℕ × ℕ)) × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let env := p.1.1
  let (curM, ok) := p.1.2
  let entry ← Memory.read (env.adjPtr + env.x * env.numVerts + p.2)
  let bit := curM % 2
  let ok' := if ok = 1 then
      if bit = 1 then
        if entry = 0 then 1 else 0
      else 1
    else 0
  pure (curM / 2, ok')

private def noAdjScanProg (args : NoAdjArgs) : Memory.Prog ℕ := do
  let res ← arrayFoldProg noAdjStep ⟨args.numVerts, args.adjPtr, args.x⟩ args.ptr args.len
    (args.mask, 1)
  pure res.2

private theorem noAdjScanProg_state (args : NoAdjArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (noAdjScanProg args) = s := by
  unfold noAdjScanProg
  rw [StateTransitionSpec.clientState_bind, arrayFoldProg_state (fun _ _ => rfl),
    StateTransitionSpec.clientState_pure]

private theorem noAdjScanProg_spec {w m : ℕ} (args : NoAdjArgs) {adjL xs : List ℕ}
    {s : Memory.State}
    (hadj : HoldsIn args.adjPtr adjL s) (hadj_len : adjL.length = m * m)
    (hnv : args.numVerts = m) (hx : args.x < m)
    (hxs : HoldsIn args.ptr xs s) (hlen : xs.length = args.len)
    (hxs_lt : ∀ u ∈ xs, u < m) :
    let adj := fun u v => decide (adjL.getD (u * m + v) 0 ≠ 0)
    Memory.FramedTriple w s (noAdjScanProg args) (2 * args.len) ∅ fun r t =>
      r = (if noAdjInst adj args.x xs args.mask then 1 else 0) ∧ t = s := by
  intro adj
  have hfold := arrayFoldProg_framed (w := w) (c := 1) (step := noAdjStep)
    (env := ⟨args.numVerts, args.adjPtr, args.x⟩) (base := args.ptr) (len := args.len)
    (init := (args.mask, 1)) (s := s)
    (fun k st => (st.2 = 0 ∨ st.2 = 1) ∧
      (st.2 = 1 ∧ noAdjInst adj args.x (xs.drop k) st.1 = true ↔
        noAdjInst adj args.x xs args.mask = true))
    (hlen ▸ hxs.1) ⟨.inr rfl, by simp⟩ fun k hk ⟨curM, ok⟩ ⟨hok, hiff⟩ => by
      have hu_lt : s.mem (args.ptr + k) < m := by
        rw [hxs.get k (by omega)]
        exact hxs_lt _ (List.getElem_mem _)
      have hidx_lt : args.x * m + s.mem (args.ptr + k) < adjL.length := by
        rw [hadj_len]
        calc args.x * m + s.mem (args.ptr + k)
            < args.x * m + m := Nat.add_lt_add_left hu_lt _
          _ = (args.x + 1) * m := by rw [Nat.succ_mul]
          _ ≤ m * m := Nat.mul_le_mul_right _ hx
      have haddr : args.adjPtr + args.x * args.numVerts + s.mem (args.ptr + k) < s.frontier := by
        have := hadj.1
        rw [hnv, Nat.add_assoc]
        omega
      have hentry : s.mem (args.adjPtr + args.x * args.numVerts + s.mem (args.ptr + k)) =
          adjL.getD (args.x * m + s.mem (args.ptr + k)) 0 := by
        rw [hnv, Nat.add_assoc, hadj.getD _ hidx_lt 0]
      dsimp only [noAdjStep]
      framed_triple
      refine ⟨⟨by split_ifs <;> omega, ?_⟩, rfl⟩
      dsimp only
      rw [← hiff, hentry, hxs.get k (by omega), List.drop_eq_getElem_cons (i := k) (by omega)]
      dsimp only [noAdjInst]
      rcases hok with rfl | rfl
      · simp
      · by_cases hbit : curM % 2 = 1 <;> simp [hbit, adj, and_comm]
  unfold noAdjScanProg
  framed_triple
  obtain ⟨⟨hok, hiff⟩, ht⟩ := (framedTriple_iff_realization.mp hfold).2.2.2
  rw [List.drop_of_length_le hlen.le] at hiff
  refine ⟨?_, ht⟩
  rcases hok with h | h <;> simp [h, noAdjInst] at hiff ⊢ <;> simp [hiff]

private theorem noAdjScanProg_realizes :
    Realizes .exact noAdjScanProg WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 2 ∧
        ∃ m adjL xs,
          adjL.length = m * m ∧ args.numVerts = m ∧ args.x < m ∧
          HoldsIn args.adjPtr adjL s ∧ HoldsIn args.ptr xs s ∧ xs.length = args.len ∧
          (∀ u ∈ xs, u < m) ∧
          Fits w (args.adjPtr + m * m) ∧ Fits w (args.ptr + args.len))
      (fun _ _ => 0) := by
  have hstep : Realizes .exact noAdjStep WordEncoding.encode WordEncoding.encode
      (fun w ((env, _), u) _ =>
        Fits w 2 ∧ Fits w (env.adjPtr + env.x * env.numVerts + u)) (fun _ _ => 0) := by
    unfold noAdjStep
    realize
    all_goals first | decide | exact h.1 | exact h.1.of_le (by decide) | exact h.2
  have hfold := realizes_arrayFoldProg (Env := NoAdjEnv) (Acc := ℕ × ℕ)
    (pre := fun w (((env, base), len), _) s =>
      Fits w 2 ∧
      ∃ m adjL xs,
        adjL.length = m * m ∧ env.numVerts = m ∧ env.x < m ∧
        HoldsIn env.adjPtr adjL s ∧ HoldsIn base xs s ∧ xs.length = len ∧
        (∀ u ∈ xs, u < m) ∧
        Fits w (env.adjPtr + m * m) ∧ Fits w (base + len))
    hstep fun w env base len init s _ ⟨h2, m, adjL, xs, hadjL_len, hnv, hx_lt, hadj_h, hxs_h,
      hxs_len, hxs_lt, hadj_fit, hptr_fit⟩ => by
      refine ⟨hptr_fit, fun _ _ => True, trivial, fun k hk _ _ => ?_⟩
      have hu_lt : s.mem (base + k) < m := by
        rw [hxs_h.get k (by omega)]
        exact hxs_lt _ (List.getElem_mem _)
      have hprod_lt : env.x * m + s.mem (base + k) < m * m := by
        calc env.x * m + s.mem (base + k) < env.x * m + m := Nat.add_lt_add_left hu_lt _
          _ = (env.x + 1) * m := by rw [Nat.succ_mul]
          _ ≤ m * m := Nat.mul_le_mul_right m hx_lt
      exact ⟨⟨h2, by rw [hnv]; fits⟩, rfl, trivial⟩
  unfold noAdjScanProg
  realize [hfold]
  · exact h.1.of_le (by decide)
  · exact h.1
  · exact h.2

/-! ### Pairwise bag-independence scan (`indepBagProg`) -/

/-- Register arguments `(numVerts, adjPtr, bagPtr, bagLen, mask)` for `indepBagProg`. -/
structure IndepBagArgs where
  /-- Number of graph vertices `m` (row stride of the adjacency matrix). -/
  numVerts : ℕ
  /-- Base memory address of the `m × m` adjacency matrix. -/
  adjPtr : ℕ
  /-- Base memory address of the bag vertex list. -/
  bagPtr : ℕ
  /-- Length of the bag vertex list. -/
  bagLen : ℕ
  /-- Subset bit mask over the bag vertex list. -/
  mask : ℕ

/-- Faithful five-word encoding of `IndepBagArgs`. -/
word_enc_structure encIndepBagArgs : IndepBagArgs where
  numVerts : wordWords, adjPtr : wordWords, bagPtr : wordWords, bagLen : wordWords, mask : wordWords

instance : WordEncoding IndepBagArgs := ⟨5, encIndepBagArgs⟩

private def indepBagBody (p : (IndepBagArgs × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((args, k), (curM, ok)) := p
  let u ← Memory.read (args.bagPtr + k)
  let bit := curM % 2
  let nextM := curM / 2
  let na ← if bit = 1 then
      noAdjScanProg ⟨args.numVerts, args.adjPtr, u, args.bagPtr + k + 1, args.bagLen - 1 - k, nextM⟩
    else
      pure 1
  pure (nextM, if ok = 1 then na else 0)

/-- Return `1` if the subset of the bag slice selected by `args.mask` is pairwise independent
under the row-major adjacency matrix at `args.adjPtr`, else `0`. -/
def indepBagProg (args : IndepBagArgs) : Memory.Prog ℕ := do
  let res ← forRangeFoldProg indepBagBody args args.bagLen (args.mask, 1)
  pure res.2

private theorem indepBagBody_eval (args : IndepBagArgs) (k curM ok : ℕ) (t : Memory.State) :
    let na := if curM % 2 = 1 then
      (Memory.spec 0).clientResult t
        (noAdjScanProg ⟨args.numVerts, args.adjPtr, t.mem (args.bagPtr + k),
          args.bagPtr + k + 1, args.bagLen - 1 - k, curM / 2⟩)
    else 1
    (Memory.spec 0).clientState t (indepBagBody ((args, k), (curM, ok))) = t ∧
    (Memory.spec 0).clientResult t (indepBagBody ((args, k), (curM, ok))) =
      (curM / 2, if ok = 1 then na else 0) := by
  unfold indepBagBody
  rw [clientState_bind_read, clientResult_bind_read]
  dsimp only
  split
  · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
      noAdjScanProg_state]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- `indepBagProg` is read-only and leaves memory unchanged. -/
theorem indepBagProg_state (args : IndepBagArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (indepBagProg args) = s := by
  unfold indepBagProg
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact forRangeFoldProg_state (fun k st m => (indepBagBody_eval args k st.1 st.2 m).1)
    args.bagLen (args.mask, 1) s

/-- Correctness and `bagLen * (2 * bagLen + 1)` memory-cost bound for `indepBagProg`. -/
theorem indepBagProg_spec {w m : ℕ} (args : IndepBagArgs) {adjL xs : List ℕ}
    {s : Memory.State}
    (hadj : HoldsIn args.adjPtr adjL s) (hadj_len : adjL.length = m * m)
    (hnv : args.numVerts = m)
    (hxs : HoldsIn args.bagPtr xs s) (hlen : xs.length = args.bagLen)
    (hxs_lt : ∀ u ∈ xs, u < m) :
    let adj := fun u v => decide (adjL.getD (u * m + v) 0 ≠ 0)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (indepBagProg args)) ∧
    (Memory.spec 0).clientState s (indepBagProg args) = s ∧
    (Memory.spec 0).clientResult s (indepBagProg args) =
      (if indepInst adj xs args.mask then 1 else 0) ∧
    memoryCost (indepBagProg args) s ≤ args.bagLen * (2 * args.bagLen + 1) := by
  intro adj
  have hxf := hxs.1
  have hloop := forRangeFoldProg_framed_triple (w := w) (s := s) (body := indepBagBody)
    (c := 2 * args.bagLen + 1) (S := ∅) (env := args) (n := args.bagLen) (init := (args.mask, 1))
    (Q := fun st _ => st.2 = if indepInst adj xs args.mask then 1 else 0)
    (fun k st t => t = s ∧ (st.2 = 0 ∨ st.2 = 1) ∧
      (st.2 = 1 ∧ indepInst adj (xs.drop k) st.1 = true ↔ indepInst adj xs args.mask = true))
    ⟨rfl, .inr rfl, by simp⟩
    (fun k hk ⟨curM, ok⟩ t ⟨ht, hok, hiff⟩ _ => by
      subst t
      dsimp only at hok hiff
      have hu_lt : s.mem (args.bagPtr + k) < m := by
        rw [hxs.get k (by omega)]; exact hxs_lt _ (List.getElem_mem _)
      have hrest : HoldsIn (args.bagPtr + k + 1) (xs.drop (k + 1)) s := by
        rw [Nat.add_assoc]; exact hxs.drop (k + 1) (by omega)
      have hna := noAdjScanProg_spec (w := w)
        ⟨args.numVerts, args.adjPtr, s.mem (args.bagPtr + k),
          args.bagPtr + k + 1, args.bagLen - 1 - k, curM / 2⟩
        hadj hadj_len hnv hu_lt hrest (by simp only [List.length_drop]; omega)
        fun v hv => hxs_lt v (List.mem_of_mem_drop hv)
      dsimp only at hna
      unfold indepBagBody
      framed_walk
      all_goals
        refine ⟨rfl, by dsimp only; split_ifs <;> omega, ?_⟩
        rw [← hiff, List.drop_eq_getElem_cons (i := k) (by omega)]
        simp only [hxs.get k (by omega)]
        dsimp only [indepInst]
        rename_i hbit
        rcases hok with h | h
        · simp [h]
        · simp [h, hbit, and_comm, adj])
    fun st t ⟨_, hok, hiff⟩ _ => by
      rw [← hlen, List.drop_length] at hiff
      rcases hok with h | h <;> simp [h, indepInst] at hiff ⊢ <;> simp [hiff]
  have hft : Memory.FramedTriple w s (indepBagProg args) (args.bagLen * (2 * args.bagLen + 1)) ∅
      fun r _ => r = if indepInst adj xs args.mask then 1 else 0 :=
    Memory.FramedTriple.mono (Memory.FramedTriple.call (c₂ := 0) hloop subset_rfl
      fun st _ h _ => Memory.FramedTriple.pure h) (by rw [Nat.mul_comm]; omega) fun _ _ => id
  obtain ⟨hv, hc, -, hres⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hv, indepBagProg_state args s, hres, hc⟩

/-- Exact-basis Word-RAM realization certificate for `indepBagProg`. -/
theorem indepBagProg_realizes :
    Realizes .exact indepBagProg WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 2 ∧
        ∃ m adjL xs,
          adjL.length = m * m ∧ args.numVerts = m ∧
          HoldsIn args.adjPtr adjL s ∧ HoldsIn args.bagPtr xs s ∧ xs.length = args.bagLen ∧
          (∀ u ∈ xs, u < m) ∧
          Fits w (args.adjPtr + m * m) ∧ Fits w (args.bagPtr + args.bagLen))
      (fun _ _ => 0) := by
  have hbody : Realizes .exact indepBagBody WordEncoding.encode WordEncoding.encode
      (fun w ((a, k), _) t =>
        Fits w 2 ∧ k < a.bagLen ∧ Fits w (a.bagPtr + a.bagLen) ∧
        ∃ m adjL xs, adjL.length = m * m ∧ a.numVerts = m ∧
          HoldsIn a.adjPtr adjL t ∧ HoldsIn a.bagPtr xs t ∧ xs.length = a.bagLen ∧
          (∀ u ∈ xs, u < m) ∧ Fits w (a.adjPtr + m * m))
      (fun _ _ => 0) := by
    unfold indepBagBody
    realize [noAdjScanProg_realizes]
    all_goals
      rcases d with ⟨⟨a, k⟩, curM, ok⟩
      obtain ⟨h2, hk, hptr, m, adjL, xs, hadj_l, hnv, hadj_h, hxs_h, hxs_l, hxs_lt, hadj_f⟩ := h
      dsimp only at *
      first
      | exact h2
      | fits
      | omega
      | exact ⟨m, adjL, xs.drop (k + 1), hadj_l, hnv,
          hxs_h.get k (by omega) ▸ hxs_lt _ (List.getElem_mem _), hadj_h,
          Nat.add_assoc a.bagPtr k 1 ▸ hxs_h.drop (k + 1) (by omega),
          by simp only [List.length_drop]; omega, fun v hv => hxs_lt v (List.mem_of_mem_drop hv),
          hadj_f, by wram_omega⟩
  have hloop := realizes_forRangeFoldProg hbody fun ⟨⟨_, _⟩, _, _⟩ _ => by
    rw [indepBagBody, memoryCost_bind']
    exact Nat.le_add_right 1 _
  unfold indepBagProg
  realize [hloop]
  · have := h.1; fits
  · obtain ⟨h2, m, adjL, xs, hadj_l, hnv, hadj_h, hxs_h, hxs_l, hxs_lt, hadj_f, hptr_f⟩ := h
    exact forRangeFoldSafe_of_inv (fun _ _ t => t = s) rfl fun k hk st t ht =>
      ⟨⟨h2, hk, hptr_f, m, adjL, xs, hadj_l, hnv, ht ▸ hadj_h, ht ▸ hxs_h, hxs_l, hxs_lt, hadj_f⟩,
        (indepBagBody_eval d k st.1 st.2 t).1.trans ht⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
