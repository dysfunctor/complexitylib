/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TreeDecomposition.IndependentSetFPT
public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.Scan
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.IndependentSet.MaskOps
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# In-place parent-table accumulation pass (`parentPassProg`)

This module certifies `parentPassProg`, which iterates over all `2 ^ |LP|` parent masks `curS`,
computes `restrictMask LB LP curS` via `restrictMaskProg`, and adds `best[rKey]` in-place into
`tblP[curS]`, with no dependency on `MWISInstance`, `IndepScan`, `WeightScan`, or `ChildPass`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.parentPassPrefix`: prefix-updated list representation
  of `parentPass`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.ParentPassArgs`: register arguments for
  `parentPassProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.parentPassProg`: Word-RAM in-place parent-table
  accumulation loop.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.getD_parentPass_raw`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.mem_parentPassPrefix_le`: agreement with `parentPass`
  and `capO + capB` entry bound.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.parentPassProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.parentPassProg_realizes`: in-place framing outside
  `[tblPPtr, tblPPtr + tblPLen)`, correctness, cost bound, and exact-basis realization certificate.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Prefix-updated list representation of `parentPass` -/

/-- List state of `tblP` after updating the first `k` parent masks in-place. -/
def parentPassPrefix (LB LP oldL bestL : List ℕ) (k : ℕ) : List ℕ :=
  List.ofFn fun i : Fin oldL.length =>
    if i.val < k then oldL[i] + bestL.getD (restrictMask LB LP i.val) 0 else oldL[i]

/-- `parentPassPrefix` preserves the length of `oldL`. -/
theorem length_parentPassPrefix (LB LP oldL bestL : List ℕ) (k : ℕ) :
    (parentPassPrefix LB LP oldL bestL k).length = oldL.length :=
  List.length_ofFn

/-- Pointwise lookup on `parentPassPrefix` at index `s < oldL.length` with `s < k`. -/
theorem getD_parentPassPrefix (LB LP oldL bestL : List ℕ) {k s : ℕ}
    (hs_len : s < oldL.length) (hs_k : s < k) :
    (parentPassPrefix LB LP oldL bestL k).getD s 0 =
      oldL[s] + bestL.getD (restrictMask LB LP s) 0 := by
  simp [parentPassPrefix, List.getD_eq_getElem?_getD, hs_len, hs_k]

private theorem parentPassPrefix_zero (LB LP oldL bestL : List ℕ) :
    parentPassPrefix LB LP oldL bestL 0 = oldL :=
  List.ext_getElem List.length_ofFn fun _ _ _ => by simp [parentPassPrefix]

private theorem parentPassPrefix_step (LB LP oldL bestL : List ℕ) {k : ℕ}
    (hk : k < oldL.length) :
    (parentPassPrefix LB LP oldL bestL k).set k
        (oldL[k] + bestL.getD (restrictMask LB LP k) 0) =
      parentPassPrefix LB LP oldL bestL (k + 1) := by
  refine List.ext_getElem (by simp [parentPassPrefix]) fun i hi1 hi2 => ?_
  rcases eq_or_ne k i with rfl | hik
  · simp [parentPassPrefix]
  · have hlt : (i < k) ↔ (i < k + 1) := by omega
    simp [parentPassPrefix, hik, hlt]

/-- Pointwise formula for `(parentPass LB LP old best c).getD s 0` without requiring `LP.Nodup`. -/
theorem getD_parentPass_raw (LB LP : List ℕ) (old best : Array ℕ) {c s : ℕ}
    (hs : s < c) :
    (parentPass LB LP old best c).getD s 0 =
      old.getD s 0 + best.getD (restrictMask LB LP s) 0 := by
  induction c with
  | zero => omega
  | succ c ih =>
    simp only [parentPass]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, size_parentPass]
    by_cases hsc : s = c
    · simp [hsc]
    · simp only [hsc, ↓reduceIte, ← Array.getD_eq_getD_getElem?, ih (by omega)]

/-- Every entry of `parentPassPrefix` is bounded by `capO + capB`. -/
theorem mem_parentPassPrefix_le {LB LP oldL bestL : List ℕ} {capO capB k : ℕ}
    (hold : ∀ x ∈ oldL, x ≤ capO) (hbest : ∀ x ∈ bestL, x ≤ capB) :
    ∀ x ∈ parentPassPrefix LB LP oldL bestL k, x ≤ capO + capB := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have ho : oldL[i] ≤ capO := hold _ (List.getElem_mem i.isLt)
  split_ifs
  · rw [List.getD_eq_getElem?_getD]
    cases hget : bestL[restrictMask LB LP i.val]? with
    | none => exact Nat.add_le_add ho (Nat.zero_le _)
    | some v => exact Nat.add_le_add ho (hbest v (List.mem_of_getElem? hget))
  · exact ho.trans (Nat.le_add_right _ _)

/-! ### Word-RAM parent pass (`parentPassProg`) -/

/-- Register arguments for `parentPassProg`. -/
structure ParentPassArgs where
  /-- Base memory address of child bag `LB`. -/
  bagBPtr : ℕ
  /-- Length of child bag `LB`. -/
  bagBLen : ℕ
  /-- Base memory address of parent bag `LP`. -/
  bagPPtr : ℕ
  /-- Length of parent bag `LP`. -/
  bagPLen : ℕ
  /-- Base memory address of parent DP table `tblP`. -/
  tblPPtr : ℕ
  /-- Length `2 ^ |LP|` of parent DP table `tblP`. -/
  tblPLen : ℕ
  /-- Base memory address of the scratch `best` array of length `2 ^ |LP|`. -/
  bestPtr : ℕ

/-- Faithful seven-word encoding of `ParentPassArgs`. -/
word_enc_structure encParentPassArgs : ParentPassArgs where
  bagBPtr : wordWords, bagBLen : wordWords, bagPPtr : wordWords, bagPLen : wordWords,
  tblPPtr : wordWords, tblPLen : wordWords, bestPtr : wordWords

instance : WordEncoding ParentPassArgs := ⟨7, encParentPassArgs⟩

private def parentPassBody (p : ParentPassArgs × ℕ) : Memory.Prog Unit := do
  let oldVal ← Memory.read (p.1.tblPPtr + p.2)
  let rKey ← restrictMaskProg ⟨p.1.bagBPtr, p.1.bagBLen, p.1.bagPPtr, p.1.bagPLen, p.2⟩
  let bestVal ← Memory.read (p.1.bestPtr + rKey)
  Memory.write (p.1.tblPPtr + p.2) (oldVal + bestVal)

/-- Accumulate `best[restrictMask LB LP s]` into `tblP[s]` in-place across `0 .. tblPLen - 1`. -/
def parentPassProg (args : ParentPassArgs) : Memory.Prog Unit :=
  forRangeProg parentPassBody args args.tblPLen

/-- Correctness, outside-table framing, and memory-cost bound for `parentPassProg`. -/
theorem parentPassProg_spec {w : ℕ} (args : ParentPassArgs)
    {LB LP oldL bestL : List ℕ} {capO capB : ℕ} {s : Memory.State}
    (hLB : HoldsIn args.bagBPtr LB s) (hlenB : LB.length = args.bagBLen)
    (hLB_disj : args.bagBPtr + args.bagBLen ≤ args.tblPPtr)
    (hLP : HoldsIn args.bagPPtr LP s) (hlenP : LP.length = args.bagPLen)
    (hLP_disj : args.bagPPtr + args.bagPLen ≤ args.tblPPtr)
    (hold : HoldsIn args.tblPPtr oldL s) (hold_len : oldL.length = args.tblPLen)
    (htblP_pow : args.tblPLen = 2 ^ LP.length)
    (hbest_disj : args.tblPPtr + args.tblPLen ≤ args.bestPtr)
    (hbest : HoldsIn args.bestPtr bestL s) (hbest_len : bestL.length = 2 ^ LP.length)
    (hold_le : ∀ x ∈ oldL, x ≤ capO) (hbest_le : ∀ x ∈ bestL, x ≤ capB)
    (hfit_sum : Fits w (capO + capB)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (parentPassProg args)) ∧
    ((Memory.spec 0).clientState s (parentPassProg args)).frontier = s.frontier ∧
    (∀ addr, (addr < args.tblPPtr ∨ args.tblPPtr + args.tblPLen ≤ addr) →
      ((Memory.spec 0).clientState s (parentPassProg args)).mem addr = s.mem addr) ∧
    HoldsIn args.tblPPtr (parentPassPrefix LB LP oldL bestL args.tblPLen)
      ((Memory.spec 0).clientState s (parentPassProg args)) ∧
    memoryCost (parentPassProg args) s ≤
      args.tblPLen * (args.bagPLen * (args.bagBLen + 1) + 3) := by
  have hloop := forRangeProg_framed_triple (w := w) (s := s) (body := parentPassBody)
    (c := args.bagPLen * (args.bagBLen + 1) + 3)
    (S := Set.Ico args.tblPPtr (args.tblPPtr + args.tblPLen))
    (env := args) (n := args.tblPLen)
    (Q := fun t => t.frontier = s.frontier ∧
      HoldsIn args.tblPPtr (parentPassPrefix LB LP oldL bestL args.tblPLen) t)
    (fun k t => t.frontier = s.frontier ∧
      HoldsIn args.tblPPtr (parentPassPrefix LB LP oldL bestL k) t)
    ⟨rfl, by rwa [parentPassPrefix_zero]⟩
    (fun k hk t ⟨hfr, hcur_st⟩ hmod => by
      have hLB_st := hLB.of_modifies hmod fun _ _ _ => by region_omega
      have hLP_st := hLP.of_modifies hmod fun _ _ _ => by region_omega
      have hbest_st := hbest.of_modifies hmod fun _ _ _ => by region_omega
      obtain ⟨hv_rk, hst_rk, hr_rk, hc_rk⟩ :=
        restrictMaskProg_spec (w := w) ⟨args.bagBPtr, args.bagBLen, args.bagPPtr, args.bagPLen, k⟩
          hLB_st hlenB hLP_st hlenP
      dsimp only at hr_rk hc_rk
      have hrk := Memory.FramedTriple.of_readOnly hv_rk hst_rk hr_rk hc_rk
      have hcur_lt : k < oldL.length := by omega
      have hrk_lt : restrictMask LB LP k < bestL.length :=
        hbest_len ▸ restrictMask_lt_two_pow LB LP k
      have hcur_pfx_lt : k < (parentPassPrefix LB LP oldL bestL k).length :=
        (length_parentPassPrefix LB LP oldL bestL k).symm ▸ hcur_lt
      have hcf := hcur_st.1
      have hbf := hbest_st.1
      have holdVal_eq : t.mem (args.tblPPtr + k) = oldL[k] := by
        simpa [parentPassPrefix] using hcur_st.get k hcur_pfx_lt
      have hbestVal_eq : t.mem (args.bestPtr + restrictMask LB LP k) =
          bestL.getD (restrictMask LB LP k) 0 :=
        hbest_st.getD _ hrk_lt 0
      have hnew_fit : Fits w (t.mem (args.tblPPtr + k) +
          t.mem (args.bestPtr + restrictMask LB LP k)) := by
        rw [holdVal_eq, hbest_st.get _ hrk_lt]
        exact hfit_sum.of_le (Nat.add_le_add (hold_le _ (List.getElem_mem hcur_lt))
          (hbest_le _ (List.getElem_mem hrk_lt)))
      unfold parentPassBody
      framed_walk
      refine ⟨hfr, ?_⟩
      rw [← parentPassPrefix_step LB LP oldL bestL hcur_lt, holdVal_eq, hbestVal_eq]
      exact holdsIn_set hcur_st)
    fun _ h _ => h
  obtain ⟨hv, hc, hfr, hS, hpfx⟩ := Memory.FramedTriple.realization_of_frontier_eq
    (hloop.mono (by rw [Nat.mul_comm]) fun _ _ h => h)
  exact ⟨hv, hfr, fun addr haddr => by_contra fun hne => by
    have := hS addr hne; simp only [Set.mem_Ico] at this; omega, hpfx, hc⟩

/-- Exact-basis Word-RAM realization certificate for `parentPassProg`. -/
theorem parentPassProg_realizes :
    Realizes .exact parentPassProg WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 2 ∧
        ∃ LB LP oldL bestL capO capB,
          HoldsIn args.bagBPtr LB s ∧ LB.length = args.bagBLen ∧
          args.bagBPtr + args.bagBLen ≤ args.tblPPtr ∧
          HoldsIn args.bagPPtr LP s ∧ LP.length = args.bagPLen ∧
          args.bagPPtr + args.bagPLen ≤ args.tblPPtr ∧
          HoldsIn args.tblPPtr oldL s ∧ oldL.length = args.tblPLen ∧
          args.tblPLen = 2 ^ args.bagPLen ∧
          args.tblPPtr + args.tblPLen ≤ args.bestPtr ∧
          HoldsIn args.bestPtr bestL s ∧ bestL.length = 2 ^ args.bagPLen ∧
          oldL.foldl max 0 ≤ capO ∧ bestL.foldl max 0 ≤ capB ∧
          Fits w (args.bagBPtr + args.bagBLen) ∧ Fits w (args.bagPPtr + args.bagPLen) ∧
          Fits w (args.tblPPtr + args.tblPLen) ∧ Fits w (2 ^ args.bagPLen) ∧
          Fits w (args.bestPtr + 2 ^ args.bagPLen) ∧ Fits w (capO + capB))
      (fun _ _ => 0) := by
  have hloop : Realizes .exact (fun (a, n) => forRangeProg parentPassBody a n)
      WordEncoding.encode WordEncoding.encode
      (fun w (a, _) _ => Fits w 2 ∧ Fits w (a.bagBPtr + a.bagBLen) ∧
        Fits w (a.bagPPtr + a.bagPLen) ∧ Fits w (2 ^ a.bagPLen)) (fun _ _ => 0) :=
    realizes_forRangeProg_stateless
      (bodySafe := fun w (a, _) _ => Fits w 2 ∧ Fits w (a.bagBPtr + a.bagBLen) ∧
        Fits w (a.bagPPtr + a.bagPLen) ∧ Fits w (2 ^ a.bagPLen))
      (by
        unfold parentPassBody
        realize [restrictMaskProg_realizes] with hv
        all_goals
          rcases hv with ⟨h_rd1, hv1⟩
          obtain ⟨_, hv2⟩ := (validHistory_bind' w (restrictMaskProg _) _ s).mp hv1
          rw [restrictMaskProg_state] at hv2
          try rw [restrictMaskProg_state]
          rcases hv2 with ⟨h_rd2, ⟨_, h_fit⟩, _⟩
          dsimp only [Memory.valid] at h_rd1 h_rd2
          fits [hmem.frontier_fits])
      (fun _ _ => by rw [parentPassBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
      fun _ _ _ _ _ hpre _ _ _ => hpre
  unfold parentPassProg
  realize [hloop]
  all_goals
    obtain ⟨h2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hB, hP, _, hpow, _, _⟩ := h
    first | exact h2 | exact hB | exact hP | exact hpow

end Cslib.Algorithms.WordRAM.TreeDecomposition
