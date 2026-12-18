/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.Scan
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Forgotten-vertex weight scan (`forgetWeightProg`)

This module certifies the Word-RAM scan accumulating the total weight `forgetWeight` of child-bag
vertices selected by `mask` that do not appear in the parent bag `LP`, with no dependency on
`MWISInstance`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.ForgetWeightArgs`: register arguments for
  `forgetWeightProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.forgetWeightProg`: forgotten-vertex weight scan.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.forgetWeight_le_foldl_max`: `forgetWeight` is bounded
  by `|LB| * wtL.foldl max 0`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.forgetWeightProg_spec`: validity, functional
  correctness against `forgetWeight`, and `bagBLen * (bagPLen + 2)` cost bound.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.forgetWeightProg_realizes`: exact-basis Word-RAM
  realization certificate.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.forgetWeightProg_result_le`: direct result bound
  `≤ bagBLen * wtL.foldl max 0` derived from `forgetWeightProg_spec`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Register arguments `(wtPtr, bagPPtr, bagPLen, bagBPtr, bagBLen, mask)` for
`forgetWeightProg`. -/
structure ForgetWeightArgs where
  /-- Base memory address of the vertex weight array. -/
  wtPtr : ℕ
  /-- Base memory address of parent bag `LP`. -/
  bagPPtr : ℕ
  /-- Length of parent bag `LP`. -/
  bagPLen : ℕ
  /-- Base memory address of child bag `LB`. -/
  bagBPtr : ℕ
  /-- Length of child bag `LB`. -/
  bagBLen : ℕ
  /-- Subset bit mask over `LB`. -/
  mask : ℕ

/-- Faithful six-word encoding of `ForgetWeightArgs`. -/
word_enc_structure encForgetWeightArgs : ForgetWeightArgs where
  wtPtr : wordWords, bagPPtr : wordWords, bagPLen : wordWords, bagBPtr : wordWords,
  bagBLen : wordWords, mask : wordWords

instance : WordEncoding ForgetWeightArgs := ⟨6, encForgetWeightArgs⟩

private structure ForgetWeightEnv where
  wtPtr : ℕ
  bagPPtr : ℕ
  bagPLen : ℕ

private word_enc_structure encForgetWeightEnv : ForgetWeightEnv where
  wtPtr : wordWords, bagPPtr : wordWords, bagPLen : wordWords

private instance : WordEncoding ForgetWeightEnv := ⟨3, encForgetWeightEnv⟩

private def forgetWeightStep (p : (ForgetWeightEnv × (ℕ × ℕ)) × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let env := p.1.1
  let (curT, acc) := p.1.2
  let wu ← Memory.read (env.wtPtr + p.2)
  let inP ← bagMemProg ⟨p.2, env.bagPPtr, env.bagPLen⟩
  let bit := curT % 2
  let addW := if bit = 1 then (if inP = 0 then wu else 0) else 0
  pure (curT / 2, acc + addW)

/-- Accumulate `forgetWeight` over materialized child bag `LB` relative to parent bag `LP`. -/
def forgetWeightProg (args : ForgetWeightArgs) : Memory.Prog ℕ := do
  let res ← arrayFoldProg forgetWeightStep ⟨args.wtPtr, args.bagPPtr, args.bagPLen⟩
    args.bagBPtr args.bagBLen (args.mask, 0)
  pure res.2

/-- `forgetWeightProg` is read-only and leaves memory unchanged. -/
theorem forgetWeightProg_state (args : ForgetWeightArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (forgetWeightProg args) = s := by
  unfold forgetWeightProg
  rw [StateTransitionSpec.clientState_bind, arrayFoldProg_state (fun x t => by
    dsimp only [forgetWeightStep]
    rw [clientState_bind_read, StateTransitionSpec.clientState_bind, bagMemProg_state,
      StateTransitionSpec.clientState_pure]),
    StateTransitionSpec.clientState_pure]

/-- `forgetWeight` against a weight list `wtL` is bounded by `|LB| * wtL.foldl max 0`. -/
theorem forgetWeight_le_foldl_max (wtL LP : List ℕ) :
    ∀ (LB : List ℕ) (t : ℕ),
      (∀ u ∈ LB, u < wtL.length) →
      forgetWeight (fun u => wtL.getD u 0) LP LB t ≤ LB.length * wtL.foldl max 0
  | [], _, _ => by simp [forgetWeight]
  | u :: rest, t, hus => by
    have hhead :
        (if t % 2 = 1 ∧ memBag u LP = false then wtL.getD u 0 else 0) ≤ wtL.foldl max 0 := by
      split_ifs
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hus u List.mem_cons_self),
          Option.getD_some]
        exact List.mem_le_foldl_max (List.getElem_mem _)
      · exact Nat.zero_le _
    simp only [forgetWeight, List.length_cons]
    calc (if t % 2 = 1 ∧ memBag u LP = false then wtL.getD u 0 else 0) +
            forgetWeight (fun x => wtL.getD x 0) LP rest (t / 2)
        ≤ wtL.foldl max 0 + rest.length * wtL.foldl max 0 :=
          Nat.add_le_add hhead (forgetWeight_le_foldl_max wtL LP rest (t / 2)
            fun v hv => hus v (List.mem_cons_of_mem u hv))
      _ = (rest.length + 1) * wtL.foldl max 0 := by rw [Nat.succ_mul, Nat.add_comm]

/-- Correctness and `bagBLen * (bagPLen + 2)` memory-cost bound for `forgetWeightProg`. -/
theorem forgetWeightProg_spec {w : ℕ} (args : ForgetWeightArgs) {wtL LP LB : List ℕ}
    {s : Memory.State}
    (hwt : HoldsIn args.wtPtr wtL s)
    (hLP : HoldsIn args.bagPPtr LP s) (hlenP : LP.length = args.bagPLen)
    (hLB : HoldsIn args.bagBPtr LB s) (hlenB : LB.length = args.bagBLen)
    (hLB_lt : ∀ u ∈ LB, u < wtL.length) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (forgetWeightProg args)) ∧
    (Memory.spec 0).clientState s (forgetWeightProg args) = s ∧
    (Memory.spec 0).clientResult s (forgetWeightProg args) =
      forgetWeight (fun u => wtL.getD u 0) LP LB args.mask ∧
    memoryCost (forgetWeightProg args) s ≤ args.bagBLen * (args.bagPLen + 2) := by
  have hfold := arrayFoldProg_framed (w := w) (c := args.bagPLen + 1) (step := forgetWeightStep)
    (env := ⟨args.wtPtr, args.bagPPtr, args.bagPLen⟩) (base := args.bagBPtr) (len := args.bagBLen)
    (init := (args.mask, 0)) (s := s)
    (fun k st => st.2 + forgetWeight (fun u => wtL.getD u 0) LP (LB.drop k) st.1 =
      forgetWeight (fun u => wtL.getD u 0) LP LB args.mask)
    (hlenB ▸ hLB.1) (by simp) fun k hk ⟨curT, acc⟩ hacc => by
      have hu : s.mem (args.bagBPtr + k) < wtL.length := by
        rw [hLB.get k (by omega)]
        exact hLB_lt _ (List.getElem_mem _)
      have hbm := bagMemProg_framed (w := w)
        ⟨s.mem (args.bagBPtr + k), args.bagPPtr, args.bagPLen⟩ hLP hlenP
      have hwu : s.mem (args.wtPtr + s.mem (args.bagBPtr + k)) =
          wtL.getD (s.mem (args.bagBPtr + k)) 0 :=
        hwt.getD _ hu 0
      have hwf_hi : args.wtPtr + s.mem (args.bagBPtr + k) < s.frontier := by
        have := hwt.1
        omega
      dsimp only [forgetWeightStep]
      framed_triple
      refine ⟨?_, rfl⟩
      dsimp only
      rw [← hacc, hwu, hLB.get k (by omega), List.drop_eq_getElem_cons (i := k) (by omega)]
      dsimp only [forgetWeight]
      by_cases hbit : curT % 2 = 1 <;> cases memBag LB[k] LP <;> simp [hbit, Nat.add_assoc]
  have hft : Memory.FramedTriple w s (forgetWeightProg args) (args.bagBLen * (args.bagPLen + 2))
      ∅ fun r t => r = forgetWeight (fun u => wtL.getD u 0) LP LB args.mask ∧ t = s := by
    unfold forgetWeightProg
    framed_triple
    · obtain ⟨h, ht⟩ := (framedTriple_iff_realization.mp hfold).2.2.2
      rw [List.drop_of_length_le hlenB.le] at h
      exact ⟨by simpa only [forgetWeight, Nat.add_zero] using h, ht⟩
    · simp only [Nat.add_zero, Nat.mul_comm, le_refl]
  obtain ⟨hv, hc, -, hres, hst⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hv, hst, hres, hc⟩

/-- Result upper bound `≤ bagBLen * wtL.foldl max 0` for `forgetWeightProg`. -/
theorem forgetWeightProg_result_le (args : ForgetWeightArgs) {wtL LP LB : List ℕ}
    {t : Memory.State} (hwt_t : HoldsIn args.wtPtr wtL t)
    (hLP_t : HoldsIn args.bagPPtr LP t) (hLP_len : LP.length = args.bagPLen)
    (hLB_t : HoldsIn args.bagBPtr LB t) (hLB_len : LB.length = args.bagBLen)
    (hLB_lt_wt : ∀ u ∈ LB, u < wtL.length) :
    (Memory.spec 0).clientResult t (forgetWeightProg args) ≤ args.bagBLen * wtL.foldl max 0 := by
  rw [(forgetWeightProg_spec (w := 0) args hwt_t hLP_t hLP_len hLB_t hLB_len hLB_lt_wt).2.2.1,
    ← hLB_len]
  exact forgetWeight_le_foldl_max wtL LP LB args.mask hLB_lt_wt

/-- Exact-basis Word-RAM realization certificate for `forgetWeightProg`. -/
theorem forgetWeightProg_realizes :
    Realizes .exact forgetWeightProg WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 2 ∧
        ∃ wtL LB,
          HoldsIn args.wtPtr wtL s ∧ HoldsIn args.bagBPtr LB s ∧ LB.length = args.bagBLen ∧
          (∀ u ∈ LB, u < wtL.length) ∧
          Fits w (args.wtPtr + wtL.length) ∧
          Fits w (args.bagPPtr + args.bagPLen) ∧ Fits w (args.bagBPtr + args.bagBLen) ∧
          Fits w (args.bagBLen * wtL.foldl max 0))
      (fun _ _ => 0) := by
  have hstep : Realizes .exact forgetWeightStep WordEncoding.encode WordEncoding.encode
      (fun w ((env, (_, acc)), u) s =>
        Fits w 2 ∧ Fits w (env.wtPtr + u) ∧ Fits w (env.bagPPtr + env.bagPLen) ∧
        Fits w (acc + s.mem (env.wtPtr + u))) (fun _ _ => 0) := by
    unfold forgetWeightStep
    realize [bagMemProg_realizes]
    all_goals
      obtain ⟨h2, hwt, hbag, hacc⟩ := h
      first | decide | fits
  have hfold := realizes_arrayFoldProg (Env := ForgetWeightEnv) (Acc := ℕ × ℕ)
    (pre := fun w (((env, base), len), init) s =>
      init.2 = 0 ∧ Fits w 2 ∧
      ∃ wtL LB,
        HoldsIn env.wtPtr wtL s ∧ HoldsIn base LB s ∧ LB.length = len ∧
        (∀ u ∈ LB, u < wtL.length) ∧
        Fits w (env.wtPtr + wtL.length) ∧
        Fits w (env.bagPPtr + env.bagPLen) ∧ Fits w (base + len) ∧
        Fits w (len * wtL.foldl max 0))
    hstep fun w env base len init s _ ⟨hinit, h2, wtL, LB, hwt_h, hLB_h, hLB_len, hLB_lt,
      hfitW, hfitP, hfitB, hfitSum⟩ => by
      let W := wtL.foldl max 0
      refine ⟨hfitB, fun k st => st.2 ≤ k * W, by simp [hinit],
        fun k hk ⟨curT, acc⟩ hacc_le => ?_⟩
      dsimp only at hacc_le
      have hu_lt : s.mem (base + k) < wtL.length := by
        rw [hLB_h.get k (by omega)]
        exact hLB_lt _ (List.getElem_mem _)
      have hwu_le : s.mem (env.wtPtr + s.mem (base + k)) ≤ W :=
        hwt_h.get _ hu_lt ▸ List.mem_le_foldl_max (List.getElem_mem hu_lt)
      have hacc_next : acc + s.mem (env.wtPtr + s.mem (base + k)) ≤ (k + 1) * W := by
        calc acc + s.mem (env.wtPtr + s.mem (base + k))
            ≤ k * W + W := Nat.add_le_add hacc_le hwu_le
          _ = (k + 1) * W := by rw [Nat.succ_mul]
      have hacc_fit : Fits w (acc + s.mem (env.wtPtr + s.mem (base + k))) :=
        hfitSum.of_le (hacc_next.trans (Nat.mul_le_mul_right W hk))
      refine ⟨⟨h2, hfitW.of_le (by omega), hfitP, hacc_fit⟩, ?_, ?_⟩
      · dsimp only [forgetWeightStep]
        rw [clientState_bind_read, StateTransitionSpec.clientState_bind, bagMemProg_state,
          StateTransitionSpec.clientState_pure]
      · dsimp only [forgetWeightStep]
        rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind, bagMemProg_state,
          StateTransitionSpec.clientResult_pure]
        dsimp only
        split_ifs <;> omega
  unfold forgetWeightProg
  realize [hfold]
  · exact h.1
  · exact h.2

end Cslib.Algorithms.WordRAM.TreeDecomposition
