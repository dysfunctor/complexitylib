/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.NodeDesc
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.BagOps
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.Radix
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Word-RAM `forget` node handler

This module certifies `forgetNodeProg` (along with the private loops `forgetInnerProg` and
`forgetFillProg`). It uses `eraseBagProg`, `radixProjProg`, `powProg`, `bagMemProg`, and the shared
descriptor/table-fill infrastructure (`NodeDesc`), and has no dependency on `ConstraintScan`,
`LeafIntro`, or `Join`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.ForgetNodeArgs`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.forgetNodeProg`: `forget` node handler.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.forgetNodeProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.forgetNodeProg_realizes`: correctness and realization
  of `forgetNodeProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open SimpleGraph
open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! #### 3. Forget node handler (`forgetInnerProg`, `forgetFillProg`, `forgetNodeProg`) -/

private structure ForgetInnerArgs where
  mode : ℕ
  q : ℕ
  v : ℕ
  bagPtr : ℕ
  bagLen : ℕ
  m : ℕ
  cBagPtr : ℕ
  cBagLen : ℕ
  cTblPtr : ℕ
  dLim : ℕ

private word_enc_structure encForgetInnerArgs : ForgetInnerArgs where
  mode : wordWords, q : wordWords, v : wordWords, bagPtr : wordWords, bagLen : wordWords,
  m : wordWords, cBagPtr : wordWords, cBagLen : wordWords, cTblPtr : wordWords, dLim : wordWords

private instance : WordEncoding ForgetInnerArgs := ⟨10, encForgetInnerArgs⟩

private def forgetInnerBody (p : (ForgetInnerArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((a, d), acc) := p
  let idx ← radixProjProg ⟨a.q, a.bagPtr, a.bagLen, a.m, a.v, d, 1, a.cBagPtr, a.cBagLen⟩
  let cVal ← Memory.read (a.cTblPtr + idx)
  pure (if a.mode = 1 then acc + cVal else (if cVal = 0 then acc else 1))

private def forgetInnerProg (a : ForgetInnerArgs) : Memory.Prog ℕ :=
  forRangeFoldProg forgetInnerBody a a.dLim 0

private theorem forgetInnerBody_eval (a : ForgetInnerArgs) (d acc : ℕ) (t : Memory.State) :
    let idx := (Memory.spec 0).clientResult t
      (radixProjProg ⟨a.q, a.bagPtr, a.bagLen, a.m, a.v, d, 1, a.cBagPtr, a.cBagLen⟩)
    let cVal := t.mem (a.cTblPtr + idx)
    (Memory.spec 0).clientState t (forgetInnerBody ((a, d), acc)) = t ∧
    (Memory.spec 0).clientResult t (forgetInnerBody ((a, d), acc)) =
      if a.mode = 1 then acc + cVal else (if cVal = 0 then acc else 1) := by
  unfold forgetInnerBody
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
    radixProjProg_state]
  exact ⟨rfl, rfl⟩

private theorem forgetInnerProg_state (a : ForgetInnerArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (forgetInnerProg a) = s :=
  forRangeFoldProg_state (fun d acc t => (forgetInnerBody_eval a d acc t).1) a.dLim 0 s

private theorem forgetInnerProg_spec {w : ℕ} (counting : Bool) (a : ForgetInnerArgs)
    (hq : 0 < a.q) (hmode : a.mode = if counting then 1 else 0)
    {LB cBagL cTbl : List ℕ} {s : Memory.State}
    (hLB : HoldsIn a.bagPtr LB s) (hLB_len : LB.length = a.bagLen)
    (hcBag : HoldsIn a.cBagPtr cBagL s) (hcBag_len : cBagL.length = a.cBagLen)
    (hcTbl : HoldsIn a.cTblPtr cTbl s) (hcTbl_len : cTbl.length = a.q ^ a.cBagLen) :
    let addFn : ℕ → ℕ → ℕ :=
      if counting then (· + ·) else fun acc val => if val = 0 then acc else 1
    Memory.FramedTriple w s (forgetInnerProg a) (a.dLim * (a.cBagLen * (a.bagLen + 1) + 1)) ∅
      fun r t => r = dpAlgFold 0 addFn a.dLim
        (fun d => cTbl.getD (toRadix a.q cBagL (Function.update (ofRadix a.q LB a.m) a.v d)) 0) ∧
        t = s := by
  intro addFn
  set g := fun d => cTbl.getD (toRadix a.q cBagL (Function.update (ofRadix a.q LB a.m) a.v d)) 0
  have htf := hcTbl.1
  exact (forRangeFoldProg_framed_triple (w := w) (s := s) (body := forgetInnerBody)
    (c := a.cBagLen * (a.bagLen + 1) + 1) (S := ∅) (env := a) (n := a.dLim) (init := 0)
    (fun k acc t => t = s ∧ acc = dpAlgFold 0 addFn k g) ⟨rfl, rfl⟩
    (fun k _ acc t ⟨ht, hacc⟩ _ => by
      subst t hacc
      have hrp := radixProjProg_framed (w := w)
        ⟨a.q, a.bagPtr, a.bagLen, a.m, a.v, k, 1, a.cBagPtr, a.cBagLen⟩ hLB hLB_len hcBag hcBag_len
      simp only [radixProjAssign_upd] at hrp
      have hidx_lt :
          toRadix a.q cBagL (Function.update (ofRadix a.q LB a.m) a.v k) < cTbl.length :=
        hcTbl_len ▸ hcBag_len ▸ toRadix_lt hq _ _
      unfold forgetInnerBody
      framed_triple
      refine ⟨rfl, ?_⟩
      rw [hcTbl.getD _ hidx_lt 0, hmode]
      cases counting <;> rfl)
    fun _ _ h _ => ⟨h.2, h.1⟩).mono (Nat.mul_comm _ _).le fun _ _ => id

private theorem forgetInnerProg_realizes :
    Realizes .exact forgetInnerProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        0 < a.q ∧ Fits w 1 ∧ Fits w a.q ∧ Fits w a.m ∧
        Fits w (a.bagPtr + a.bagLen) ∧
        Fits w (a.cBagPtr + a.cBagLen) ∧
        Fits w (a.q ^ a.cBagLen) ∧
        Fits w (a.cTblPtr + a.q ^ a.cBagLen) ∧
        ∃ (cTbl : List ℕ) (cCap : ℕ),
          HoldsIn a.cTblPtr cTbl s ∧
          cTbl.length = a.q ^ a.cBagLen ∧
          (∀ x ∈ cTbl, x ≤ cCap) ∧
          (a.mode = 1 → Fits w (a.dLim * cCap)))
      (fun _ _ => 0) := by
  have hbody : Realizes .exact forgetInnerBody WordEncoding.encode WordEncoding.encode
      (fun w ((a, d), acc) t =>
        0 < a.q ∧ Fits w 1 ∧ Fits w a.q ∧ Fits w a.m ∧
        Fits w (a.bagPtr + a.bagLen) ∧ Fits w (a.cBagPtr + a.cBagLen) ∧
        Fits w (a.q ^ a.cBagLen) ∧
        let idx := (Memory.spec 0).clientResult t
          (radixProjProg ⟨a.q, a.bagPtr, a.bagLen, a.m, a.v, d, 1, a.cBagPtr, a.cBagLen⟩)
        Fits w (a.cTblPtr + idx) ∧
        (a.mode = 1 → Fits w (acc + t.mem (a.cTblPtr + idx))))
      (fun _ _ => 0) := by
    unfold forgetInnerBody
    realize [radixProjProg_realizes]
    all_goals
      obtain ⟨hq_pos, h1, hfit_q, hfit_m, hfit_bag, hfit_cBag, hfit_cPow, hfit_idx, hfit_add⟩ := h
      try rw [radixProjProg_state] at *
      first | exact hfit_add (by assumption) | assumption
  have hloop := realizes_forRangeFoldProg hbody
    fun _ _ => by prog_cost [forgetInnerBody, radixProjProg_state]
  unfold forgetInnerProg
  realize [hloop]
  obtain ⟨hq_pos, h1, hfit_q, hfit_m, hfit_bag, hfit_cBag, hfit_cPow, hfit_cTbl,
    cTbl, cCap, hcTbl_h, hcTbl_len, hcTbl_le, hfit_sumCap⟩ := h
  refine forRangeFoldSafe_of_inv
    (fun k acc t => t = s ∧ if d.mode = 1 then acc ≤ k * cCap else acc ≤ 1)
    ⟨rfl, by split_ifs <;> simp⟩ fun k hk acc t ⟨ht, hacc_bound⟩ => ?_
  subst t
  let rpArgs : RadixProjArgs := ⟨d.q, d.bagPtr, d.bagLen, d.m, d.v, k, 1, d.cBagPtr, d.cBagLen⟩
  have hidx_lt : (Memory.spec 0).clientResult s (radixProjProg rpArgs) < d.q ^ d.cBagLen :=
    radixProjProg_result_lt (args := rpArgs) hq_pos s
  have hlt_len : (Memory.spec 0).clientResult s (radixProjProg rpArgs) < cTbl.length :=
    hcTbl_len ▸ hidx_lt
  have hcVal_le :
      s.mem (d.cTblPtr + (Memory.spec 0).clientResult s (radixProjProg rpArgs)) ≤ cCap :=
    hcTbl_h.get _ hlt_len ▸ hcTbl_le _ (List.getElem_mem hlt_len)
  have hacc_next (hm1 : d.mode = 1) :
      acc + s.mem (d.cTblPtr + (Memory.spec 0).clientResult s (radixProjProg rpArgs)) ≤
        (k + 1) * cCap := by
    simp only [hm1, ↓reduceIte] at hacc_bound
    exact Nat.succ_mul k cCap ▸ Nat.add_le_add hacc_bound hcVal_le
  obtain ⟨hst_ev, hres_ev⟩ := forgetInnerBody_eval d k acc s
  refine ⟨⟨hq_pos, h1, hfit_q, hfit_m, hfit_bag, hfit_cBag, hfit_cPow,
      by dsimp only [rpArgs] at hidx_lt; fits, fun hm1 =>
      (hfit_sumCap hm1).of_le ((hacc_next hm1).trans (Nat.mul_le_mul_right cCap hk))⟩,
    hst_ev, ?_⟩
  rw [hres_ev]
  by_cases hm1 : d.mode = 1
  · simpa only [hm1, ↓reduceIte] using hacc_next hm1
  · simp only [hm1, ↓reduceIte] at hacc_bound ⊢; split_ifs <;> omega

private structure ForgetFillArgs where
  mode : ℕ
  q : ℕ
  v : ℕ
  bagPtr : ℕ
  bagLen : ℕ
  cBagPtr : ℕ
  cBagLen : ℕ
  cTblPtr : ℕ
  dLim : ℕ
  tblPtr : ℕ
  tblLen : ℕ

private word_enc_structure encForgetFillArgs : ForgetFillArgs where
  mode : wordWords, q : wordWords, v : wordWords, bagPtr : wordWords, bagLen : wordWords,
  cBagPtr : wordWords, cBagLen : wordWords, cTblPtr : wordWords, dLim : wordWords,
  tblPtr : wordWords, tblLen : wordWords

private instance : WordEncoding ForgetFillArgs := ⟨11, encForgetFillArgs⟩

private def forgetOuterStep (p : ForgetFillArgs × ℕ) : Memory.Prog ℕ := do
  let a := p.1
  let m := p.2
  let val ← forgetInnerProg
    ⟨a.mode, a.q, a.v, a.bagPtr, a.bagLen, m, a.cBagPtr, a.cBagLen, a.cTblPtr, a.dLim⟩
  Memory.write (a.tblPtr + m) val
  pure (m + 1)

private def forgetFillProg (a : ForgetFillArgs) : Memory.Prog Unit := do
  let _ ← iterate forgetOuterStep a a.tblLen 0
  pure ()

private theorem forgetOuterStep_eval (a : ForgetFillArgs) (m : ℕ) (t : Memory.State) :
    let val := (Memory.spec 0).clientResult t
      (forgetInnerProg
        ⟨a.mode, a.q, a.v, a.bagPtr, a.bagLen, m, a.cBagPtr, a.cBagLen, a.cTblPtr, a.dLim⟩)
    (Memory.spec 0).clientState t (forgetOuterStep (a, m)) =
      ⟨Function.update t.mem (a.tblPtr + m) val, t.frontier⟩ ∧
    (Memory.spec 0).clientResult t (forgetOuterStep (a, m)) = m + 1 := by
  unfold forgetOuterStep
  dsimp only
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
    forgetInnerProg_state,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind]
  exact ⟨rfl, rfl⟩

private theorem forgetFillProg_spec {w : ℕ} (counting : Bool) (a : ForgetFillArgs)
    (hq : 0 < a.q) (hmode : a.mode = if counting then 1 else 0)
    {child : NiceTree ℕ} {cs : List (ConstraintTable a.q)} {vars : List ℕ}
    {s : Memory.State}
    (hdLim : a.dLim = if a.v ∈ vars then a.q else 1)
    (hLB : HoldsIn a.bagPtr ((bagList child).erase a.v) s)
    (hLB_len : ((bagList child).erase a.v).length = a.bagLen)
    (hLB_hi : a.bagPtr + a.bagLen ≤ a.tblPtr)
    (hcBag : HoldsIn a.cBagPtr (bagList child) s)
    (hcBag_len : (bagList child).length = a.cBagLen)
    (hcBag_hi : a.cBagPtr + a.cBagLen ≤ a.tblPtr)
    (hcTbl : HoldsIn a.cTblPtr (dpInstTree counting a.q cs vars child) s)
    (hcTbl_hi : a.cTblPtr + a.q ^ a.cBagLen ≤ a.tblPtr)
    (htblLen : a.tblLen = a.q ^ a.bagLen)
    (htbl_hi : a.tblPtr + a.tblLen ≤ s.frontier)
    (hfit_cap : Fits w (if counting then a.q ^ activeForgetCount vars (.forget a.v child) else 1)) :
    Memory.FramedTriple w s (forgetFillProg a)
      (a.tblLen * (a.dLim * (a.cBagLen * (a.bagLen + 1) + 1) + 1)) (Set.Ici a.tblPtr)
      fun _ s₁ =>
        s₁.frontier = s.frontier ∧
        HoldsIn a.tblPtr (dpInstTree counting a.q cs vars (.forget a.v child)) s₁ := by
  let targetTbl := dpInstTree counting a.q cs vars (.forget a.v child)
  have htarget_len : targetTbl.length = a.tblLen := by
    simp [targetTbl, bagList, hLB_len, htblLen]
  refine tableFillProg_framed forgetOuterStep a a.tblPtr a.tblLen _ targetTbl s
    htarget_len htbl_hi fun m hm_lt t hfr_t hp_t _ => ?_
  have hLB_t := hLB.mono (F := a.tblPtr) (hLB_len ▸ hLB_hi) hp_t
  have hcBag_t := hcBag.mono (F := a.tblPtr) (hcBag_len ▸ hcBag_hi) hp_t
  have hcTbl_t := hcTbl.mono (F := a.tblPtr)
    (by rw [length_dpInstTree, hcBag_len]; exact hcTbl_hi) hp_t
  have hin := forgetInnerProg_spec (w := w) counting
    ⟨a.mode, a.q, a.v, a.bagPtr, a.bagLen, m, a.cBagPtr, a.cBagLen, a.cTblPtr, a.dLim⟩
    hq hmode hLB_t hLB_len hcBag_t hcBag_len hcTbl_t (by rw [length_dpInstTree, hcBag_len])
  obtain ⟨r_in, t_in, -, -, hft_in, -, hrin_eq, hst_in⟩ := hin.exists_eq
  let entryVal := targetTbl[m]'(htarget_len ▸ hm_lt)
  have hval_eq : r_in = entryVal := by
    rw [hrin_eq]
    simp only [entryVal, targetTbl, dpInstTree, List.getElem_ofFn, hdLim]
    by_cases hv : a.v ∈ vars
    · simp [hv]
    · simp only [hv, ↓reduceIte, dpAlgFold]
      cases counting
      · have hlt : toRadix a.q (bagList child)
            (Function.update (ofRadix a.q ((bagList child).erase a.v) m) a.v 0) <
              (dpInstTree false a.q cs vars child).length :=
          (length_dpInstTree false a.q cs vars child).symm ▸ toRadix_lt hq _ _
        have hle := mem_dpInstTree_le false cs vars child _ (List.getElem_mem hlt)
        simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some] at hle ⊢
        split_ifs <;> omega
      · simp
  have hentry_fit : Fits w entryVal :=
    hfit_cap.of_le
      (mem_dpInstTree_le counting cs vars (.forget a.v child) _ (List.getElem_mem _))
  subst hval_eq t_in
  unfold forgetOuterStep
  framed_triple

private theorem forgetFillProg_realizes :
    Realizes .exact forgetFillProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        0 < a.q ∧ Fits w 1 ∧ Fits w a.q ∧
        Fits w (a.bagPtr + a.bagLen) ∧
        Fits w (a.cBagPtr + a.cBagLen) ∧
        Fits w (a.q ^ a.cBagLen) ∧
        Fits w (a.cTblPtr + a.q ^ a.cBagLen) ∧
        Fits w (a.tblPtr + a.tblLen) ∧
        ∃ (cTbl : List ℕ) (cCap : ℕ),
          a.cTblPtr + a.q ^ a.cBagLen ≤ a.tblPtr ∧
          HoldsIn a.cTblPtr cTbl s ∧
          cTbl.length = a.q ^ a.cBagLen ∧
          (∀ x ∈ cTbl, x ≤ cCap) ∧
          (a.mode = 1 → Fits w (a.dLim * cCap)))
      (fun _ _ => 0) := by
  refine Realizes.mono_mul (work := fun a _ => a.tblLen) ?_ 1 fun a s => ?_
  · unfold forgetFillProg
    realize [forgetInnerProg_realizes]
    · obtain ⟨hq_pos, h1, hfit_q, hfit_bag, hfit_cBag, hfit_cPow, hfit_cTbl, hfit_tbl,
        cTbl, cCap, hcTbl_hi, hcTbl_h, hcTbl_len, hcTbl_le, hfit_sumCap⟩ := h
      refine iterationSafe_of_stepInv _ _ w _
        (fun (j : ℕ) (m : ℕ) (t : Memory.State) =>
          j ≤ d.tblLen ∧ m + j = d.tblLen ∧
          HoldsIn d.cTblPtr cTbl t)
        (fun j m t ⟨hj_le, hm_eq, hcTbl_t⟩ => ?_)
        ⟨le_rfl, Nat.zero_add _, hcTbl_h⟩
      obtain ⟨hst_ev, hres_ev⟩ := forgetOuterStep_eval d m t
      refine ⟨?_, Nat.le_of_succ_le hj_le, by rw [hres_ev]; omega, ?_⟩
      · dsimp only [forgetOuterStep]
        exact ⟨⟨hq_pos, h1, hfit_q, by fits, hfit_bag, hfit_cBag, hfit_cPow, hfit_cTbl,
          cTbl, cCap, hcTbl_t, hcTbl_len, hcTbl_le, hfit_sumCap⟩, by fits, by fits⟩
      · rw [hst_ev]
        exact holdsIn_write_outside hcTbl_t (.inr (by rw [hcTbl_len]; omega))
  · unfold forgetFillProg
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hquery : ∀ x m, 1 ≤ memoryCost (forgetOuterStep x) m := fun ⟨a', m'⟩ st => by
      prog_cost [forgetOuterStep, forgetInnerProg_state]
    simpa only [iterationWork_zero, Nat.one_mul] using
      Nat.le_succ_of_le (iterationWork_zero_le forgetOuterStep hquery a a.tblLen 0 s)

/-- Register arguments for the `forget` node handler `forgetNodeProg`. -/
structure ForgetNodeArgs where
  /-- Mode flag (`1` for exact model counting, `0` for satisfiability). -/
  mode : ℕ
  /-- Domain size `q`. -/
  q : ℕ
  /-- Forgotten variable label `v`. -/
  v : ℕ
  /-- Base address of the serialized CSP active-variable list `vars`. -/
  varsPtr : ℕ
  /-- Length of the serialized `vars` list. -/
  varsLen : ℕ
  /-- Base address of the child node's 4-word descriptor slot. -/
  dChild : ℕ
  /-- Base address of the current node's 4-word descriptor slot. -/
  dCur : ℕ

/-- Faithful seven-word encoding of `ForgetNodeArgs`. -/
word_enc_structure encForgetNodeArgs : ForgetNodeArgs where
  mode : wordWords, q : wordWords, v : wordWords, varsPtr : wordWords, varsLen : wordWords,
  dChild : wordWords, dCur : wordWords

instance : WordEncoding ForgetNodeArgs := ⟨7, encForgetNodeArgs⟩

/-- Erase `a.v` from the child bag, aggregate DP entries over `a.v`, and write the descriptor
for a `forget` node. -/
def forgetNodeProg (a : ForgetNodeArgs) : Memory.Prog Unit := do
  let cBagPtr ← Memory.read a.dChild
  let cBagLen ← Memory.read (a.dChild + 1)
  let cTblPtr ← Memory.read (a.dChild + 2)
  let p ← eraseBagProg ⟨a.v, cBagPtr, cBagLen⟩
  let bagPtr := p.1
  let bagLen := p.2
  let tblLen ← powProg ⟨a.q, bagLen⟩
  let tblPtr ← Memory.allocDirty tblLen
  let inVars ← bagMemProg ⟨a.v, a.varsPtr, a.varsLen⟩
  let dLim ← if inVars = 1 then pure a.q else pure 1
  let _ ← forgetFillProg
    ⟨a.mode, a.q, a.v, bagPtr, bagLen, cBagPtr, cBagLen, cTblPtr, dLim, tblPtr, tblLen⟩
  writeDescProg ⟨a.dCur, bagPtr, bagLen, tblPtr, tblLen⟩

/-- Memory validity, framing, `NodeDescAt`, and cost bound for `forgetNodeProg`. -/
theorem forgetNodeProg_spec {w F_lo : ℕ} (counting : Bool) (a : ForgetNodeArgs)
    (hq : 0 < a.q) (hmode : a.mode = if counting then 1 else 0)
    {child : NiceTree ℕ} {cs : List (ConstraintTable a.q)} {vars : List ℕ}
    {s : Memory.State}
    (hvars : HoldsIn a.varsPtr vars s)
    (hvars_len : vars.length = a.varsLen)
    (hfit_bag_elems : ∀ u ∈ bagList child, Fits w u)
    (hchild : NodeDescAt F_lo counting a.q cs vars child a.dChild s)
    (hdCur : a.dCur + 4 ≤ F_lo)
    (hFlo : F_lo ≤ s.frontier)
    (hfit_peak : Fits w (s.frontier +
      max (bagList child).length
        (((bagList child).erase a.v).length + a.q ^ ((bagList child).erase a.v).length)))
    (hfit_cap : Fits w (if counting then a.q ^ activeForgetCount vars (.forget a.v child) else 1)) :
    let LB := (bagList child).erase a.v
    let sEnd := (Memory.spec 0).clientState s (forgetNodeProg a)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (forgetNodeProg a)) ∧
    sEnd.frontier ≤ s.frontier + (LB.length + a.q ^ LB.length) ∧
    FrameOutsideRange a.dCur (a.dCur + 4) s sEnd ∧
    NodeDescAt F_lo counting a.q cs vars (.forget a.v child) a.dCur sEnd ∧
    memoryCost (forgetNodeProg a) s ≤
      14 + 3 * (bagList child).length + LB.length + a.varsLen +
        a.q ^ LB.length *
          (a.q * ((bagList child).length * (LB.length + 1) + 1) + 1) := by
  have hd_ch := hchild.desc_hi
  let cBagPtr := s.mem a.dChild
  let cBagLen := (bagList child).length
  let cTblPtr := s.mem (a.dChild + 2)
  let LB := (bagList child).erase a.v
  let bagLen := LB.length
  let tblLen := a.q ^ bagLen
  let dLim := if a.v ∈ vars then a.q else 1
  have hdLim_le : dLim ≤ a.q := by dsimp only [dLim]; split_ifs <;> omega
  have hmul_dLim :
      tblLen * (dLim * (cBagLen * (bagLen + 1) + 1) + 1) ≤
        tblLen * (a.q * (cBagLen * (bagLen + 1) + 1) + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hdLim_le) 1)
  refine nodeHandler_of_framedTriple (Memory.FramedTriple.drop_fresh ?_)
  change Fits w (s.frontier + max cBagLen (bagLen + tblLen)) at hfit_peak
  obtain ⟨p, s₁, -, -, hft_er_eq, hmod_er, rfl, hs₁_fr, hLB_s₁⟩ :=
    (eraseBagProg_framed (w := w) ⟨a.v, cBagPtr, cBagLen⟩ hchild.bag_holds rfl hfit_bag_elems
      (show Fits w (s.frontier + bagLen) by fits)).exists_eq
  dsimp only at hs₁_fr hLB_s₁
  change s₁.frontier = s.frontier + bagLen at hs₁_fr
  have hft_pow := powProg_framed (w := w) (s := s₁) ⟨a.q, bagLen⟩ (by omega)
  have hfit_tbl : Fits w (s₁.frontier + tblLen) := hs₁_fr ▸ by fits
  have hp_s_s₂ : PreservesBelow s.frontier s ⟨s₁.mem, s₁.frontier + tblLen⟩ :=
    ⟨le_rfl, by dsimp only; omega, fun x hx => hmod_er.2 x hx (Set.notMem_empty x)⟩
  have hft_bm := bagMemProg_framed (w := w) ⟨a.v, a.varsPtr, a.varsLen⟩
    (hvars.mono_frontier hp_s_s₂) hvars_len
  have hite : ∀ k : ℕ → Memory.Prog Unit,
      (if (if memBag a.v vars then 1 else 0) = 1 then pure a.q >>= k else pure 1 >>= k) =
        k dLim := fun k => by by_cases hv : a.v ∈ vars <;> simp [dLim, memBag_eq_decide, hv]
  have hp₂ : PreservesBelow s₁.frontier s₁ ⟨s₁.mem, s₁.frontier + tblLen⟩ :=
    preservesBelow_allocDirty s₁ tblLen
  obtain ⟨_, s₃, -, -, hft_fill_eq, hmod_fill, hs₃_fr, htbl_fill⟩ :=
    (forgetFillProg_spec (w := w) counting
      ⟨a.mode, a.q, a.v, s.frontier, bagLen, cBagPtr, cBagLen, cTblPtr, dLim,
        s₁.frontier, tblLen⟩
      hq hmode rfl (hLB_s₁.mono_frontier hp₂) rfl (hs₁_fr ▸ le_rfl)
      (hchild.bag_holds.mono_frontier hp_s_s₂) rfl (hchild.bag_end_le.trans (by dsimp only; omega))
      (hchild.tbl_holds.mono_frontier hp_s_s₂) (hchild.tbl_end_le.trans (by dsimp only; omega))
      rfl le_rfl hfit_cap).exists_eq
  dsimp only at hs₃_fr htbl_fill
  have hLB_s₃ : HoldsIn s.frontier LB s₃ :=
    (hLB_s₁.mono_frontier hp₂).of_modifies_Ici (by rw [hs₁_fr]) hmod_fill
  obtain ⟨_, sEnd, -, -, hwd_eq, -, hfr_wd, hdesc⟩ :=
    (writeDescProg_nodeDescAt (w := w) (F_lo := F_lo) (counting := counting) (q := a.q)
      (cs := cs) (vars := vars) (S := .forget a.v child) (dCur := a.dCur) (bagPtr := s.frontier)
      (tblPtr := s₁.frontier) (s := s₃)
      hdCur hFlo hLB_s₃ (by omega) htbl_fill
      (by fits) (show Fits w bagLen by fits)
      (hs₁_fr ▸ (show Fits w (s.frontier + bagLen) by fits))
      (show Fits w tblLen by fits)).exists_eq
  unfold forgetNodeProg
  framed_triple [hchild.bag_len, hite]
  · exact ⟨by rw [hfr_wd, hs₃_fr, hs₁_fr, Nat.add_assoc], hdesc⟩
  · dsimp only [cBagLen, bagLen, tblLen, LB] at hmul_dLim ⊢
    omega

/-- Exact-basis Word-RAM realization certificate for `forgetNodeProg`. -/
theorem forgetNodeProg_realizes :
    Realizes .exact forgetNodeProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        0 < a.q ∧ Fits w 3 ∧ Fits w a.q ∧
        Fits w (a.varsPtr + a.varsLen) ∧
        Fits w (a.dChild + 3) ∧ Fits w (a.dCur + 3) ∧
        ∃ (F_lo : ℕ) (counting : Bool) (child : NiceTree ℕ)
          (cs : List (ConstraintTable a.q)) (vars : List ℕ),
          a.mode = (if counting then 1 else 0) ∧
          HoldsIn a.varsPtr vars s ∧
          vars.length = a.varsLen ∧
          (∀ u ∈ bagList child, Fits w u) ∧
          NodeDescAt F_lo counting a.q cs vars child a.dChild s ∧
          F_lo ≤ s.frontier ∧
          Fits w (a.q ^ (bagList child).length) ∧
          Fits w (s.frontier +
            max (bagList child).length
              (((bagList child).erase a.v).length + a.q ^ ((bagList child).erase a.v).length)) ∧
          Fits w (if counting then a.q ^ activeForgetCount vars (.forget a.v child) else 1))
      (fun _ _ => 0) := by
  unfold forgetNodeProg
  realize [eraseBagProg_realizes, powProg_realizes, bagMemProg_realizes,
    forgetFillProg_realizes, writeDescProg_realizes]
  all_goals
    obtain ⟨hq, h3, hfit_q, hfit_vars, hdCh, hdCur, hrest⟩ := h
  all_goals try first
    | exact hq
    | fits
  all_goals
    obtain ⟨F_lo, counting, child, cs, vars, hmode, hvars_h, hvars_len, hfit_elems, hch, hFlo,
      hfit_cPow, hfit_peak, hfit_cap⟩ := hrest
    rw [hch.bag_len]
    have hch_bag := hch.bag_end_le
    have hch_tbl := hch.tbl_end_le
  all_goals try first
    | fits
    | exact ⟨bagList child, hch.bag_holds, rfl, hch.bag_end_le, hfit_elems, by fits⟩
  all_goals
    obtain ⟨_, hr_er, hfr_er, hp_er, _, _⟩ :=
      eraseBagProg_spec (w := w) ⟨d.v, s.mem d.dChild, (bagList child).length⟩
        hch.bag_holds rfl hfit_elems (by dsimp only; fits)
    dsimp only at hr_er hfr_er
    let s₁ :=
      (Memory.spec 0).clientState s (eraseBagProg ⟨d.v, s.mem d.dChild, (bagList child).length⟩)
    rw [hr_er]; dsimp only
    try rw [powProg_state]
    try rw [powProg_result]; dsimp only
    let bagLen := ((bagList child).erase d.v).length
    let tblLen := d.q ^ bagLen
  all_goals try ((try rw [hfr_er]); fits)
  all_goals
    let s₂ := (Memory.spec 0).clientState s₁ (Memory.allocDirty tblLen)
    have hp_all : PreservesBelow s.frontier s s₂ :=
      hp_er.trans ((preservesBelow_allocDirty s₁ tblLen).mono_bound (by rw [hfr_er]; omega))
    rw [bagMemProg_state]
    let cCap := if counting then d.q ^ activeForgetCount vars child else 1
    have hex_fill (dLim : ℕ) (hdLim : dLim = 1 ∨ (dLim = d.q ∧ d.v ∈ vars)) :
        ∃ (cTbl : List ℕ) (cCap' : ℕ),
          s.mem (d.dChild + 2) + d.q ^ (bagList child).length ≤ s₁.frontier ∧
          HoldsIn (s.mem (d.dChild + 2)) cTbl s₂ ∧
          cTbl.length = d.q ^ (bagList child).length ∧
          (∀ x ∈ cTbl, x ≤ cCap') ∧
          (d.mode = 1 → Fits w (dLim * cCap')) := by
      refine ⟨dpInstTree counting d.q cs vars child, cCap, by rw [hfr_er]; omega,
        hch.tbl_holds.mono_frontier hp_all, length_dpInstTree _ _ _ _ _,
        mem_dpInstTree_le counting cs vars child, fun hm1 => ?_⟩
      cases counting
      · exact absurd hm1 (by simp [hmode])
      · simp only [cCap, ↓reduceIte] at hfit_cap ⊢
        rcases hdLim with rfl | ⟨rfl, hv⟩
        · exact Nat.one_mul _ ▸ hfit_cap.of_le
            (Nat.pow_le_pow_right hq (activeForgetCount_le_forget vars d.v child))
        · simpa only [activeForgetCount, ite_eq_left hv, Nat.pow_succ, Nat.mul_comm] using hfit_cap
    first
    | exact hex_fill 1 (.inl rfl)
    | exact hex_fill d.q (.inr ⟨rfl, by
        have hspec := (bagMemProg_spec (w := w) ⟨d.v, d.varsPtr, d.varsLen⟩
          (hvars_h.mono_frontier hp_all) hvars_len).2.2.1
        simp only [hch.bag_len, hr_er, powProg_result] at hc
        rw [powProg_state] at hc
        change (Memory.spec 0).clientResult s₂ (bagMemProg ⟨d.v, d.varsPtr, d.varsLen⟩) = 1 at hc
        rw [hspec, memBag_eq_decide] at hc
        by_contra hv
        simp [hv] at hc⟩)

end Cslib.Algorithms.WordRAM.TreeDecomposition
