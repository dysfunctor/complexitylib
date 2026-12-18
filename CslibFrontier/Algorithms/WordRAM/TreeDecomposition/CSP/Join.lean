/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.NodeDesc
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.Radix
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM `join` node handler

This module certifies `joinNodeProg` (along with the private loop `joinFillProg`). It combines left
and right child DP tables entrywise by projecting each left-bag assignment onto the right child bag
via `radixProjProg`, and has no dependency on `BagOps`, `ConstraintScan`, `LeafIntro`, or `Forget`.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.JoinNodeArgs`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.joinNodeProg`: `join` node handler.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.joinNodeProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.joinNodeProg_realizes`: correctness and realization
  of `joinNodeProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open SimpleGraph
open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! #### 4. Join node handler (`joinFillProg`, `joinNodeProg`) -/

private structure JoinFillArgs where
  q : ℕ
  lBagPtr : ℕ
  lBagLen : ℕ
  lTblPtr : ℕ
  rBagPtr : ℕ
  rBagLen : ℕ
  rTblPtr : ℕ
  tblPtr : ℕ
  tblLen : ℕ

private word_enc_structure encJoinFillArgs : JoinFillArgs where
  q : wordWords, lBagPtr : wordWords, lBagLen : wordWords, lTblPtr : wordWords,
  rBagPtr : wordWords, rBagLen : wordWords, rTblPtr : wordWords, tblPtr : wordWords,
  tblLen : wordWords

private instance : WordEncoding JoinFillArgs := ⟨9, encJoinFillArgs⟩

private def joinFillStep (p : JoinFillArgs × ℕ) : Memory.Prog ℕ := do
  let a := p.1
  let m := p.2
  let lv ← Memory.read (a.lTblPtr + m)
  let mr ← radixProjProg ⟨a.q, a.lBagPtr, a.lBagLen, m, 0, 0, 0, a.rBagPtr, a.rBagLen⟩
  let rv ← Memory.read (a.rTblPtr + mr)
  Memory.write (a.tblPtr + m) (lv * rv)
  pure (m + 1)

private def joinFillProg (a : JoinFillArgs) : Memory.Prog Unit := do
  let _ ← iterate joinFillStep a a.tblLen 0
  pure ()

private theorem joinFillStep_eval (a : JoinFillArgs) (m : ℕ) (t : Memory.State) :
    let mr := (Memory.spec 0).clientResult t
      (radixProjProg ⟨a.q, a.lBagPtr, a.lBagLen, m, 0, 0, 0, a.rBagPtr, a.rBagLen⟩)
    let lv := t.mem (a.lTblPtr + m)
    let rv := t.mem (a.rTblPtr + mr)
    (Memory.spec 0).clientState t (joinFillStep (a, m)) =
      ⟨Function.update t.mem (a.tblPtr + m) (lv * rv), t.frontier⟩ ∧
    (Memory.spec 0).clientResult t (joinFillStep (a, m)) = m + 1 := by
  unfold joinFillStep
  dsimp only
  rw [clientState_bind_read, clientResult_bind_read, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientResult_bind, radixProjProg_state]
  exact ⟨rfl, rfl⟩

private theorem joinFillProg_spec {w : ℕ} (counting : Bool) (a : JoinFillArgs)
    (hq : 0 < a.q) {left right : NiceTree ℕ} {cs : List (ConstraintTable a.q)} {vars : List ℕ}
    {s : Memory.State}
    (hlBag : HoldsIn a.lBagPtr (bagList left) s)
    (hlBag_len : (bagList left).length = a.lBagLen)
    (hlBag_hi : a.lBagPtr + a.lBagLen ≤ a.tblPtr)
    (hlTbl : HoldsIn a.lTblPtr (dpInstTree counting a.q cs vars left) s)
    (hlTbl_hi : a.lTblPtr + a.tblLen ≤ a.tblPtr)
    (hrBag : HoldsIn a.rBagPtr (bagList right) s)
    (hrBag_len : (bagList right).length = a.rBagLen)
    (hrBag_hi : a.rBagPtr + a.rBagLen ≤ a.tblPtr)
    (hrTbl : HoldsIn a.rTblPtr (dpInstTree counting a.q cs vars right) s)
    (hrTbl_hi : a.rTblPtr + a.q ^ a.rBagLen ≤ a.tblPtr)
    (htblLen : a.tblLen = a.q ^ a.lBagLen)
    (htbl_hi : a.tblPtr + a.tblLen ≤ s.frontier)
    (hfit_cap : Fits w (if counting then a.q ^ activeForgetCount vars (.join left right) else 1)) :
    Memory.FramedTriple w s (joinFillProg a) (a.tblLen * (a.rBagLen * (a.lBagLen + 1) + 3))
      (Set.Ici a.tblPtr) fun _ s₁ =>
        s₁.frontier = s.frontier ∧
        HoldsIn a.tblPtr (dpInstTree counting a.q cs vars (.join left right)) s₁ := by
  let targetTbl := dpInstTree counting a.q cs vars (.join left right)
  have htarget_len : targetTbl.length = a.tblLen := by
    simp [targetTbl, bagList, hlBag_len, htblLen]
  refine tableFillProg_framed joinFillStep a a.tblPtr a.tblLen _ targetTbl s
    htarget_len htbl_hi fun m hm_lt t hfr_t hp_t _ => ?_
  have hlBag_t := hlBag.mono (F := a.tblPtr) (hlBag_len ▸ hlBag_hi) hp_t
  have hrBag_t := hrBag.mono (F := a.tblPtr) (hrBag_len ▸ hrBag_hi) hp_t
  have hlTbl_t := hlTbl.mono (F := a.tblPtr)
    (by rw [length_dpInstTree, hlBag_len, ← htblLen]; exact hlTbl_hi) hp_t
  have hrTbl_t := hrTbl.mono (F := a.tblPtr)
    (by rw [length_dpInstTree, hrBag_len]; exact hrTbl_hi) hp_t
  have hrp := radixProjProg_framed (w := w)
    ⟨a.q, a.lBagPtr, a.lBagLen, m, 0, 0, 0, a.rBagPtr, a.rBagLen⟩
    hlBag_t hlBag_len hrBag_t hrBag_len
  simp only [radixProjAssign_noUpd] at hrp
  let mr := toRadix a.q (bagList right) (ofRadix a.q (bagList left) m)
  have hmr_lt : mr < a.q ^ a.rBagLen := hrBag_len ▸ toRadix_lt hq _ _
  have hm_lv : t.mem (a.lTblPtr + m) = (dpInstTree counting a.q cs vars left).getD m 0 :=
    hlTbl_t.getD m (by rw [length_dpInstTree, hlBag_len, ← htblLen]; exact hm_lt) 0
  have hm_rv : t.mem (a.rTblPtr + mr) = (dpInstTree counting a.q cs vars right).getD mr 0 :=
    hrTbl_t.getD mr (by rw [length_dpInstTree, hrBag_len]; exact hmr_lt) 0
  have hprod_eq : t.mem (a.lTblPtr + m) * t.mem (a.rTblPtr + mr) =
      targetTbl[m]'(htarget_len ▸ hm_lt) := by
    rw [hm_lv, hm_rv]
    simp only [targetTbl, dpInstTree, mr, List.getElem_ofFn]
  have hprod_fit : Fits w (t.mem (a.lTblPtr + m) * t.mem (a.rTblPtr + mr)) :=
    hprod_eq ▸ hfit_cap.of_le
      (mem_dpInstTree_le counting cs vars (.join left right) _ (List.getElem_mem _))
  unfold joinFillStep
  framed_walk
  exact ⟨rfl, by rw [hprod_eq]⟩

private theorem joinFillProg_realizes :
    Realizes .exact joinFillProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        0 < a.q ∧ Fits w 1 ∧ Fits w a.q ∧
        Fits w (a.lBagPtr + a.lBagLen) ∧
        Fits w (a.lTblPtr + a.tblLen) ∧
        Fits w (a.rBagPtr + a.rBagLen) ∧
        Fits w (a.q ^ a.rBagLen) ∧
        Fits w (a.rTblPtr + a.q ^ a.rBagLen) ∧
        Fits w (a.tblPtr + a.tblLen) ∧
        ∃ (lTbl rTbl : List ℕ) (lCap rCap : ℕ),
          a.lTblPtr + a.tblLen ≤ a.tblPtr ∧
          a.rTblPtr + a.q ^ a.rBagLen ≤ a.tblPtr ∧
          HoldsIn a.lTblPtr lTbl s ∧ lTbl.length = a.tblLen ∧ (∀ x ∈ lTbl, x ≤ lCap) ∧
          HoldsIn a.rTblPtr rTbl s ∧ rTbl.length = a.q ^ a.rBagLen ∧ (∀ x ∈ rTbl, x ≤ rCap) ∧
          Fits w (lCap * rCap))
      (fun _ _ => 0) := by
  unfold joinFillProg
  realize [radixProjProg_realizes]
  obtain ⟨hq_pos, h1, hfit_q, hfit_lBag, hfit_lTbl, hfit_rBag, hfit_rPow, hfit_rTbl, hfit_tbl,
    lTbl, rTbl, lCap, rCap, hl_hi, hr_hi, hl_h, hl_len, hl_le, hr_h, hr_len, hr_le, hfit_prod⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun (j : ℕ) (m : ℕ) (t : Memory.State) =>
      j ≤ d.tblLen ∧ m + j = d.tblLen ∧
      HoldsIn d.lTblPtr lTbl t ∧ HoldsIn d.rTblPtr rTbl t)
    (fun j m t ⟨hj_le, hm_eq, hl_t, hr_t⟩ => ?_)
    ⟨le_rfl, Nat.zero_add _, hl_h, hr_h⟩
  have hm_lt : m < d.tblLen := by omega
  have hmr_lt : (Memory.spec 0).clientResult t
      (radixProjProg ⟨d.q, d.lBagPtr, d.lBagLen, m, 0, 0, 0, d.rBagPtr, d.rBagLen⟩) <
        d.q ^ d.rBagLen :=
    radixProjProg_result_lt hq_pos t
  have hlv_le : t.mem (d.lTblPtr + m) ≤ lCap :=
    hl_t.get m (hl_len ▸ hm_lt) ▸ hl_le _ (List.getElem_mem _)
  have hrv_le : t.mem (d.rTblPtr + (Memory.spec 0).clientResult t
      (radixProjProg ⟨d.q, d.lBagPtr, d.lBagLen, m, 0, 0, 0, d.rBagPtr, d.rBagLen⟩)) ≤ rCap :=
    hr_t.get _ (hr_len ▸ hmr_lt) ▸ hr_le _ (List.getElem_mem _)
  obtain ⟨hst_ev, hres_ev⟩ := joinFillStep_eval d m t
  refine ⟨?_, Nat.le_of_succ_le hj_le, ?_, ?_, ?_⟩
  · dsimp only [joinFillStep]
    rw [radixProjProg_state]
    exact ⟨by fits, ⟨hq_pos, h1, hfit_q, by fits, hfit_lBag, hfit_rBag, hfit_rPow⟩,
      by fits, ⟨by fits, by fits⟩, by fits⟩
  · rw [hres_ev]; omega
  · rw [hst_ev]
    exact holdsIn_write_outside hl_t (.inr (by rw [hl_len]; omega))
  · rw [hst_ev]
    exact holdsIn_write_outside hr_t (.inr (by rw [hr_len]; omega))

/-- Register arguments for the `join` node handler `joinNodeProg`. -/
structure JoinNodeArgs where
  /-- Domain size `q`. -/
  q : ℕ
  /-- Base address of the left child's 4-word descriptor slot. -/
  dLeft : ℕ
  /-- Base address of the right child's 4-word descriptor slot. -/
  dRight : ℕ
  /-- Base address of the current node's 4-word descriptor slot. -/
  dCur : ℕ

/-- Faithful four-word encoding of `JoinNodeArgs`. -/
word_enc_structure encJoinNodeArgs : JoinNodeArgs where
  q : wordWords, dLeft : wordWords, dRight : wordWords, dCur : wordWords

instance : WordEncoding JoinNodeArgs := ⟨4, encJoinNodeArgs⟩

/-- Combine two child DP tables entrywise via `radixProjProg` and write the descriptor for a
`join` node. -/
def joinNodeProg (a : JoinNodeArgs) : Memory.Prog Unit := do
  let lBagPtr ← Memory.read a.dLeft
  let lBagLen ← Memory.read (a.dLeft + 1)
  let lTblPtr ← Memory.read (a.dLeft + 2)
  let lTblLen ← Memory.read (a.dLeft + 3)
  let rBagPtr ← Memory.read a.dRight
  let rBagLen ← Memory.read (a.dRight + 1)
  let rTblPtr ← Memory.read (a.dRight + 2)
  let tblPtr ← Memory.allocDirty lTblLen
  let _ ← joinFillProg
    ⟨a.q, lBagPtr, lBagLen, lTblPtr, rBagPtr, rBagLen, rTblPtr, tblPtr, lTblLen⟩
  writeDescProg ⟨a.dCur, lBagPtr, lBagLen, tblPtr, lTblLen⟩

/-- Memory validity, framing, `NodeDescAt`, and cost bound for `joinNodeProg`. -/
theorem joinNodeProg_spec {w F_lo : ℕ} (counting : Bool) (a : JoinNodeArgs)
    (hq : 0 < a.q) {left right : NiceTree ℕ} {cs : List (ConstraintTable a.q)} {vars : List ℕ}
    {s : Memory.State}
    (hleft : NodeDescAt F_lo counting a.q cs vars left a.dLeft s)
    (hright : NodeDescAt F_lo counting a.q cs vars right a.dRight s)
    (hdCur : a.dCur + 4 ≤ F_lo)
    (hFlo : F_lo ≤ s.frontier)
    (hfit_peak : Fits w (s.frontier + a.q ^ (bagList left).length))
    (hfit_cap : Fits w (if counting then a.q ^ activeForgetCount vars (.join left right) else 1)) :
    let sEnd := (Memory.spec 0).clientState s (joinNodeProg a)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (joinNodeProg a)) ∧
    sEnd.frontier ≤ s.frontier + a.q ^ (bagList left).length ∧
    FrameOutsideRange a.dCur (a.dCur + 4) s sEnd ∧
    NodeDescAt F_lo counting a.q cs vars (.join left right) a.dCur sEnd ∧
    memoryCost (joinNodeProg a) s ≤
      12 + a.q ^ (bagList left).length *
        ((bagList right).length * ((bagList left).length + 1) + 3) := by
  have hd_l := hleft.desc_hi
  have hd_r := hright.desc_hi
  let lBagPtr := s.mem a.dLeft
  let lBagLen := (bagList left).length
  let lTblLen := a.q ^ lBagLen
  refine nodeHandler_of_framedTriple (Memory.FramedTriple.drop_fresh ?_)
  let s₁ : Memory.State := ⟨s.mem, s.frontier + lTblLen⟩
  have hp₁ : PreservesBelow s.frontier s s₁ := preservesBelow_allocDirty s lTblLen
  obtain ⟨_, s₂, -, -, hjf_eq, hmod_fill, hs₂_fr, htbl_fill⟩ :=
    (joinFillProg_spec (w := w) counting
      ⟨a.q, lBagPtr, lBagLen, s.mem (a.dLeft + 2), s.mem a.dRight, (bagList right).length,
        s.mem (a.dRight + 2), s.frontier, lTblLen⟩ hq
      (hleft.bag_holds.mono_frontier hp₁) rfl hleft.bag_end_le
      (hleft.tbl_holds.mono_frontier hp₁) hleft.tbl_end_le
      (hright.bag_holds.mono_frontier hp₁) rfl hright.bag_end_le
      (hright.tbl_holds.mono_frontier hp₁) hright.tbl_end_le
      rfl le_rfl hfit_cap).exists_eq
  dsimp only [s₁] at hs₂_fr
  have hlBag_s₂ : HoldsIn lBagPtr (bagList left) s₂ :=
    (hleft.bag_holds.mono_frontier hp₁).of_modifies_Ici hleft.bag_end_le hmod_fill
  obtain ⟨_, sEnd, -, -, hwd_eq, -, hfr_wd, hdesc⟩ :=
    (writeDescProg_nodeDescAt (w := w) (F_lo := F_lo) (counting := counting) (q := a.q)
      (cs := cs) (vars := vars) (S := .join left right) (dCur := a.dCur) (bagPtr := lBagPtr)
      (tblPtr := s.frontier) (s := s₂)
      hdCur hleft.bag_lo hlBag_s₂ hFlo htbl_fill
      (by fits [hleft.bag_end_le]) (by dsimp only [bagList]; fits [hleft.bag_end_le])
      (by fits) (by dsimp only [bagList]; fits)).exists_eq
  unfold joinNodeProg
  framed_triple [hleft.bag_len, hleft.tbl_len, hright.bag_len, hfit_peak]
  · exact ⟨by rw [hfr_wd, hs₂_fr], hdesc⟩
  · dsimp only [lBagLen, lTblLen]
    omega

/-- Exact-basis Word-RAM realization certificate for `joinNodeProg`. -/
theorem joinNodeProg_realizes :
    Realizes .exact joinNodeProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        0 < a.q ∧ Fits w 3 ∧ Fits w a.q ∧
        Fits w (a.dLeft + 3) ∧ Fits w (a.dRight + 2) ∧ Fits w (a.dCur + 3) ∧
        ∃ (F_lo : ℕ) (counting : Bool) (left right : NiceTree ℕ)
          (cs : List (ConstraintTable a.q)) (vars : List ℕ),
          NodeDescAt F_lo counting a.q cs vars left a.dLeft s ∧
          NodeDescAt F_lo counting a.q cs vars right a.dRight s ∧
          Fits w (a.q ^ (bagList right).length) ∧
          Fits w (s.frontier + a.q ^ (bagList left).length) ∧
          Fits w (if counting then a.q ^ activeForgetCount vars (.join left right) else 1))
      (fun _ _ => 0) := by
  unfold joinNodeProg
  realize [joinFillProg_realizes, writeDescProg_realizes]
  all_goals
    obtain ⟨hq, _, hfit_q, hdL, hdR, hdCur, hrest⟩ := h
  all_goals try first
    | exact hq
    | fits
  all_goals
    obtain ⟨F_lo, counting, left, right, cs, vars, hl, hr, hfit_rPow, hfit_peak, hfit_cap⟩ := hrest
    try rw [hl.bag_len]
    try rw [hl.tbl_len]
    try rw [hr.bag_len]
  all_goals try fits [hl.bag_end_le, hr.bag_end_le, hl.tbl_end_le, hr.tbl_end_le]
  let lTblLen := d.q ^ (bagList left).length
  let s₁ := (Memory.spec 0).clientState s (Memory.allocDirty lTblLen)
  have hp₁ : PreservesBelow s.frontier s s₁ := preservesBelow_allocDirty s lTblLen
  let lCap := if counting then d.q ^ activeForgetCount vars left else 1
  let rCap := if counting then d.q ^ activeForgetCount vars right else 1
  have hprod_cap : Fits w (lCap * rCap) := by
    cases counting
    · simpa [lCap, rCap] using hfit_cap
    · simpa only [lCap, rCap, ↓reduceIte, ← Nat.pow_add, activeForgetCount] using hfit_cap
  exact ⟨dpInstTree counting d.q cs vars left, dpInstTree counting d.q cs vars right,
    lCap, rCap, hl.tbl_end_le, hr.tbl_end_le,
    hl.tbl_holds.mono_frontier hp₁, length_dpInstTree _ _ _ _ _,
    mem_dpInstTree_le counting cs vars left,
    hr.tbl_holds.mono_frontier hp₁, length_dpInstTree _ _ _ _ _,
    mem_dpInstTree_le counting cs vars right,
    hprod_cap⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
