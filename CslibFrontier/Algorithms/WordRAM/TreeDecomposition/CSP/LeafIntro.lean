/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.NodeDesc
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.ConstraintScan
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Word-RAM `leaf` and `introduce` node handlers

This module certifies `leafNodeProg` and `introNodeProg` (along with the private helper
`introFillProg`). It builds in parallel with the `Forget` and `Join` handler
modules.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.LeafNodeArgs`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.leafNodeProg`: `leaf` node handler.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.IntroNodeArgs`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.introNodeProg`: `introduce` node handler.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.leafNodeProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.leafNodeProg_realizes`: correctness and realization
  of `leafNodeProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.introNodeProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.introNodeProg_realizes`: correctness and realization
  of `introNodeProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open SimpleGraph
open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! #### 1. Leaf node handler (`leafNodeProg`) -/

/-- Register arguments for the `leaf` node handler `leafNodeProg`. -/
structure LeafNodeArgs where
  /-- Base address of the serialized constraint-table array. -/
  consRawPtr : ℕ
  /-- Number of serialized constraint tables. -/
  numCons : ℕ
  /-- Base address of the 4-word destination descriptor slot. -/
  dCur : ℕ

/-- Faithful three-word encoding of `LeafNodeArgs`. -/
word_enc_structure encLeafNodeArgs : LeafNodeArgs where
  consRawPtr : wordWords, numCons : wordWords, dCur : wordWords

instance : WordEncoding LeafNodeArgs := ⟨3, encLeafNodeArgs⟩

/-- Allocate and populate the 1-entry DP table and descriptor for a `leaf` node. -/
def leafNodeProg (a : LeafNodeArgs) : Memory.Prog Unit := do
  let ok ← checkLeafConstraintsProg (a.consRawPtr, a.numCons)
  let tblPtr ← Memory.allocDirty 1
  Memory.write tblPtr ok
  writeDescProg ⟨a.dCur, tblPtr, 0, tblPtr, 1⟩

/-- Memory validity, framing, `NodeDescAt`, and cost bound for `leafNodeProg`. -/
theorem leafNodeProg_spec {w q F_lo : ℕ} (counting : Bool) (hq : 0 < q)
    (a : LeafNodeArgs) {cs : List (ConstraintTable q)} {vars : List ℕ} {s : Memory.State}
    (hcs : HoldsIn a.consRawPtr (cs.flatMap ConstraintTable.encode) s)
    (hcs_len : cs.length = a.numCons)
    (hdCur : a.dCur + 4 ≤ F_lo)
    (hFlo : F_lo ≤ s.frontier)
    (hfit_fr1 : Fits w (s.frontier + 1)) :
    let sEnd := (Memory.spec 0).clientState s (leafNodeProg a)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (leafNodeProg a)) ∧
    sEnd.frontier ≤ s.frontier + 1 ∧
    FrameOutsideRange a.dCur (a.dCur + 4) s sEnd ∧
    NodeDescAt F_lo counting q cs vars .leaf a.dCur sEnd ∧
    memoryCost (leafNodeProg a) s ≤ 6 + 3 * a.numCons := by
  obtain ⟨hv_cl, hst_cl, hr_cl, hc_cl⟩ :=
    checkLeafConstraintsProg_spec (w := w) hq (a.consRawPtr, a.numCons) hcs hcs_len
  have hcl := Memory.FramedTriple.of_readOnly hv_cl hst_cl hr_cl hc_cl
  let okVal := if cs.all fun ct => !decide (ct.scope = []) || ct.eval (fun _ => 0) then 1 else 0
  have hok_fit : Fits w okVal := by dsimp only [okVal]; split_ifs <;> fits
  refine nodeHandler_of_framedTriple (Memory.FramedTriple.drop_fresh ?_)
  obtain ⟨_, sEnd, -, -, hwd_eq, -, hfr_wd, hdesc⟩ :=
    (writeDescProg_nodeDescAt (w := w) (F_lo := F_lo) (counting := counting) (q := q)
      (cs := cs) (vars := vars) (S := .leaf) (dCur := a.dCur) (bagPtr := s.frontier)
      (tblPtr := s.frontier) (s := ⟨Function.update s.mem s.frontier okVal, s.frontier + 1⟩)
      hdCur hFlo (HoldsIn.nil (by dsimp only; omega)) hFlo
      (HoldsIn.cons_iff.mpr ⟨by simp, Function.update_self _ _ _,
        HoldsIn.nil (by dsimp only; omega)⟩)
      (by fits) (by simp only [bagList, List.length_nil]; fits) (by fits)
      (by simp only [bagList, List.length_nil, Nat.pow_zero]; fits)).exists_eq
  unfold leafNodeProg
  framed_triple
  exact ⟨hfr_wd.le, hdesc⟩

/-- Exact-basis Word-RAM realization certificate for `leafNodeProg`. -/
theorem leafNodeProg_realizes :
    Realizes .exact leafNodeProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        Fits w 2 ∧
        Fits w (a.dCur + 3) ∧
        ∃ (q : ℕ) (cs : List (ConstraintTable q)),
          0 < q ∧
          cs.length = a.numCons ∧
          HoldsIn a.consRawPtr (cs.flatMap ConstraintTable.encode) s ∧
          Fits w (a.consRawPtr + (cs.flatMap ConstraintTable.encode).length))
      (fun _ _ => 0) := by
  unfold leafNodeProg
  realize [checkLeafConstraintsProg_realizes, writeDescProg_realizes]
  all_goals try fits [h.1, h.2.1]
  obtain ⟨_, _, q, cs, hq, hlen, hcs, hend⟩ := h
  exact ⟨q, cs, hq, hlen, hcs, hend⟩

/-! #### 2. Introduce node handler (`introFillProg` & `introNodeProg`) -/

private structure IntroFillArgs where
  q : ℕ
  v : ℕ
  bagPtr : ℕ
  bagLen : ℕ
  consRawPtr : ℕ
  numCons : ℕ
  cTblPtr : ℕ
  tblPtr : ℕ
  tblLen : ℕ

private word_enc_structure encIntroFillArgs : IntroFillArgs where
  q : wordWords, v : wordWords, bagPtr : wordWords, bagLen : wordWords, consRawPtr : wordWords,
  numCons : wordWords, cTblPtr : wordWords, tblPtr : wordWords, tblLen : wordWords

private instance : WordEncoding IntroFillArgs := ⟨9, encIntroFillArgs⟩

private def introFillStep (p : IntroFillArgs × ℕ) : Memory.Prog ℕ := do
  let a := p.1
  let m := p.2
  let cVal ← Memory.read (a.cTblPtr + m / a.q)
  let ok ← checkIntroConstraintsProg ⟨a.q, a.v, a.bagPtr, a.bagLen, m, a.consRawPtr, a.numCons⟩
  let val := if ok = 1 then cVal else 0
  Memory.write (a.tblPtr + m) val
  pure (m + 1)

private def introFillProg (a : IntroFillArgs) : Memory.Prog Unit := do
  let _ ← iterate introFillStep a a.tblLen 0
  pure ()

private theorem introFillStep_eval (a : IntroFillArgs) (m : ℕ) (t : Memory.State) :
    let ok := (Memory.spec 0).clientResult t
      (checkIntroConstraintsProg ⟨a.q, a.v, a.bagPtr, a.bagLen, m, a.consRawPtr, a.numCons⟩)
    let cVal := t.mem (a.cTblPtr + m / a.q)
    let val := if ok = 1 then cVal else 0
    (Memory.spec 0).clientState t (introFillStep (a, m)) =
      ⟨Function.update t.mem (a.tblPtr + m) val, t.frontier⟩ ∧
    (Memory.spec 0).clientResult t (introFillStep (a, m)) = m + 1 := by
  unfold introFillStep
  dsimp only
  rw [clientState_bind_read, clientResult_bind_read, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientResult_bind, checkIntroConstraintsProg_state,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind]
  exact ⟨rfl, rfl⟩

private theorem introFillProg_spec {w : ℕ} (counting : Bool) (a : IntroFillArgs)
    (hq : 0 < a.q) {child : NiceTree ℕ} {cs : List (ConstraintTable a.q)} {vars : List ℕ}
    {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hLB : HoldsIn a.bagPtr (a.v :: bagList child) s)
    (hLB_len : (a.v :: bagList child).length = a.bagLen)
    (hLB_hi : a.bagPtr + a.bagLen ≤ a.tblPtr)
    (hcs : HoldsIn a.consRawPtr (cs.flatMap ConstraintTable.encode) s)
    (hcs_len : cs.length = a.numCons)
    (hcs_hi : a.consRawPtr + (cs.flatMap ConstraintTable.encode).length ≤ a.tblPtr)
    (hcTbl : HoldsIn a.cTblPtr (dpInstTree counting a.q cs vars child) s)
    (hcTbl_hi : a.cTblPtr + a.q ^ (bagList child).length ≤ a.tblPtr)
    (htblLen : a.tblLen = a.q ^ a.bagLen)
    (htbl_hi : a.tblPtr + a.tblLen ≤ s.frontier) :
    Memory.FramedTriple w s (introFillProg a)
      (a.tblLen * (2 + 3 * a.numCons +
        (cs.map fun ct => ct.scope.length).sum * (2 * a.bagLen + 3)))
      (Set.Ici a.tblPtr) fun _ s₁ =>
        s₁.frontier = s.frontier ∧
        HoldsIn a.tblPtr (dpInstTree counting a.q cs vars (.introduce a.v child)) s₁ := by
  let targetTbl := dpInstTree counting a.q cs vars (.introduce a.v child)
  have htarget_len : targetTbl.length = a.tblLen := by
    simp [targetTbl, bagList, hLB_len, htblLen]
  have hm_pow : a.tblLen = a.q * a.q ^ (bagList child).length := by
    rw [htblLen, ← hLB_len, List.length_cons, Nat.pow_succ, Nat.mul_comm]
  refine tableFillProg_framed introFillStep a a.tblPtr a.tblLen _ targetTbl s
    htarget_len htbl_hi fun m hm_lt t hfr_t hp_t _ => ?_
  have hdiv_lt : m / a.q < a.q ^ (bagList child).length := by
    rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm]
    omega
  have hcTbl_t := hcTbl.mono (F := a.tblPtr) (by simpa using hcTbl_hi) hp_t
  have hLB_t := hLB.mono (F := a.tblPtr) (hLB_len ▸ hLB_hi) hp_t
  have hcs_t := hcs.mono (F := a.tblPtr) hcs_hi hp_t
  obtain ⟨hv_ci, hst_ci, hr_ci, hc_ci⟩ := checkIntroConstraintsProg_spec (w := w)
    ⟨a.q, a.v, a.bagPtr, a.bagLen, m, a.consRawPtr, a.numCons⟩ hq hLB_t hLB_len hcs_t hcs_len
  dsimp only at hr_ci hc_ci
  have hci := Memory.FramedTriple.of_readOnly hv_ci hst_ci hr_ci hc_ci
  have hm_cval : t.mem (a.cTblPtr + m / a.q) =
      (dpInstTree counting a.q cs vars child).getD (m / a.q) 0 :=
    hcTbl_t.getD _ (by simpa only [length_dpInstTree] using hdiv_lt) 0
  have hcval_fit : Fits w (t.mem (a.cTblPtr + m / a.q)) :=
    (hp_t.2.2 (a.cTblPtr + m / a.q) (by omega)) ▸ hwf.mem_fits _
  let cond := cs.all fun ct =>
    !(decide (ct.scope.toFinset ⊆ (a.v :: bagList child).toFinset) &&
      decide (a.v ∈ ct.scope)) ||
      ct.eval (ofRadix a.q (a.v :: bagList child) m)
  have hval_eq :
      (if (if cond then 1 else 0) = 1 then t.mem (a.cTblPtr + m / a.q) else 0) =
        targetTbl[m]'(htarget_len ▸ hm_lt) := by
    rw [hm_cval]
    simp only [targetTbl, dpInstTree, List.getElem_ofFn, cond]
    rcases Bool.eq_false_or_eq_true cond with hcond | hcond <;>
      simp only [cond] at hcond <;> simp only [hcond] <;> rfl
  have hval_fit :
      Fits w (if (if cond then 1 else 0) = 1 then t.mem (a.cTblPtr + m / a.q) else 0) := by
    split <;> fits
  unfold introFillStep
  framed_walk
  exact ⟨rfl, by rw [hval_eq]⟩

private theorem introFillProg_realizes :
    Realizes .exact introFillProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        0 < a.q ∧ Fits w 2 ∧ Fits w a.q ∧
        Fits w (a.bagPtr + a.bagLen) ∧
        Fits w (a.cTblPtr + a.tblLen) ∧
        Fits w (a.tblPtr + a.tblLen) ∧
        ∃ cs : List (ConstraintTable a.q),
          cs.length = a.numCons ∧
          a.consRawPtr + (cs.flatMap ConstraintTable.encode).length ≤ a.tblPtr ∧
          HoldsIn a.consRawPtr (cs.flatMap ConstraintTable.encode) s ∧
          Fits w (a.consRawPtr + (cs.flatMap ConstraintTable.encode).length))
      (fun _ _ => 0) := by
  unfold introFillProg
  realize [checkIntroConstraintsProg_realizes]
  obtain ⟨hq_pos, h2, hfit_q, hfit_bag, hfit_cTbl, hfit_tbl,
    cs, hcs_len, hcs_hi, hcs_h, hfit_cs⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun (j : ℕ) (m : ℕ) (t : Memory.State) =>
      j ≤ d.tblLen ∧ m + j = d.tblLen ∧
      HoldsIn d.consRawPtr (cs.flatMap ConstraintTable.encode) t)
    (fun j m t ⟨hj_le, hm_eq, hcs_t⟩ => ?_)
    ⟨le_rfl, Nat.zero_add _, hcs_h⟩
  have hdiv_le : m / d.q ≤ m := Nat.div_le_self m d.q
  obtain ⟨hst_ev, hres_ev⟩ := introFillStep_eval d m t
  refine ⟨?_, Nat.le_of_succ_le hj_le, by rw [hres_ev]; omega,
    hst_ev ▸ holdsIn_write_outside hcs_t (.inr (by omega))⟩
  dsimp only [introFillStep]
  refine ⟨⟨by omega, by wram_omega⟩,
    ⟨hq_pos, h2, hfit_q, by wram_omega, hfit_bag, cs, hcs_len, hcs_t, hfit_cs⟩,
    ⟨by wram_omega, by wram_omega, by split_ifs⟩, by wram_omega⟩

private theorem copyBag_spec {w src dst len : ℕ} {xs : List ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hxs : HoldsIn src xs s) (hlen : xs.length = len)
    (hdisj : src + len ≤ dst) (hdst : dst + len ≤ s.frontier) :
    Memory.FramedTriple w s (Memory.copy src dst len) (2 * len) (Set.Ico dst (dst + len))
      fun _ s₁ => s₁.frontier = s.frontier ∧ HoldsIn dst xs s₁ :=
  Memory.FramedTriple.copy (.inl hdisj) (by have := hxs.1; omega) hdst
    (fun _ _ => hwf.mem_fits _) ⟨rfl, hlen ▸ hdst, fun i => by
      change ArrayCopy.copyPrefix s.mem src dst len (dst + i.val) = xs[i.val]
      rw [ArrayCopy.copyPrefix_read (hlen ▸ i.isLt)]; exact hxs.get i.val i.isLt⟩

/-- Register arguments for the `introduce` node handler `introNodeProg`. -/
structure IntroNodeArgs where
  /-- Domain size `q`. -/
  q : ℕ
  /-- Introduced variable label `v`. -/
  v : ℕ
  /-- Base address of the serialized constraint-table array. -/
  consRawPtr : ℕ
  /-- Number of serialized constraint tables. -/
  numCons : ℕ
  /-- Base address of the child node's 4-word descriptor slot. -/
  dChild : ℕ
  /-- Base address of the current node's 4-word descriptor slot. -/
  dCur : ℕ

/-- Faithful six-word encoding of `IntroNodeArgs`. -/
word_enc_structure encIntroNodeArgs : IntroNodeArgs where
  q : wordWords, v : wordWords, consRawPtr : wordWords, numCons : wordWords,
  dChild : wordWords, dCur : wordWords

instance : WordEncoding IntroNodeArgs := ⟨6, encIntroNodeArgs⟩

/-- Materialize the bag `v :: childBag`, fill the expanded DP table, and write the descriptor
for an `introduce` node. -/
def introNodeProg (a : IntroNodeArgs) : Memory.Prog Unit := do
  let cBagPtr ← Memory.read a.dChild
  let cBagLen ← Memory.read (a.dChild + 1)
  let cTblPtr ← Memory.read (a.dChild + 2)
  let cTblLen ← Memory.read (a.dChild + 3)
  let bagLen := cBagLen + 1
  let bagPtr ← Memory.allocDirty bagLen
  Memory.write bagPtr a.v
  let _ ← Memory.copy cBagPtr (bagPtr + 1) cBagLen
  let tblLen := a.q * cTblLen
  let tblPtr ← Memory.allocDirty tblLen
  let _ ← introFillProg
    ⟨a.q, a.v, bagPtr, bagLen, a.consRawPtr, a.numCons, cTblPtr, tblPtr, tblLen⟩
  writeDescProg ⟨a.dCur, bagPtr, bagLen, tblPtr, tblLen⟩

/-- Memory validity, framing, `NodeDescAt`, and cost bound for `introNodeProg`. -/
theorem introNodeProg_spec {w F_lo : ℕ} (counting : Bool) (a : IntroNodeArgs)
    (hq : 0 < a.q) {child : NiceTree ℕ} {cs : List (ConstraintTable a.q)} {vars : List ℕ}
    {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfit_v : Fits w a.v)
    (hcs : HoldsIn a.consRawPtr (cs.flatMap ConstraintTable.encode) s)
    (hcs_len : cs.length = a.numCons)
    (hcs_hi : a.consRawPtr + (cs.flatMap ConstraintTable.encode).length ≤ F_lo)
    (hchild : NodeDescAt F_lo counting a.q cs vars child a.dChild s)
    (hdCur : a.dCur + 4 ≤ F_lo)
    (hFlo : F_lo ≤ s.frontier)
    (hfit_peak : Fits w (s.frontier + ((a.v :: bagList child).length +
      a.q ^ (a.v :: bagList child).length))) :
    let sEnd := (Memory.spec 0).clientState s (introNodeProg a)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (introNodeProg a)) ∧
    sEnd.frontier ≤
      s.frontier + ((a.v :: bagList child).length + a.q ^ (a.v :: bagList child).length) ∧
    FrameOutsideRange a.dCur (a.dCur + 4) s sEnd ∧
    NodeDescAt F_lo counting a.q cs vars (.introduce a.v child) a.dCur sEnd ∧
    memoryCost (introNodeProg a) s ≤
      11 + 2 * (bagList child).length +
        a.q ^ (a.v :: bagList child).length *
          (2 + 3 * a.numCons +
            (cs.map fun ct => ct.scope.length).sum *
              (2 * (a.v :: bagList child).length + 3)) := by
  have hd_ch := hchild.desc_hi
  let cBagPtr := s.mem a.dChild
  let cBagLen := (bagList child).length
  let cTblPtr := s.mem (a.dChild + 2)
  let bagLen := cBagLen + 1
  have hbagLen_eq : (a.v :: bagList child).length = bagLen := rfl
  let tblLen := a.q * a.q ^ cBagLen
  have htblLen_eq : tblLen = a.q ^ bagLen := by
    dsimp only [tblLen, bagLen]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hc_bag_hi := hchild.bag_end_le
  have hc_tbl_hi := hchild.tbl_end_le
  have hfit_fr₁ : Fits w (s.frontier + bagLen) := hfit_peak.of_le (by rw [hbagLen_eq]; omega)
  refine nodeHandler_of_framedTriple (Memory.FramedTriple.drop_fresh ?_)
  let s₂ : Memory.State := ⟨Function.update s.mem s.frontier a.v, s.frontier + bagLen⟩
  have hwf₂ : Memory.WellFormed w s₂ :=
    ⟨hfit_fr₁, fun b => by by_cases hb : b = s.frontier <;> simp [s₂, hb, hfit_v, hwf.mem_fits]⟩
  have hcBag_s₂ : HoldsIn cBagPtr (bagList child) s₂ :=
    holdsIn_write_outside (hchild.bag_holds.mono_frontier (preservesBelow_allocDirty s bagLen))
      (.inr hc_bag_hi)
  obtain ⟨_, s₃, -, -, hcp_eq, hmod_cp, ⟨hs₃_fr, hcp_holds⟩, hwf₃⟩ :=
    ((copyBag_spec (w := w) (dst := s.frontier + 1) hwf₂ hcBag_s₂ rfl (by omega)
      (by dsimp only [s₂, bagLen]; omega)).wellFormed hwf₂).exists_eq
  dsimp only [s₂] at hs₃_fr hcp_holds
  have hLB_s₃ : HoldsIn s.frontier (a.v :: bagList child) s₃ :=
    HoldsIn.cons_iff.mpr ⟨by dsimp only [bagLen] at hs₃_fr; omega,
      (hmod_cp.2 s.frontier (by dsimp only [s₂, bagLen]; omega) (by region_omega)).trans
        (Function.update_self _ _ _), hcp_holds⟩
  have hfit_fr₄ : Fits w (s₃.frontier + tblLen) := by rw [hs₃_fr]; fits [hbagLen_eq, htblLen_eq]
  have hwf₄ : Memory.WellFormed w ⟨s₃.mem, s₃.frontier + tblLen⟩ := ⟨hfit_fr₄, hwf₃.mem_fits⟩
  have hp_s_s₄ : PreservesBelow s.frontier s ⟨s₃.mem, s₃.frontier + tblLen⟩ :=
    ⟨le_rfl, by dsimp only; omega, fun x hx =>
      (hmod_cp.2 x (by dsimp only [s₂]; omega) (by region_omega)).trans
        (Function.update_of_ne (by omega) _ _)⟩
  obtain ⟨_, s₅, -, -, hfill_eq, hmod_fill, hs₅_fr, htbl_fill⟩ :=
    (introFillProg_spec (w := w) counting
      ⟨a.q, a.v, s.frontier, bagLen, a.consRawPtr, a.numCons, cTblPtr, s₃.frontier, tblLen⟩
      hq hwf₄ ⟨by dsimp only; omega, hLB_s₃.2⟩ rfl (by dsimp only; omega)
      (hcs.mono_frontier hp_s_s₄) hcs_len (by dsimp only; omega)
      (hchild.tbl_holds.mono_frontier hp_s_s₄) (by dsimp only [cBagLen] at hc_tbl_hi ⊢; omega)
      htblLen_eq le_rfl).exists_eq
  dsimp only at hs₅_fr htbl_fill
  have hLB_s₅ : HoldsIn s.frontier (a.v :: bagList child) s₅ :=
    (hLB_s₃.mono_frontier (preservesBelow_allocDirty s₃ tblLen)).of_modifies_Ici
      (by rw [hs₃_fr, hbagLen_eq]) hmod_fill
  obtain ⟨_, sEnd, -, -, hwd_eq, -, hfr_wd, hdesc⟩ :=
    (writeDescProg_nodeDescAt (w := w) (F_lo := F_lo) (counting := counting) (q := a.q)
      (cs := cs) (vars := vars) (S := .introduce a.v child) (dCur := a.dCur) (bagPtr := s.frontier)
      (tblPtr := s₃.frontier) (s := s₅)
      hdCur hFlo hLB_s₅ (by omega) htbl_fill
      (by fits) (by simp only [bagList]; fits) (by rw [hs₃_fr]; fits)
      (by simp only [bagList, hbagLen_eq, ← htblLen_eq]; fits)).exists_eq
  have hwd_eq' : Memory.FramedTriple w s₅
      (writeDescProg ⟨a.dCur, s.frontier, bagLen, s₃.frontier, tblLen⟩) 4
      (Set.Ico a.dCur (a.dCur + 4)) fun r' t' => r' = () ∧ t' = sEnd := by
    simpa only [bagList, hbagLen_eq, ← htblLen_eq] using hwd_eq
  unfold introNodeProg
  framed_triple [hchild.bag_len, hchild.tbl_len, hfit_fr₁, hfit_v, hfit_fr₄]
  · exact ⟨by rw [hfr_wd, hs₅_fr, hs₃_fr, hbagLen_eq, ← htblLen_eq, Nat.add_assoc], hdesc⟩
  · dsimp only [cBagLen, bagLen, tblLen] at hbagLen_eq htblLen_eq ⊢
    rw [hbagLen_eq, ← htblLen_eq]
    omega

/-- Exact-basis Word-RAM realization certificate for `introNodeProg`. -/
theorem introNodeProg_realizes :
    Realizes .exact introNodeProg WordEncoding.encode WordEncoding.encode
      (fun w a s =>
        0 < a.q ∧ Fits w 3 ∧ Fits w a.q ∧ Fits w a.v ∧
        Fits w (a.dChild + 3) ∧ Fits w (a.dCur + 3) ∧
        ∃ (F_lo : ℕ) (counting : Bool) (child : NiceTree ℕ)
          (cs : List (ConstraintTable a.q)) (vars : List ℕ),
          Memory.WellFormed w s ∧
          cs.length = a.numCons ∧
          HoldsIn a.consRawPtr (cs.flatMap ConstraintTable.encode) s ∧
          a.consRawPtr + (cs.flatMap ConstraintTable.encode).length ≤ F_lo ∧
          NodeDescAt F_lo counting a.q cs vars child a.dChild s ∧
          F_lo ≤ s.frontier ∧
          Fits w (s.frontier + ((a.v :: bagList child).length +
            a.q ^ (a.v :: bagList child).length)))
      (fun _ _ => 0) := by
  unfold introNodeProg
  realize [realizes_copy, introFillProg_realizes, writeDescProg_realizes]
  all_goals
    obtain ⟨hq, h3, hfit_q, hfit_v, hdCh, hdCur, hrest⟩ := h
  all_goals try first
    | exact hq
    | fits
  all_goals
    obtain ⟨F_lo, counting, child, cs, vars, hwf, hcs_len,
      hcs_h, hcs_hi, hch, hFlo, hfit_peak⟩ := hrest
    rw [List.length_cons] at hfit_peak
    try rw [hch.bag_len]
    try rw [hch.tbl_len]
    let bagLen := (bagList child).length + 1
    let tblLen := d.q * d.q ^ (bagList child).length
    have htblLen_eq : tblLen = d.q ^ ((bagList child).length + 1) := by
      dsimp only [tblLen]; simp [Nat.pow_succ, Nat.mul_comm]
  all_goals try (
    have := hch.bag_end_le
    have := hch.tbl_end_le
    have := htblLen_eq ▸ Nat.pow_le_pow_right hq (Nat.le_succ _)
    dsimp only [bagLen, tblLen] at *; first | omega | fits)
  all_goals
    have hdisj_cp : s.mem d.dChild + (bagList child).length ≤ s.frontier + 1 :=
      hch.bag_end_le.trans (Nat.le_succ _)
    have hs₃_eq :
        (Memory.spec 0).clientState
          ⟨Function.update s.mem s.frontier d.v, s.frontier + bagLen⟩
          (Memory.copy (s.mem d.dChild) (s.frontier + 1) (bagList child).length) =
        ⟨ArrayCopy.copyPrefix (Function.update s.mem s.frontier d.v)
          (s.mem d.dChild) (s.frontier + 1) (bagList child).length, s.frontier + bagLen⟩ :=
      Memory.clientState_copy _ _ _ _ (.inl hdisj_cp)
  all_goals try (
    change Fits w (_ + tblLen)
    rw [hs₃_eq]
    dsimp only [bagLen, tblLen] at htblLen_eq ⊢
    fits)
  have hp_all : PreservesBelow s.frontier s
      ⟨ArrayCopy.copyPrefix (Function.update s.mem s.frontier d.v)
        (s.mem d.dChild) (s.frontier + 1) (bagList child).length,
        s.frontier + bagLen + tblLen⟩ :=
    ⟨le_rfl, by dsimp only; omega, fun x hx => by
      dsimp only
      rw [ArrayCopy.copyPrefix_outside (by omega), Function.update_of_ne (by omega)]⟩
  rw [hs₃_eq]
  exact ⟨cs, hcs_len, by dsimp only; omega, hcs_h.mono_frontier hp_all, by fits⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
