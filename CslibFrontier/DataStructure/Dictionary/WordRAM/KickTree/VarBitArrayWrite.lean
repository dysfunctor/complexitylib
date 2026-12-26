/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayInsertBase
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRemoveStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayInsertSlot
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRemoveCore
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Swap-Compacted Dynamic `VarBitArray` Core Insert and Top-Level Write Contracts

Composes the swap-compacted insertion stage contracts from `VarBitArrayInsertSlot` and the
swap-compacted removal contract from `VarBitArrayRemoveCore` into full `Memory.FramedTriple`
specifications for `vbaInsertCoreGenProg` and `vbaWriteGenProg`, together with cross-instance
heap-frame preservation corollaries for `VarBitArrayRep` and `vbaActivePageCount`.

## Main definitions

* `VBAWritePost`: named postcondition structure shared by `vbaInsertCoreGenProg_framedTriple` and
  `vbaWriteGenProg_framedTriple`, bundling `Memory.WellFormed`, `VBAModifiesOnly`,
  `VarBitArrayRep` at the updated logical array, and `vbaActivePageCount ≤ + 1`.

## Main results

* `vbaInsertCoreGenProg_framedTriple`: `Memory.FramedTriple` specification (`cost ≤ 34` over
  `vbaOwnedWords vp`) for `vbaInsertCoreGenProg`, establishing `VBAWritePost` at
  `Function.update arr₀ sc A'`.
* `vbaWriteGenProg_framedTriple`: top-level `Memory.FramedTriple` specification (`cost ≤ 94` over
  `vbaOwnedWords d.vp`) for `vbaWriteGenProg`, establishing `VBAWritePost` at
  `Function.update arr (d.idx / vp.G) ((arr (d.idx / vp.G)).write ⟨d.idx % vp.G, _⟩ d.newVal)`.
* `VarBitArrayRep.of_vbaWrite_other`: cross-instance frame corollary showing `VBAModifiesOnly vp`
  preserves `VarBitArrayRep vp' arr'` for every distinct instance `vp'` sharing `(base, offMeta,
  w, ell, maxPages)` with disjoint `AuxRegion`s.
* `vbaActivePageCount_of_vbaWrite_other`: cross-instance frame corollary showing
  `VBAModifiesOnly vp` preserves `vbaActivePageCount vp'` for every distinct instance `vp'` with
  disjoint `AuxRegion`s.

## Implementation notes

* Reuses `vbaRemoveCoreGenProg_framedTriple`, `vbaPrepareInsertSlotGenProg_framedTriple`,
  `vbaCommitSlabGenProg_framedTriple`, `framedTriple_vbaSubChunkClassGen`,
  `framedTriple_vbaReadSubChunkWordsGen`, `framedTriple_spliceSubChunkGen`,
  `vbaCubby_capacity_bounds`, `VarBitArrayRep.congr_mem`, `VBAFwdSpec.preserve_at`,
  `VBAOtherViewsEq.poolL`, `VBAOtherViewsEq.poolG`, `vba_slot_page_mem`, `vba_tail_page_mem`,
  `vba_aux1_eq_of_step`, `vba_slot_slice_disjoint`, `vba_cubbyCls_of_pack`, `vba_rep_update_cls`,
  `vbaActivePageCount_congr`, and `vbaActivePageCount_eq_cardGlob`.
* An inline checked `private example` unpacks `VBAPre.exists_init_witness` at `w = 266369` and
  instantiates `vbaWriteGenProg_framedTriple` by writing a non-zero value into entry `0` of a
  zero-initialized `VarBitArray`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 4.1–4.2 and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure Finset
open Cslib.DataStructure.Dictionary.KickTree FourRussians IntrusiveDListPool MiniArraySlice

/-! ## Section 1: Shared Postcondition and Arithmetic Helpers -/

/-- Named postcondition structure for swap-compacted dynamic `VarBitArray` insertion and write
specifications (`vbaInsertCoreGenProg_framedTriple` and `vbaWriteGenProg_framedTriple`). -/
public structure VBAWritePost (vp : VBAParams) (arr' : ℕ → MiniArray ℕ vp.G) (s : Memory.State)
    (_ : Unit) (s' : Memory.State) : Prop where
  /-- Output memory remains word-bounded. -/
  wf : Memory.WellFormed vp.frp.w s'
  /-- Memory modifications stay inside `vbaOwnedWords vp` and `vp`'s `SlotMeta` bit slice,
  preserving `frontier`. -/
  mod : VBAModifiesOnly vp s s'
  /-- Representation invariant holds for the updated logical array `arr'`. -/
  rep : VarBitArrayRep vp arr' s'.mem
  /-- Active `SlotMeta` page count increases by at most one page. -/
  activePageCount_le : vbaActivePageCount vp s'.mem ≤ vbaActivePageCount vp s.mem + 1

private abbrev insFc (vp : VBAParams) (sc : ℕ) : ℕ := sc / vbaScPerCubby vp
private abbrev insLocSc (vp : VBAParams) (sc : ℕ) : ℕ := sc % vbaScPerCubby vp

private abbrev insCnt (vp : VBAParams) (mem : ℕ → ℕ) (sc cNew : ℕ) : ℕ :=
  vbaAux1 vp mem (insFc vp sc * (2 * vbaPLocal vp.ell) + 1 + cNew) % 2 ^ (6 * vp.ell)

private abbrev insCap (vp : VBAParams) (cNew : ℕ) : ℕ :=
  vbaPageBits vp.ell / vbaSlabBits vp.ell cNew

private abbrev insPoolL (vp : VBAParams) (locPagesOf : ℕ → ℕ → List ℕ) (fc : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset)

private abbrev insLocPagesOf' (sc cNew : ℕ) (vp : VBAParams) (prep : VBAPreparedSlot)
    (locPagesOf : ℕ → ℕ → List ℕ) (fc' c' : ℕ) : List ℕ :=
  if prep.newSlot = 0 ∧ fc' = insFc vp sc ∧ c' = cNew then
    locPagesOf (insFc vp sc) cNew ++ [prep.targetLocP]
  else locPagesOf fc' c'

private theorem ins_ceil_div_succ {cnt cap : ℕ} (hcap : 0 < cap) :
    (cnt + cap - 1) / cap = cnt / cap + (if 0 < cnt % cap then 1 else 0) ∧
      (cnt + 1 + cap - 1) / cap = cnt / cap + 1 :=
  ⟨Nat.add_sub_one_div_eq_ite hcap, by
    rw [show cnt + 1 + cap - 1 = cnt + cap by omega, Nat.add_div_right _ hcap]⟩

private theorem vba_oldTail_mem {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ} {fc c : ℕ}
    (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hcub : VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hne : (vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) %
      (vbaPageBits vp.ell / vbaSlabBits vp.ell c) ≠ 0) :
    let raw := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c)
    let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
    (raw % 2 ^ (6 * vp.ell)) / cap < (locPagesOf fc c).length ∧
      vbaPageGOff vp mem fc (raw / 2 ^ (6 * vp.ell)) ∈ activeGlob ∧
      (locPagesOf fc c).getD ((raw % 2 ^ (6 * vp.ell)) / cap) 0 = raw / 2 ^ (6 * vp.ell) := by
  intro raw cap
  obtain ⟨_, _, _, _, _, _, hcls⟩ := id hcub
  obtain ⟨hcap, _, _, _, _, hlen, _⟩ := hcls c hc_in
  have hlen' : (locPagesOf fc c).length = (raw % 2 ^ (6 * vp.ell)) / cap + 1 := by
    rw [hlen, (ins_ceil_div_succ hcap).1, ite_eq_left (Nat.pos_of_ne_zero hne)]
  have hpos : 0 < raw % 2 ^ (6 * vp.ell) :=
    Nat.pos_of_ne_zero fun h0 => hne ((congrArg (· % cap) h0).trans (Nat.zero_mod _))
  obtain ⟨_, hlast, _, _, hg_act⟩ := vba_tail_page_mem hcub hc_in hpos
  rw [hlen', Nat.add_sub_cancel] at hlast
  exact ⟨(Nat.lt_succ_self _).trans_eq hlen'.symm, hg_act, hlast⟩

private theorem vba_nz_targetGOff_mem {vp : VBAParams} {s s₁ : Memory.State}
    {locPagesOf : ℕ → ℕ → List ℕ} {activeGlob : Finset ℕ} {fc c : ℕ} {prep : VBAPreparedSlot}
    (hfc : fc < vp.numCubbies) (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hcub : VBACubbySpec vp locPagesOf activeGlob s.mem fc)
    (hprep : VBAPrepareInsertPost vp s fc c (insPoolL vp locPagesOf fc) activeGlob prep s₁)
    (hz : prep.newSlot ≠ 0) :
    prep.targetGOff = vbaPageGOff vp s.mem fc
        (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) / 2 ^ (6 * vp.ell)) ∧
      prep.targetGOff ∈ activeGlob := by
  have heq : prep.targetGOff = vbaPageGOff vp s.mem fc
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) / 2 ^ (6 * vp.ell)) := by
    rw [← hprep.pageGOff_eq, (hprep.nz_otherViews hz).pageGOff fc hfc _ hprep.targetLocP_lt,
      hprep.nz_targetLocP_eq hz]
  obtain ⟨_, hg, _⟩ := vba_oldTail_mem hc_in hcub (hprep.newSlot_eq ▸ hz)
  exact ⟨heq, heq ▸ hg⟩

/-! ## Section 2: `VarBitArrayRep` Preservation Across Insertion -/

private structure InsertStep (vp : VBAParams) (arr₀ : ℕ → MiniArray ℕ vp.G)
    (s s₁ s₂ : Memory.State) (locPagesOf : ℕ → ℕ → List ℕ) (activeGlob : Finset ℕ)
    (sc cNew : ℕ) (A' : MiniArray ℕ vp.G) (prep : VBAPreparedSlot) : Prop where
  env : VBAEnv vp.frp.w vp
  hsc : sc < vbaNumSc vp
  harr0 : arr₀ sc = MiniArray.init 0
  hfit' : vp.G + nibblePref A' vp.G ≤ vp.frp.b / 2
  hc0 : cNew ≠ 0
  hc0_iff : cNew = 0 ↔ A' = MiniArray.init 0
  hc1 : 1 ≤ cNew
  hcM : cNew ≤ vbaCMax vp.frp.b
  hc_lb : 8 * (cNew - 1) ≤ vp.G + nibblePref A' vp.G
  hdel_lt : packDelim4 A' < 2 ^ (8 * cNew)
  hdat_lt : packData4 A' < 2 ^ (32 * cNew)
  hcnt1_lt : insCnt vp s.mem sc cNew + 1 < 2 ^ (6 * vp.ell)
  hsz : ∀ sc' < vbaNumSc vp, vp.G + nibblePref (arr₀ sc') vp.G ≤ vp.frp.b / 2
  hfwd : VBAFwdSpec vp arr₀ locPagesOf s.mem
  hpoolG : PoolInv vp.maxPages activeGlob
    (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
    (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s.mem)
  hcub : ∀ fc' < vp.numCubbies, VBACubbySpec vp locPagesOf activeGlob s.mem fc'
  hdisjG : ∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
    ∀ lp₁ ∈ insPoolL vp locPagesOf fc₁, ∀ lp₂ ∈ insPoolL vp locPagesOf fc₂,
      vbaPageGOff vp s.mem fc₁ lp₁ ≠ vbaPageGOff vp s.mem fc₂ lp₂
  hcardG : #activeGlob = ∑ fc' ∈ Finset.range vp.numCubbies,
    ∑ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b), (locPagesOf fc' c').length
  hprep : VBAPrepareInsertPost vp s (insFc vp sc) cNew
    (insPoolL vp locPagesOf (insFc vp sc)) activeGlob prep s₁
  hcom : VBACommitSlabPost vp s₁ sc cNew prep.targetLocP prep.targetGOff prep.newSlot
    (packDelim4 A') (packData4 A') () s₂

namespace InsertStep

section
variable {vp : VBAParams} {arr₀ : ℕ → MiniArray ℕ vp.G}
  {s s₁ s₂ : Memory.State} {locPagesOf : ℕ → ℕ → List ℕ} {activeGlob : Finset ℕ}
  {sc cNew : ℕ} {A' : MiniArray ℕ vp.G} {prep : VBAPreparedSlot}
  (I : InsertStep vp arr₀ s s₁ s₂ locPagesOf activeGlob sc cNew A' prep)
include I

private theorem fc_lt : insFc vp sc < vp.numCubbies :=
  (Nat.div_lt_iff_lt_mul I.env.scPerCubby_pos).mpr I.hsc

private theorem loc_lt : insLocSc vp sc < vbaScPerCubby vp :=
  Nat.mod_lt sc I.env.scPerCubby_pos

private theorem c_in : cNew ∈ Finset.Icc 1 (vbaCMax vp.frp.b) :=
  Finset.mem_Icc.mpr ⟨I.hc1, I.hcM⟩

private theorem cap_pos : 0 < insCap vp cNew :=
  let ⟨_, _, hcap⟩ := vbaSlabBits_le_pageBits I.env I.hcM
  hcap

private theorem aux1_eq {fc' r : ℕ} (hfc' : fc' < vp.numCubbies) (hr : r < 2 * vbaPLocal vp.ell)
    (hne_c : ¬(fc' = insFc vp sc ∧ r = 1 + cNew))
    (hne_p : prep.newSlot = 0 → fc' = insFc vp sc →
      r ≠ 0 ∧ r ≠ vbaPLocal vp.ell + prep.targetLocP) :
    vbaAux1 vp s₂.mem (fc' * (2 * vbaPLocal vp.ell) + r) =
      vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + r) := by
  have hcp := vbaOneAddC_lt_pL I.env I.hcM
  refine vba_aux1_eq_of_step (lp₀ := prep.targetLocP) (by omega)
    (fun _ => I.hprep.targetLocP_lt) (fun idx hidx hnc hnp =>
      (I.hcom.otherViews.aux1 idx hidx trivial).trans ?_) hfc' hr hne_c hne_p
  by_cases hz : prep.newSlot = 0
  · exact (I.hprep.zero hz).aux1_other idx hidx (hnp hz).1 (hnp hz).2 hnc
  · exact (I.hprep.nz_otherViews hz).aux1 idx hidx hnc

private theorem aux1_cls_fc :
    vbaAux1 vp s₂.mem (insFc vp sc * (2 * vbaPLocal vp.ell) + 1 + cNew) =
      insCnt vp s.mem sc cNew + 1 + prep.targetLocP * 2 ^ (6 * vp.ell) ∧
    vbaAux1 vp s₂.mem (insFc vp sc * (2 * vbaPLocal vp.ell) + 1 + cNew) % 2 ^ (6 * vp.ell) =
      insCnt vp s.mem sc cNew + 1 := by
  have heq := (I.hcom.otherViews.aux1 _
    (vbaAux1_cls_idx_lt I.env.ell_ge I.env.b_le_pow_div I.fc_lt I.hcM) trivial).trans I.hprep.cls_eq
  exact ⟨heq, by rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt I.hcnt1_lt]⟩

private theorem ins_targetLocP_not_mem (hz : prep.newSlot = 0) {c' : ℕ}
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) :
    prep.targetLocP ∉ locPagesOf (insFc vp sc) c' :=
  fun hm => (I.hprep.zero hz).targetLocP_not_mem
    (mem_biUnion.mpr ⟨c', hc', List.mem_toFinset.mpr hm⟩)

private theorem prevLoc_eq {c' lp : ℕ} (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hlp : lp ∈ locPagesOf (insFc vp sc) c') :
    vbaAux1 vp s₂.mem (insFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell =
      vbaAux1 vp s.mem (insFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell := by
  obtain ⟨_, _, hpoolL, _⟩ := I.hcub _ I.fc_lt
  have hlt := hpoolL.mem_lt (mem_biUnion.mpr ⟨c', hc', List.mem_toFinset.mpr hlp⟩)
  have hcp := vbaOneAddC_lt_pL I.env I.hcM
  rw [Nat.add_assoc (insFc vp sc * _), I.aux1_eq I.fc_lt (by omega) (fun ⟨_, h⟩ => by omega)
    fun hz _ => ⟨by omega, fun he => I.ins_targetLocP_not_mem hz hc' (by
      rwa [show prep.targetLocP = lp by omega])⟩]

private theorem pageGOff_old (fc' : ℕ) (hfc' : fc' < vp.numCubbies) (lp : ℕ)
    (hlp : lp ∈ insPoolL vp locPagesOf fc') :
    vbaPageGOff vp s₂.mem fc' lp = vbaPageGOff vp s.mem fc' lp := by
  obtain ⟨_, _, hpoolL, _⟩ := I.hcub fc' hfc'
  have hlt := hpoolL.mem_lt hlp
  refine (I.hcom.otherViews.pageGOff fc' hfc' lp hlt).trans ?_
  by_cases hz : prep.newSlot = 0
  · exact (I.hprep.zero hz).pageGOff_other fc' hfc' lp hlt fun he =>
      (I.hprep.zero hz).targetLocP_not_mem ((Prod.mk.inj he).2 ▸ (Prod.mk.inj he).1 ▸ hlp)
  · exact (I.hprep.nz_otherViews hz).pageGOff fc' hfc' lp hlt

private theorem target_getD :
    (insLocPagesOf' sc cNew vp prep locPagesOf (insFc vp sc) cNew).getD
      (insCnt vp s.mem sc cNew / insCap vp cNew) 0 = prep.targetLocP ∧
      vbaPageGOff vp s₂.mem (insFc vp sc) prep.targetLocP = prep.targetGOff := by
  refine ⟨?_, (I.hcom.otherViews.pageGOff _ I.fc_lt _ I.hprep.targetLocP_lt).trans
    I.hprep.pageGOff_eq⟩
  dsimp only [insLocPagesOf']
  by_cases hz : prep.newSlot = 0
  · obtain ⟨_, _, _, _, _, _, hcls⟩ := I.hcub _ I.fc_lt
    obtain ⟨_, _, _, _, _, hlen, _⟩ := hcls cNew I.c_in
    have h1 := (ins_ceil_div_succ (cnt := insCnt vp s.mem sc cNew) I.cap_pos).1
    rw [ite_eq_right (Nat.not_lt.mpr (I.hprep.newSlot_eq.symm.trans hz).le), Nat.add_zero] at h1
    rw [ite_eq_left ⟨hz, rfl, rfl⟩, ← h1, show _ = (locPagesOf (insFc vp sc) cNew).length from
      hlen.symm, List.getD_append_singleton, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  · obtain ⟨_, _, hgd⟩ := vba_oldTail_mem I.c_in (I.hcub _ I.fc_lt) (I.hprep.newSlot_eq ▸ hz)
    rwa [ite_eq_right (fun h => hz h.1), I.hprep.nz_targetLocP_eq hz]

private theorem slab_old {fc' c' k : ℕ} (hfc' : fc' < vp.numCubbies)
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) :
    let sw := vbaSlabBits vp.ell c'
    let cap := vbaPageBits vp.ell / sw
    let lp := (locPagesOf fc' c').getD (k / cap) 0
    k < vbaAux1 vp s₂.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell) ∧
    (insLocPagesOf' sc cNew vp prep locPagesOf fc' c').getD (k / cap) 0 = lp ∧
    vbaPageGOff vp s₂.mem fc' lp = vbaPageGOff vp s.mem fc' lp ∧
    vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem fc' lp)
        ((k % cap) * sw) sw =
      vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem fc' lp)
        ((k % cap) * sw) sw := by
  obtain ⟨hk_div, _, hlp_act, hg_act, hbit'⟩ := vba_slot_page_mem (I.hcub fc' hfc') hc' hk
  have hg_lt := I.hpoolG.mem_lt hg_act
  refine ⟨?_, ?_, I.pageGOff_old fc' hfc' _ hlp_act,
    (I.hcom.otherViews.pageSlice _ hg_lt _ _ hbit' ?_).trans
      (I.hprep.pageSlice_eq _ hg_lt _ _ hbit')⟩
  · by_cases hf : fc' = insFc vp sc ∧ c' = cNew
    · obtain ⟨rfl, rfl⟩ := hf
      exact (Nat.lt_succ_of_lt hk).trans_eq I.aux1_cls_fc.2.symm
    · have h1 := vbaOneAddC_lt_pL I.env (mem_Icc.mp hc').2
      rw [Nat.add_assoc (fc' * _), I.aux1_eq hfc' (by omega)
        (fun ⟨hfc, hr⟩ => hf ⟨hfc, by omega⟩) (fun _ _ => ⟨by omega, by omega⟩), ← Nat.add_assoc]
      exact hk
  · dsimp only [insLocPagesOf']
    split_ifs with h
    · obtain ⟨_, rfl, rfl⟩ := h
      rw [List.getD_append_singleton, ite_eq_left hk_div]
    · rfl
  · by_cases hz : prep.newSlot = 0
    · exact Or.inl fun he => (I.hprep.zero hz).targetGOff_not_mem (he ▸ hg_act)
    · obtain ⟨hd_t, _, hgd_t⟩ :=
        vba_oldTail_mem I.c_in (I.hcub _ I.fc_lt) (I.hprep.newSlot_eq ▸ hz)
      rw [(vba_nz_targetGOff_mem I.fc_lt I.c_in (I.hcub _ I.fc_lt) I.hprep hz).1, ← hgd_t,
        I.hprep.newSlot_eq]
      exact vba_slot_slice_disjoint I.hcub I.hdisjG hfc' I.fc_lt hc' I.c_in hk_div hd_t
        fun ⟨hf, hc, hke⟩ => Nat.lt_irrefl _ (hke ▸ hc ▸ hf ▸ hk)

private theorem cubbyCls_owner_old {fc' c' k : ℕ} (hfc' : fc' < vp.numCubbies)
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) :
    let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c'
    let own := vbaOwnerOf vp s₂.mem (insLocPagesOf' sc cNew vp prep locPagesOf) fc' ⟨c', k⟩
    own < vbaScPerCubby vp ∧
      vbaScDir vp s₂.mem (fc' * vbaScPerCubby vp + own) =
        c' + (insLocPagesOf' sc cNew vp prep locPagesOf fc' c').getD (k / cap) 0 * 2 ^ vp.ell +
          (k % cap) * 2 ^ (5 * vp.ell) := by
  obtain ⟨_, hgetD, hpg, hsl⟩ := I.slab_old hfc' hc' hk
  obtain ⟨_, _, hpoolL', _, _, _, hcls'⟩ := I.hcub fc' hfc'
  obtain ⟨hcap', _, _, _, _, _, _, _, hown'⟩ := hcls' c' hc'
  obtain ⟨hown_lt, hsc_eq⟩ := hown' k hk
  dsimp only [vbaOwnerOf]
  rw [hgetD, hpg, hsl]
  have hown_sc_lt := vbaSc_lt_numSc hfc' hown_lt
  refine ⟨hown_lt, ((I.hcom.otherViews.scDir _ hown_sc_lt fun heq => ?_).trans
    (I.hprep.scDir_eq _ hown_sc_lt)).trans hsc_eq⟩
  obtain ⟨_, _, hlp_act, _⟩ := vba_slot_page_mem (I.hcub fc' hfc') hc' hk
  obtain ⟨_, hmod, _⟩ := scDir_pack_decode
    ((mem_Icc.mp hc').2.trans_lt (vbaCMax_lt_two_pow_ell I.env.ell_ge I.env.b_le_pow_div))
    (hpoolL'.mem_lt hlp_act) ((Nat.mod_lt k hcap').trans_le (Nat.div_le_self _ _))
  obtain ⟨_, hsc0, _⟩ := I.hfwd _ I.fc_lt _ I.loc_lt
  rw [Nat.div_add_mod' sc (vbaScPerCubby vp)] at hsc0
  exact Nat.ne_of_gt (mem_Icc.mp hc').1
    (hmod.symm.trans ((congrArg (· % 2 ^ vp.ell) (hsc_eq.symm.trans (heq ▸ rfl))).trans
      (hsc0.mpr I.harr0)))

private theorem fwdSpec :
    VBAFwdSpec vp (Function.update arr₀ sc A')
      (insLocPagesOf' sc cNew vp prep locPagesOf) s₂.mem := by
  intro fc' hf locSc' hl
  by_cases he : fc' * vbaScPerCubby vp + locSc' = sc
  · obtain ⟨rfl, rfl⟩ := Nat.mul_add_inj_right hl I.loc_lt (he.trans (Nat.div_add_mod' sc _).symm)
    obtain ⟨hlt, hm, hlp, hsl⟩ := scDir_pack_decode
      (I.hcM.trans_lt (vbaCMax_lt_two_pow_ell I.env.ell_ge I.env.b_le_pow_div))
      I.hprep.targetLocP_lt
      (I.hprep.newSlot_eq ▸ (Nat.mod_lt _ I.cap_pos).trans_le (Nat.div_le_self _ _))
    dsimp only
    rw [he, Function.update_self, I.hcom.scDir_eq, hm, hlp, hsl, I.aux1_cls_fc.2, I.target_getD.2]
    exact ⟨hlt, I.hc0_iff, fun h0 => (I.hc0 h0).elim, fun _ =>
      ⟨I.hc1, I.hcM, I.hc_lb, insCnt vp s.mem sc cNew, Nat.lt_succ_self _, I.target_getD.1.symm,
        I.hprep.newSlot_eq, rfl, I.hcom.delim_eq.trans (Nat.mod_eq_of_lt I.hdel_lt),
        I.hcom.data_eq.trans (Nat.mod_eq_of_lt I.hdat_lt), I.hcom.locSc_eq⟩⟩
  · have hs := vbaSc_lt_numSc hf hl
    exact I.hfwd.preserve_at hf hl (Function.update_of_ne he _ _)
      ((I.hcom.otherViews.scDir _ hs he).trans (I.hprep.scDir_eq _ hs))
      fun hc_in _ hk _ _ _ => I.slab_old hf hc_in hk

private theorem cubbyCls_cNew :
    VBACubbyClsSpec vp (insLocPagesOf' sc cNew vp prep locPagesOf) s₂.mem (insFc vp sc) cNew := by
  obtain ⟨_, _, _, _, _, _, hcls⟩ := I.hcub _ I.fc_lt
  obtain ⟨_, _, _, hold_lt, hnd, hlen, _, hch, _⟩ := hcls cNew I.c_in
  obtain ⟨h1, h2⟩ := ins_ceil_div_succ (cnt := insCnt vp s.mem sc cNew) I.cap_pos
  have hch' := hch.congr_prev fun _ hlp => (I.prevLoc_eq I.c_in hlp).symm
  have hns := I.hprep.newSlot_eq
  refine vba_cubbyCls_of_pack I.cap_pos I.hcnt1_lt
    (I.aux1_cls_fc.1.trans (ite_eq_right (Nat.succ_ne_zero _)).symm) ?_
    fun _ hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (I.cubbyCls_owner_old I.fc_lt I.c_in)
      fun he => he ▸ by
        simp only [vbaOwnerOf, I.target_getD.1, I.target_getD.2, ← hns, I.hcom.locSc_eq,
          Nat.div_add_mod' sc (vbaScPerCubby vp), I.hcom.scDir_eq, I.loc_lt, and_self]
  dsimp only [insLocPagesOf', insCnt, insCap] at h1 h2 ⊢
  by_cases hz : prep.newSlot = 0
  · have hmeta := (I.hcom.otherViews.aux1 _ (vbaAux1_meta_idx_lt I.fc_lt I.hprep.targetLocP_lt)
      trivial).trans (I.hprep.zero hz).meta_eq
    rw [ite_eq_left ⟨hz, rfl, rfl⟩, ← List.concat_eq_append, List.length_concat, hlen, h1, h2,
      ite_eq_right (Nat.not_lt.mpr (hns.symm.trans hz).le), Nat.add_zero]
    exact ⟨(List.nodup_concat _ _).mpr ⟨I.ins_targetLocP_not_mem hz I.c_in, hnd⟩, rfl,
      fun _ => List.concat_eq_append .. ▸ hch'.snoc fun _ => hmeta.symm ▸ Nat.mod_eq_of_lt hold_lt⟩
  · rw [ite_eq_right (fun h => hz h.1), hlen, h1, h2,
      ite_eq_left (Nat.pos_of_ne_zero (hns ▸ hz)), I.hprep.nz_targetLocP_eq hz]
    exact ⟨hnd, rfl, fun _ => hch'⟩

private theorem ins_rep_post :
    VBAWritePost vp (Function.update arr₀ sc A') s () s₂ := by
  have heq_t {x} (hx : x ∈ _ ++ [prep.targetLocP]) (hn : x ∉ locPagesOf (insFc vp sc) cNew) :=
    List.mem_singleton.mp ((List.mem_append.mp hx).resolve_left hn)
  obtain ⟨hrep, ha₂, ha₀⟩ := vba_rep_update_cls (vbaOneAddC_lt_pL I.env le_rfl) I.fc_lt I.c_in
    I.hsz I.hfit' I.hcub I.hdisjG I.hcardG (fun _ hf _ hr hnc hnp => I.aux1_eq hf hr hnc fun z h =>
      ⟨Nat.ne_of_gt (hnp z h).1, Nat.ne_of_lt ((hnp z h).2.trans_le (Nat.le_add_right _ _))⟩)
    (fun _ _ hc _ _ h => I.prevLoc_eq hc h) I.fwdSpec (fun hz => I.hcom.otherViews.poolG I.env
      ((I.hprep.nz_otherViews hz).poolG I.env I.hpoolG fun _ _ _ => trivial) fun _ _ hn => Or.inl
        fun he => hn (he ▸ (vba_nz_targetGOff_mem I.fc_lt I.c_in (I.hcub _ I.fc_lt) I.hprep hz).2))
    (fun hz => I.hcom.otherViews.poolG I.env (I.hprep.zero hz).poolG fun _ _ hn =>
      Or.inl fun he => hn (he ▸ mem_insert_self _ _))
    (fun hz => by
      simpa only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        union_singleton, union_insert, sdiff_union_of_subset (subset_biUnion_of_mem
          (fun c' => (locPagesOf (insFc vp sc) c').toFinset) I.c_in)] using
        I.hcom.otherViews.poolL I.fc_lt (I.hprep.zero hz).poolL trivial fun _ _ => trivial)
    (fun hz _ hl hn => by
      rw [heq_t hl hn, I.target_getD.2]
      exact ⟨(I.hprep.zero hz).targetLocP_not_mem, mem_insert_self _ _,
        (I.hprep.zero hz).targetGOff_not_mem, fun _ hl' hn' _ => (heq_t hl' hn').symm⟩)
    I.pageGOff_old (fun _ _ _ _ _ _ _ => mem_insert_of_mem) I.cubbyCls_cNew
    (fun _ hfc' _ hc' _ _ hk => I.cubbyCls_owner_old hfc' hc' hk)
    (fun hz => Or.inl ⟨(card_insert_of_notMem (I.hprep.zero hz).targetGOff_not_mem).symm,
      by simp only [List.length_append, List.length_singleton]⟩)
  exact ⟨I.hcom.wf, I.hprep.mod.trans I.hcom.mod, hrep, ha₂.trans_le ((if hz : _ then
    (ite_eq_left hz).trans_le (card_insert_le _ _)
    else (ite_eq_right hz).trans_le (Nat.le_succ _)).trans_eq (congrArg (· + 1) ha₀.symm))⟩

end

end InsertStep

/-! ## Section 3: `vbaInsertCoreGenProg_framedTriple` and `vbaWriteGenProg_framedTriple` -/

/-- `Memory.FramedTriple` specification for `vbaInsertCoreGenProg`: inserts logical sub-chunk
`sc < vbaNumSc vp` with packed `(packDelim4 A', packData4 A')` into size class `cNew`, preserving
`VBAWritePost` (`Memory.WellFormed`, `VBAModifiesOnly`, `VarBitArrayRep` at
`Function.update arr₀ sc A'`, and `vbaActivePageCount ≤ + 1`) within `cost ≤ 34` over
`vbaOwnedWords vp`. -/
public theorem vbaInsertCoreGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {arr₀ : ℕ → MiniArray ℕ vp.G} {sc cNew : ℕ} {A' : MiniArray ℕ vp.G}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hrep : VarBitArrayRep vp arr₀ s.mem) (hsc : sc < vbaNumSc vp)
    (harr0 : arr₀ sc = MiniArray.init 0)
    (hbudget : vbaActivePageCount vp s.mem + 1 ≤ vp.maxPages)
    (hfit' : vp.G + nibblePref A' vp.G ≤ vp.frp.b / 2)
    (hc0_iff : cNew = 0 ↔ A' = MiniArray.init 0)
    (hcne : cNew ≠ 0 →
      1 ≤ cNew ∧ cNew ≤ vbaCMax vp.frp.b ∧
      8 * (cNew - 1) ≤ vp.G + nibblePref A' vp.G ∧
      packDelim4 A' < 2 ^ (8 * cNew) ∧
      packData4 A' < 2 ^ (32 * cNew)) :
    Memory.FramedTriple vp.frp.w s
      (vbaInsertCoreGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, sc, cNew, packDelim4 A', packData4 A'⟩)
      34 (vbaOwnedWords vp) (VBAWritePost vp (Function.update arr₀ sc A') s) := by
  rw [vbaInsertCoreGenProg_eq]
  by_cases hc0 : cNew = 0
  · rw [ite_eq_left hc0, (hc0_iff.mp hc0).trans harr0.symm, Function.update_eq_self]
    exact Memory.FramedTriple.pure (c := 34) ⟨hwf, VBAModifiesOnly.refl vp s, hrep, Nat.le_succ _⟩
  · obtain ⟨hc1, hcM, hlb, hdl, hdt⟩ := hcne hc0
    obtain ⟨locPagesOf, activeGlob, hsz, hfwd, hpoolG, hcub, hdG, hcardG⟩ := id hrep
    have hfc := (Nat.div_lt_iff_lt_mul hctx.env.scPerCubby_pos).mpr hsc
    have hc_in : cNew ∈ Finset.Icc 1 (vbaCMax vp.frp.b) := Finset.mem_Icc.mpr ⟨hc1, hcM⟩
    obtain ⟨hcap_sum, hcnt_fn⟩ := vbaCubby_capacity_bounds hctx.env hrep hfc
    have hcnt1_lt : insCnt vp s.mem sc cNew + 1 < 2 ^ (6 * vp.ell) :=
      (Nat.succ_le_of_lt (hcnt_fn _ (Nat.mod_lt sc hctx.env.scPerCubby_pos)
        ((hfwd _ hfc _ (Nat.mod_lt sc hctx.env.scPerCubby_pos)).2.1.mpr
          ((Nat.div_add_mod' sc (vbaScPerCubby vp)).symm ▸ harr0))
        cNew hc_in)).trans_lt (Nat.div_lt_self (Nat.two_pow_pos _) hctx.env.G_ge)
    simp only [hc0, pure_bind, Nat.one_shiftLeft, show cNew ≤ vp.frp.b / 16 + 1 from hcM,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 6 ≤ 10)) (vbaEnv_arith hctx.env).1,
      lt_of_lt_of_le (by decide : 0 < 2) hctx.env.G_ge,
      show 0 < 2 ^ (6 * vp.ell) / vp.G from hctx.env.scPerCubby_pos,
      show sc < vp.numCubbies * (2 ^ (6 * vp.ell) / vp.G) from hsc, and_self, ↓reduceIte]
    refine (vbaPrepareInsertSlotGenProg_framedTriple hctx hwf hfc hc1 hcM hcnt1_lt fun _ =>
      ⟨(hcub _ hfc).2.2.1, (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
          List.toFinset_card_le _)).trans_lt ((Finset.sum_congr rfl fun c' hc' =>
          ((hcub _ hfc).2.2.2.2.2.2 c' hc').2.2.2.2.2.1).symm ▸ hcap_sum), hpoolG,
        Nat.lt_of_succ_le (vbaActivePageCount_eq_cardGlob hcub hcardG ▸ hbudget)⟩).call
      subset_rfl (c₂ := 8) fun prep s₁ hprep _ => ?_
    exact (vbaCommitSlabGenProg_framedTriple (hctx.of_mod hprep.mod) hprep.wf hsc hc1 hcM
      hprep.targetLocP_lt (if hz : prep.newSlot = 0 then (hprep.zero hz).targetGOff_lt
        else hpoolG.mem_lt (vba_nz_targetGOff_mem hfc hc_in (hcub _ hfc) hprep hz).2)
      (hprep.newSlot_eq.symm ▸ vbaSlabBit_le_pageBits
        (Nat.mod_lt _ (vbaSlabBits_le_pageBits hctx.env hcM).2.2))
      (delimNew := packDelim4 A') (dataNew := packData4 A')).mono le_rfl fun _ _ hcom =>
      InsertStep.ins_rep_post ⟨hctx.env, hsc, harr0, hfit', hc0, hc0_iff, hc1, hcM, hlb, hdl, hdt,
        hcnt1_lt, hsz, hfwd, hpoolG, hcub, hdG, hcardG, hprep, hcom⟩

/-- Top-level `Memory.FramedTriple` specification for `vbaWriteGenProg`: updates logical entry
`d.idx < vbaNumSc d.vp * d.vp.G` to `d.newVal` within `cost ≤ 94` over `vbaOwnedWords d.vp`,
establishing `VBAWritePost` (`Memory.WellFormed`, `VBAModifiesOnly`, `VarBitArrayRep`, and
`vbaActivePageCount ≤ + 1`). -/
public theorem vbaWriteGenProg_framedTriple {w : ℕ} {d : VBAWriteInput} {s : Memory.State}
    {arr : ℕ → MiniArray ℕ d.vp.G}
    (hpre : VBAPre w d.vp s) (hdisj : VBADisjoint w d.vp)
    (hwf : Memory.WellFormed w s) (hfr_rep : FRTablesRep d.vp.frp s.mem)
    (hrep : VarBitArrayRep d.vp arr s.mem)
    (hidx : d.idx < vbaNumSc d.vp * d.vp.G)
    (hbudget : vbaActivePageCount d.vp s.mem + 1 ≤ d.vp.maxPages)
    (hfit_new : d.vp.G + nibblePref
      ((arr (d.idx / d.vp.G)).write
        ⟨d.idx % d.vp.G, Nat.mod_lt _ (lt_of_lt_of_le (by decide) hpre.1.G_ge)⟩
        d.newVal) d.vp.G ≤ d.vp.frp.b / 2) :
    let sc := d.idx / d.vp.G
    let inSc : Fin d.vp.G :=
      ⟨d.idx % d.vp.G, Nat.mod_lt _ (lt_of_lt_of_le (by decide) hpre.1.G_ge)⟩
    Memory.FramedTriple w s (vbaWriteGenProg d) 94 (vbaOwnedWords d.vp)
      (VBAWritePost d.vp (Function.update arr sc ((arr sc).write inSc d.newVal)) s) := by
  obtain rfl := hpre.1.w_eq
  let vp := d.vp
  let sc := d.idx / vp.G
  have hG_pos : 0 < vp.G := lt_of_lt_of_le (by decide) hpre.1.G_ge
  let inSc : Fin vp.G := ⟨d.idx % vp.G, Nat.mod_lt _ hG_pos⟩
  let A' := (arr sc).write inSc d.newVal
  have hsc : sc < vbaNumSc vp := (Nat.div_lt_iff_lt_mul hG_pos).mpr hidx
  have hctx : VBAWriteCtx vp.frp.w vp s.frontier := ⟨hpre.1, hdisj, hpre.2.2.1, hpre.2.2.2⟩
  obtain ⟨_, _, hsz, _⟩ := id hrep
  have hfit_old := (hsz sc hsc).trans (Nat.div_le_self _ _)
  have hfit_new_b := hfit_new.trans (Nat.div_le_self _ _)
  rw [vbaWriteGenProg_eq]
  simp only [show 0 < d.vp.G from hG_pos, pure_bind, ↓reduceIte]
  refine (framedTriple_vbaReadSubChunkWordsGen hpre hrep hsc).call (Set.empty_subset _) (c₂ := 88)
    fun _ _ ⟨hs₁, hw₁⟩ _ => ?_
  rw [hs₁, hw₁]
  refine (framedTriple_spliceSubChunkGen hpre.2.1 hfr_rep (arr sc) inSc d.newVal hfit_old
    hfit_new_b).call (Set.empty_subset _) (c₂ := 80) fun wordsNew s₂ ⟨hs₂, hwNew⟩ _ => ?_
  rw [hs₂, hwNew]
  refine (framedTriple_vbaSubChunkClassGen hpre.2.1 hfr_rep hpre.1.G_ge A' hfit_new).call
    (Set.empty_subset _) (c₂ := 78) fun cNew _ ⟨hs₃, hc0_iff, hcne⟩ _ => ?_
  rw [hs₃]
  refine (vbaRemoveCoreGenProg_framedTriple hctx hwf hrep hsc).call subset_rfl (c₂ := 34)
    fun _ _ ⟨hwf₄, hmod₄, hrep₄, hpage₄⟩ _ => ?_
  exact (vbaInsertCoreGenProg_framedTriple (hctx.of_mod hmod₄) hwf₄ hrep₄ hsc
    (Function.update_self sc _ arr) ((Nat.add_le_add_right hpage₄ 1).trans hbudget) hfit_new
    hc0_iff hcne).mono le_rfl fun _ _ hpost₅ =>
    ⟨hpost₅.wf, hmod₄.trans hpost₅.mod, Function.update_idem _ _ arr ▸ hpost₅.rep,
      hpost₅.activePageCount_le.trans (Nat.add_le_add_right hpage₄ 1)⟩

/-! ## Section 4: Cross-Instance Frame Preservation Corollaries -/

private theorem vba_aux_not_mem_owned {vp vp' : VBAParams} {a : ℕ}
    (hdisj' : VBADisjoint vp'.frp.w vp') (hinst : vp.instIdx < 8)
    (hbase_eq : vp'.frp.base = vp.frp.base)
    (haux_disj : vp'.offAux + 3 * vp'.regWords ≤ vp.offAux ∨
      vp.offAux + 3 * vp.regWords ≤ vp'.offAux)
    (haux_meta' : vp'.offAux + 3 * vp'.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / vp.frp.w + 2 ≤
        vp'.offAux)
    (ha : vp'.frp.base + vp'.offAux ≤ a ∧ a < vp'.frp.base + vp'.offAux + 3 * vp'.regWords) :
    a ∉ vbaOwnedWords vp := by
  have h32A' := hdisj'.1
  rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> omega

/-- Cross-instance frame corollary: a `VBAModifiesOnly vp s s'` transition preserves
`VarBitArrayRep vp' arr'` for every other dynamic `VarBitArray` instance `vp'`
(`vp'.instIdx ≠ vp.instIdx`) sharing `(base, offMeta, w, ell, maxPages)` with disjoint
`AuxRegion`s. -/
public theorem VarBitArrayRep.of_vbaWrite_other {vp vp' : VBAParams}
    {arr' : ℕ → MiniArray ℕ vp'.G} {s s' : Memory.State}
    (hdisj : VBADisjoint vp.frp.w vp) (hinst : vp.instIdx < 8)
    (henv' : VBAEnv vp'.frp.w vp') (hdisj' : VBADisjoint vp'.frp.w vp')
    (hw_eq : vp'.frp.w = vp.frp.w) (hbase_eq : vp'.frp.base = vp.frp.base)
    (hmeta_eq : vp'.offMeta = vp.offMeta) (hell_eq : vp'.ell = vp.ell)
    (hmp_eq : vp'.maxPages = vp.maxPages) (hi_ne : vp'.instIdx ≠ vp.instIdx)
    (haux_disj : vp'.offAux + 3 * vp'.regWords ≤ vp.offAux ∨
      vp.offAux + 3 * vp.regWords ≤ vp'.offAux)
    (haux_meta' : vp'.offAux + 3 * vp'.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / vp.frp.w + 2 ≤
        vp'.offAux)
    (haux'_meta : vp.offAux + 3 * vp.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp'.instIdx + 1) * vp'.maxPages) * vbaPageBits vp'.ell) / vp.frp.w + 2 ≤
        vp.offAux)
    (hmod : VBAModifiesOnly vp s s') (hrep' : VarBitArrayRep vp' arr' s.mem) :
    VarBitArrayRep vp' arr' s'.mem := by
  have hiI' := henv'.instIdx_lt
  obtain ⟨h32A, h32M, _⟩ := hdisj
  obtain ⟨_, hmem, hbit⟩ := hmod
  have hhdr : ∀ off < 2, s'.mem (vp'.frp.base + 16 + 2 * vp'.instIdx + off) =
      s.mem (vp'.frp.base + 16 + 2 * vp'.instIdx + off) := fun _ _ => hmem _ (by
    rintro ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> omega)
  refine VarBitArrayRep.congr_mem henv' hrep' ⟨hhdr 0 (by decide), hhdr 1 (by decide)⟩
    (fun a ha => hmem a (vba_aux_not_mem_owned hdisj' hinst hbase_eq haux_disj haux_meta' ha))
    fun p ⟨hplo, hphi⟩ => ?_
  rw [hbase_eq, hmeta_eq, hw_eq]
  refine hbit p (fun ⟨h1, h2⟩ => ?_) (fun ⟨h1, h2⟩ => ?_)
  · simp only [hell_eq, hmp_eq, Nat.mul_assoc] at hplo hphi h1 h2
    rcases lt_or_gt_of_ne hi_ne with h | h <;> nlinarith
  · have hdiv := Nat.div_le_div_right (c := vp.frp.w) hphi.le
    have := Nat.zero_le (p / vp.frp.w)
    omega

/-- Cross-instance frame corollary: a `VBAModifiesOnly vp s s'` transition preserves
`vbaActivePageCount vp'` for every other dynamic `VarBitArray` instance `vp'` sharing `base` with
disjoint `AuxRegion`s. -/
public theorem vbaActivePageCount_of_vbaWrite_other {vp vp' : VBAParams} {s s' : Memory.State}
    (hmod : VBAModifiesOnly vp s s')
    (henv' : VBAEnv vp'.frp.w vp') (hdisj' : VBADisjoint vp'.frp.w vp')
    (hinst : vp.instIdx < 8) (hbase_eq : vp'.frp.base = vp.frp.base)
    (haux_disj : vp'.offAux + 3 * vp'.regWords ≤ vp.offAux ∨
      vp.offAux + 3 * vp.regWords ≤ vp'.offAux)
    (haux_meta' : vp'.offAux + 3 * vp'.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / vp.frp.w + 2 ≤
        vp'.offAux) :
    vbaActivePageCount vp' s'.mem = vbaActivePageCount vp' s.mem :=
  vbaActivePageCount_congr henv' fun a ⟨hlo, hhi⟩ =>
    hmod.2.1 a (vba_aux_not_mem_owned hdisj' hinst hbase_eq haux_disj haux_meta'
      ⟨by omega, by omega⟩)

/-! ## Section 5: Non-Vacuous Concrete Witness -/

/-- Closed non-vacuity check instantiating `vbaWriteGenProg_framedTriple` on an initialized
zero `VarBitArray` witness at `w = 266369` by writing the non-zero value `5` into entry `0`. -/
private example :
    ∃ (vp : VBAParams) (s : Memory.State) (hG : 0 < vp.G),
      Memory.FramedTriple 266369 s (vbaWriteGenProg ⟨vp, 0, 5⟩) 94 (vbaOwnedWords vp)
        (VBAWritePost vp
          (Function.update (fun _ => MiniArray.init 0) 0
            ((MiniArray.init 0).write ⟨0, hG⟩ 5)) s) := by
  obtain ⟨vp, t, hpre, hwf, hfr, hrep, h32, hmeta_eq, hG, hmp, hcub, hact0⟩ :=
    VBAPre.exists_init_witness
  have hG_pos : 0 < vp.G := by omega
  have hdisj : VBADisjoint 266369 vp := ⟨by omega, by omega, Or.inl hmeta_eq.ge⟩
  have hnb : ∀ i : Fin vp.G, nibblePref ((MiniArray.init (K := vp.G) 0).write i 5) vp.G ≤ vp.G :=
    fun i => by
      rw [nibblePref_full_eq_sum]
      refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun j _ => ?_).trans_eq
        (by rw [Finset.card_fin, nsmul_eq_mul, Nat.cast_id, Nat.mul_one])
      have hlt : ((MiniArray.init (K := vp.G) 0).write i 5).data j < 2 ^ 4 := by
        dsimp only [MiniArray.write, MiniArray.init]
        by_cases hj : j = i
        · rw [hj, Function.update_self]
          decide
        · rw [Function.update_of_ne hj]
          decide
      have := nibbleSize_le_of_lt_two_pow hlt
      omega
  have := hpre.1.ell_ge
  have := hpre.1.ell_mul_lt_b
  refine ⟨vp, t, hG_pos, ?_⟩
  simpa only [Nat.zero_div, Nat.zero_mod] using
    vbaWriteGenProg_framedTriple (d := ⟨vp, 0, 5⟩) hpre hdisj hwf hfr hrep
      (Nat.mul_pos (Nat.mul_pos hcub hpre.1.scPerCubby_pos) hG_pos)
      (show vbaActivePageCount vp t.mem + 1 ≤ vp.maxPages by omega)
      (by
        have := hnb ⟨0 % vp.G, Nat.mod_lt _ hG_pos⟩
        dsimp only
        omega)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
