/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRemoveStep
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega

/-!
# Swap-Compacted Dynamic `VarBitArray` Core Remove Specification

Composes the stage contracts from `VarBitArrayRemoveStep` into full `Memory.FramedTriple`
specifications for `vbaFinishRemoveClassGenProg` and `vbaRemoveCoreGenProg`, establishing
full `VarBitArrayRep` preservation across swap-compaction removal of a logical sub-chunk `sc` and
monotonicity of `vbaActivePageCount`.

## Main results
* `vba_slot_page_mem`, `vba_tail_page_mem`, `vba_pageGOff_inj_cls`: shared `VBACubbySpec`
  slot-page membership, tail-page membership, and cross-cubby/cross-class `vbaPageGOff`
  injectivity lemmas.
* `vba_aux1_eq_of_step`, `vba_slot_slice_disjoint`, `vba_cubbyCls_of_pack`, `vba_rep_update_cls`:
  shared single-class `Aux1` row-major frame, slab-slice disjointness, packed-descriptor
  `VBACubbyClsSpec` constructor, and `VarBitArrayRep` reassembly lemmas reused across removal and
  insertion.
* `vbaFinishRemoveClassGenProg_framedTriple`: `Memory.FramedTriple` specification for
  `vbaFinishRemoveClassGenProg` with `memoryCost ≤ 22` over `vbaOwnedWords vp`, preserving
  `Memory.WellFormed` and `PoolInv` on both the cubby-local and global free-page pools.
* `vbaRemoveCoreGenProg_framedTriple`: `Memory.FramedTriple` specification for
  `vbaRemoveCoreGenProg` with `memoryCost ≤ 44` over `vbaOwnedWords vp`, preserving
  `Memory.WellFormed`, `VBAModifiesOnly vp`,
  `VarBitArrayRep vp (Function.update arr sc (MiniArray.init 0))`, and monotonicity of
  `vbaActivePageCount vp`.

## Implementation notes
* Closed `private example` witnesses at the bottom exercise both
  `vbaFinishRemoveClassGenProg_framedTriple` (non-empty keep branch) and
  `vbaRemoveCoreGenProg_framedTriple` at `w = 266369`. -/

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure Finset
open Cslib.DataStructure.Dictionary.KickTree BitPackedArray IntrusiveDListPool MiniArraySlice

/-! ## Section 1: List, Division, `ClassPageChain`, and Shared Update Helpers -/

private theorem mem_dropLast_iff_of_nodup {L : List ℕ} {x : ℕ} (hnd : L.Nodup) (hne : L ≠ []) :
    x ∈ L.dropLast ↔ x ∈ L ∧ x ≠ L.getD (L.length - 1) 0 := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos),
    Option.getD_some, ← List.getLast_eq_getElem hne]
  exact ⟨fun hx => ⟨List.dropLast_subset L hx, List.Pairwise.rel_dropLast_getLast hnd hx⟩,
    fun ⟨hx, hnx⟩ => List.mem_dropLast_of_mem_of_ne_getLast hx hnx⟩

private theorem ClassPageChain.dropLast {prevOf : ℕ → ℕ} :
    ∀ {L : List ℕ} {tailLoc : ℕ}, ClassPageChain prevOf L tailLoc →
      ClassPageChain prevOf L.dropLast (prevOf tailLoc)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [_, _], _, ⟨rfl, hprev⟩ => hprev
  | _ :: _ :: _ :: _, _, ⟨hch, hprev⟩ => ⟨ClassPageChain.dropLast hch, hprev⟩

private theorem pred_div_eq_ceil_div_sub_one {cnt cap : ℕ} (hcnt : 0 < cnt) (hcap : 0 < cap) :
    1 ≤ (cnt + cap - 1) / cap ∧ (cnt - 1) / cap = (cnt + cap - 1) / cap - 1 := by
  rw [show cnt + cap - 1 = (cnt - 1) + cap by omega, Nat.add_div_right _ hcap]
  exact ⟨Nat.le_add_left 1 _, (Nat.add_sub_cancel _ 1).symm⟩

/-- Active-slot page membership, global-pool membership, and slab bit-end bound extracted from
`VBACubbySpec` for any slot `k` below class `(fc, c)`'s active count. -/
public theorem vba_slot_page_mem {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ} {fc c k : ℕ}
    (hcub : VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) :
    let slabW := vbaSlabBits vp.ell c
    let cap := vbaPageBits vp.ell / slabW
    let lp := (locPagesOf fc c).getD (k / cap) 0
    k / cap < (locPagesOf fc c).length ∧ lp ∈ locPagesOf fc c ∧
      lp ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset) ∧
      vbaPageGOff vp mem fc lp ∈ activeGlob ∧
      (k % cap) * slabW + slabW ≤ vbaPageBits vp.ell := by
  intro slabW cap lp
  obtain ⟨_, _, _, _, hact_inG, _, hcls⟩ := hcub
  obtain ⟨hcap, _, _, _, _, hlen, _, _, _⟩ := hcls c hc_in
  have hdiv : k / cap < (locPagesOf fc c).length :=
    hlen.symm ▸ Nat.div_lt_add_sub_one_div hk hcap
  have hmem : lp ∈ locPagesOf fc c := List.getD_mem 0 hdiv
  have hact := (Finset.mem_biUnion (t := fun c' => (locPagesOf fc c').toFinset)).mpr
    ⟨c, hc_in, List.mem_toFinset.mpr hmem⟩
  exact ⟨hdiv, hmem, hact, hact_inG _ hact, vbaSlabBit_le_pageBits (Nat.mod_lt k hcap)⟩

/-- Non-empty class tail-page lookup, local-pool membership, and global-pool membership extracted
from `VBACubbySpec`. -/
public theorem vba_tail_page_mem {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ} {fc c : ℕ}
    (hcub : VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hcnt_pos : 0 < vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) :
    let tail := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) / 2 ^ (6 * vp.ell)
    0 < (locPagesOf fc c).length ∧
      (locPagesOf fc c).getD ((locPagesOf fc c).length - 1) 0 = tail ∧
      tail ∈ locPagesOf fc c ∧
      tail ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset) ∧
      vbaPageGOff vp mem fc tail ∈ activeGlob := by
  intro tail
  obtain ⟨_, _, _, _, hact_inG, _, hcls⟩ := hcub
  obtain ⟨hcap, _, _, _, _, hlen, _, hch, _⟩ := hcls c hc_in
  have hlen_pos : 0 < (locPagesOf fc c).length :=
    hlen.symm ▸ (pred_div_eq_ceil_div_sub_one hcnt_pos hcap).1
  have hlast : (locPagesOf fc c).getD ((locPagesOf fc c).length - 1) 0 = tail :=
    ClassPageChain.getD_last (List.ne_nil_of_length_pos hlen_pos) hch
  have hmem : tail ∈ locPagesOf fc c := hlast ▸ List.getD_mem 0 (Nat.sub_lt hlen_pos Nat.one_pos)
  have hact := (Finset.mem_biUnion (t := fun c' => (locPagesOf fc c').toFinset)).mpr
    ⟨c, hc_in, List.mem_toFinset.mpr hmem⟩
  exact ⟨hlen_pos, hlast, hmem, hact, hact_inG _ hact⟩

/-- Injectivity of `vbaPageGOff` across all active `(fc, c, lp)` triples under `VBACubbySpec` and
cross-cubby global-page disjointness. -/
public theorem vba_pageGOff_inj_cls {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ}
    (hcub : ∀ fc < vp.numCubbies, VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hdisjG : ∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
      ∀ lp₁ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
        (fun c' => (locPagesOf fc₁ c').toFinset),
      ∀ lp₂ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
        (fun c' => (locPagesOf fc₂ c').toFinset),
        vbaPageGOff vp mem fc₁ lp₁ ≠ vbaPageGOff vp mem fc₂ lp₂)
    {fc₁ fc₂ c₁ c₂ lp₁ lp₂ : ℕ} (hfc₁ : fc₁ < vp.numCubbies) (hfc₂ : fc₂ < vp.numCubbies)
    (hc₁ : c₁ ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) (hc₂ : c₂ ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hlp₁ : lp₁ ∈ locPagesOf fc₁ c₁) (hlp₂ : lp₂ ∈ locPagesOf fc₂ c₂)
    (heq : vbaPageGOff vp mem fc₁ lp₁ = vbaPageGOff vp mem fc₂ lp₂) :
    fc₁ = fc₂ ∧ c₁ = c₂ ∧ lp₁ = lp₂ := by
  have ha₁ := (Finset.mem_biUnion (t := fun c' => (locPagesOf fc₁ c').toFinset)).mpr
    ⟨c₁, hc₁, List.mem_toFinset.mpr hlp₁⟩
  have ha₂ := (Finset.mem_biUnion (t := fun c' => (locPagesOf fc₂ c').toFinset)).mpr
    ⟨c₂, hc₂, List.mem_toFinset.mpr hlp₂⟩
  obtain rfl : fc₁ = fc₂ := by_contra fun hne => hdisjG fc₁ hfc₁ fc₂ hfc₂ hne lp₁ ha₁ lp₂ ha₂ heq
  obtain ⟨_, _, _, hdisjL, _, hinjG, _⟩ := hcub fc₁ hfc₁
  have hlp_eq := hinjG lp₁ ha₁ lp₂ ha₂ heq
  exact ⟨rfl, by_contra fun hne => Finset.disjoint_left.mp (hdisjL c₁ hc₁ c₂ hc₂ hne)
    (List.mem_toFinset.mpr hlp₁) (List.mem_toFinset.mpr (hlp_eq ▸ hlp₂)), hlp_eq⟩

/-- Row-major `Aux1` preservation across a step touching only class descriptor `(fc, 1 + c)` and,
when `P` holds, cubby `fc`'s pool header `(fc, 0)` and local-page metadata slot `(fc, pL + lp₀)`. -/
public theorem vba_aux1_eq_of_step {vp : VBAParams} {m m' : ℕ → ℕ} {P : Prop}
    {fc c lp₀ fc' r : ℕ} (hc_lt : 1 + c < 2 * vbaPLocal vp.ell)
    (hlp₀ : P → lp₀ < vbaPLocal vp.ell)
    (haux : ∀ idx < vp.numCubbies * (2 * vbaPLocal vp.ell),
      idx ≠ fc * (2 * vbaPLocal vp.ell) + 1 + c →
      (P → idx ≠ fc * (2 * vbaPLocal vp.ell) ∧
        idx ≠ fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp₀) →
      vbaAux1 vp m' idx = vbaAux1 vp m idx)
    (hfc' : fc' < vp.numCubbies) (hr : r < 2 * vbaPLocal vp.ell)
    (hne_c : ¬(fc' = fc ∧ r = 1 + c))
    (hne_p : P → fc' = fc → r ≠ 0 ∧ r ≠ vbaPLocal vp.ell + lp₀) :
    vbaAux1 vp m' (fc' * (2 * vbaPLocal vp.ell) + r) =
      vbaAux1 vp m (fc' * (2 * vbaPLocal vp.ell) + r) := by
  refine haux _ (by stride_omega)
    (fun he => hne_c (Nat.mul_add_inj_right hr hc_lt (he.trans (Nat.add_assoc _ _ _))))
    fun hP => ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨hf, hr0⟩ := Nat.mul_add_inj_right hr (by omega) (he.trans (Nat.add_zero _).symm)
    exact (hne_p hP hf).1 hr0
  · have := hlp₀ hP
    obtain ⟨hf, hrm⟩ := Nat.mul_add_inj_right hr (by omega) (he.trans (Nat.add_assoc _ _ _))
    exact (hne_p hP hf).2 hrm

/-- Two distinct in-bounds slab slots `(fc₁, c₁, k₁)` and `(fc₂, c₂, k₂)` occupy either distinct
global pages or disjoint intra-page bit ranges. -/
public theorem vba_slot_slice_disjoint {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ}
    (hcub : ∀ fc < vp.numCubbies, VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hdisjG : ∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
      ∀ lp₁ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
        (fun c' => (locPagesOf fc₁ c').toFinset),
      ∀ lp₂ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
        (fun c' => (locPagesOf fc₂ c').toFinset),
        vbaPageGOff vp mem fc₁ lp₁ ≠ vbaPageGOff vp mem fc₂ lp₂)
    {fc₁ fc₂ c₁ c₂ k₁ k₂ : ℕ} (hfc₁ : fc₁ < vp.numCubbies) (hfc₂ : fc₂ < vp.numCubbies)
    (hc₁ : c₁ ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) (hc₂ : c₂ ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hd₁ : k₁ / (vbaPageBits vp.ell / vbaSlabBits vp.ell c₁) < (locPagesOf fc₁ c₁).length)
    (hd₂ : k₂ / (vbaPageBits vp.ell / vbaSlabBits vp.ell c₂) < (locPagesOf fc₂ c₂).length)
    (hne : ¬(fc₁ = fc₂ ∧ c₁ = c₂ ∧ k₁ = k₂)) :
    let sw₁ := vbaSlabBits vp.ell c₁
    let sw₂ := vbaSlabBits vp.ell c₂
    let cap₁ := vbaPageBits vp.ell / sw₁
    let cap₂ := vbaPageBits vp.ell / sw₂
    vbaPageGOff vp mem fc₁ ((locPagesOf fc₁ c₁).getD (k₁ / cap₁) 0) ≠
        vbaPageGOff vp mem fc₂ ((locPagesOf fc₂ c₂).getD (k₂ / cap₂) 0) ∨
      (k₁ % cap₁) * sw₁ + sw₁ ≤ (k₂ % cap₂) * sw₂ ∨
      (k₂ % cap₂) * sw₂ + sw₂ ≤ (k₁ % cap₁) * sw₁ := by
  intro sw₁ sw₂ cap₁ cap₂
  by_cases hg : vbaPageGOff vp mem fc₁ ((locPagesOf fc₁ c₁).getD (k₁ / cap₁) 0) =
      vbaPageGOff vp mem fc₂ ((locPagesOf fc₂ c₂).getD (k₂ / cap₂) 0)
  · obtain ⟨rfl, rfl, hlp⟩ := vba_pageGOff_inj_cls hcub hdisjG hfc₁ hfc₂ hc₁ hc₂
      (List.getD_mem 0 hd₁) (List.getD_mem 0 hd₂) hg
    obtain ⟨_, _, _, _, _, _, hcls⟩ := hcub fc₁ hfc₁
    obtain ⟨_, _, _, _, hnd, _, _, _, _⟩ := hcls c₁ hc₁
    have hq := List.getD_inj_of_nodup hnd 0 hd₁ hd₂ hlp
    have hm : k₁ % cap₁ ≠ k₂ % cap₁ := fun hme => hne ⟨rfl, rfl, by
      rw [← Nat.div_add_mod k₁ cap₁, ← Nat.div_add_mod k₂ cap₁, hq, hme]⟩
    exact Or.inr ((lt_or_gt_of_ne hm).imp
      (fun _ => show (k₁ % cap₁) * sw₁ + sw₁ ≤ (k₂ % cap₁) * sw₁ by stride_omega)
      (fun _ => show (k₂ % cap₁) * sw₁ + sw₁ ≤ (k₁ % cap₁) * sw₁ by stride_omega))
  · exact Or.inl hg

/-- Constructs `VBACubbyClsSpec` at `(fc, c)` from a packed class descriptor storing `0` when
`cnt = 0` and `cnt + tail * 2 ^ (6 * vp.ell)` otherwise. -/
public theorem vba_cubbyCls_of_pack {vp : VBAParams} {L : ℕ → ℕ → List ℕ} {m : ℕ → ℕ}
    {fc c cnt tail : ℕ}
    (hcap : 0 < vbaPageBits vp.ell / vbaSlabBits vp.ell c)
    (hcnt : cnt < 2 ^ (6 * vp.ell))
    (hraw : vbaAux1 vp m (fc * (2 * vbaPLocal vp.ell) + 1 + c) =
      if cnt = 0 then 0 else cnt + tail * 2 ^ (6 * vp.ell))
    (hlist : (L fc c).Nodup ∧
      (L fc c).length = (cnt + vbaPageBits vp.ell / vbaSlabBits vp.ell c - 1) /
        (vbaPageBits vp.ell / vbaSlabBits vp.ell c) ∧
      (cnt ≠ 0 → ClassPageChain
        (fun lp => vbaAux1 vp m (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
          vbaPLocal vp.ell) (L fc c) tail))
    (hown : ∀ k < cnt,
      let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
      let own := vbaOwnerOf vp m L fc ⟨c, k⟩
      own < vbaScPerCubby vp ∧
        vbaScDir vp m (fc * vbaScPerCubby vp + own) =
          c + (L fc c).getD (k / cap) 0 * 2 ^ vp.ell + (k % cap) * 2 ^ (5 * vp.ell)) :
    VBACubbyClsSpec vp L m fc c := by
  obtain ⟨hnd, hlen, hch⟩ := hlist
  dsimp only [VBACubbyClsSpec]
  refine ⟨hcap, readPacked_lt _ _ _ _ _, Nat.mod_lt _ (Nat.two_pow_pos _), vbaAux1_tail_lt,
    hnd, ?_⟩
  by_cases hz : cnt = 0
  · subst hz
    rw [hraw, ite_eq_left rfl, Nat.zero_mod, Nat.zero_div]
    have hnil : L fc c = [] := List.length_eq_zero_iff.mp
      (hlen.trans (Nat.zero_add _ ▸ Nat.div_eq_of_lt (Nat.sub_lt hcap Nat.one_pos)))
    exact ⟨hlen, fun _ => rfl, hnil ▸ trivial, hown⟩
  · rw [hraw, ite_eq_right hz, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcnt,
      Nat.add_mul_div_of_lt _ hcnt]
    exact ⟨hlen, fun h0 => (hz h0).elim, hch hz, hown⟩

private theorem vba_page_sets_step {vp : VBAParams} {L : ℕ → ℕ → List ℕ} {Lnew : List ℕ}
    {G Gnew : Finset ℕ} {m m' : ℕ → ℕ} {P : Prop} [Decidable P] {fc c : ℕ}
    (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hcub : ∀ fc' < vp.numCubbies, VBACubbySpec vp L G m fc')
    (hdisjG : ∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
      ∀ lp₁ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc₁ c').toFinset),
      ∀ lp₂ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc₂ c').toFinset),
        vbaPageGOff vp m fc₁ lp₁ ≠ vbaPageGOff vp m fc₂ lp₂)
    (hfresh : P → ∀ lp ∈ Lnew, lp ∉ L fc c →
      lp ∉ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc c').toFinset) ∧
      vbaPageGOff vp m' fc lp ∈ Gnew ∧ vbaPageGOff vp m' fc lp ∉ G ∧
      ∀ lp' ∈ Lnew, lp' ∉ L fc c →
        vbaPageGOff vp m' fc lp = vbaPageGOff vp m' fc lp' → lp = lp')
    (hpg_old : ∀ fc' < vp.numCubbies,
      ∀ lp ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc' c').toFinset),
        vbaPageGOff vp m' fc' lp = vbaPageGOff vp m fc' lp)
    (hpg_keep : P → ∀ fc' < vp.numCubbies, ∀ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
      ∀ lp ∈ (if fc' = fc ∧ c' = c then Lnew else L fc' c'),
        vbaPageGOff vp m fc' lp ∈ G → vbaPageGOff vp m fc' lp ∈ Gnew) :
    let L' := fun fc' c' => if P ∧ fc' = fc ∧ c' = c then Lnew else L fc' c'
    let pool := fun (M : ℕ → ℕ → List ℕ) fc' =>
      (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (M fc' c').toFinset)
    (P → fc < vp.numCubbies →
      (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L' fc c').toFinset) =
        ((Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc c').toFinset) \
          (L fc c).toFinset) ∪ Lnew.toFinset) ∧
      (∀ fc' < vp.numCubbies, ∀ c₁ ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
        ∀ c₂ ∈ Finset.Icc 1 (vbaCMax vp.frp.b), c₁ ≠ c₂ →
          Disjoint (L' fc' c₁).toFinset (L' fc' c₂).toFinset) ∧
      (∀ fc' < vp.numCubbies, ∀ lp ∈ pool L' fc',
        vbaPageGOff vp m' fc' lp ∈ if P then Gnew else G) ∧
      (∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, ∀ lp₁ ∈ pool L' fc₁, ∀ lp₂ ∈ pool L' fc₂,
        vbaPageGOff vp m' fc₁ lp₁ = vbaPageGOff vp m' fc₂ lp₂ → fc₁ = fc₂ ∧ lp₁ = lp₂) := by
  intro L' pool
  have hcase : ∀ {fc' c' lp}, lp ∈ L' fc' c' →
      lp ∈ L fc' c' ∨ (P ∧ fc' = fc ∧ c' = c ∧ lp ∈ Lnew ∧ lp ∉ L fc c) := by grind only
  have hold : ∀ {fc' c' lp}, fc' < vp.numCubbies → c' ∈ Icc 1 (vbaCMax vp.frp.b) →
      lp ∈ L fc' c' → vbaPageGOff vp m' fc' lp = vbaPageGOff vp m fc' lp ∧
        vbaPageGOff vp m' fc' lp ∈ G := fun {fc' c' lp} hfc' hc' ho => by
    have ha : lp ∈ pool L fc' := mem_biUnion.mpr ⟨c', hc', List.mem_toFinset.mpr ho⟩
    obtain ⟨_, _, _, _, hinG, _⟩ := hcub fc' hfc'
    exact ⟨hpg_old fc' hfc' lp ha, hpg_old fc' hfc' lp ha ▸ hinG lp ha⟩
  refine ⟨fun hP hfc => ?_, fun fc' hfc' c₁ hc₁ c₂ hc₂ hne => ?_,
    fun fc' hfc' lp hlp => ?_, fun fc₁ h1 fc₂ h2 lp₁ hl1 lp₂ hl2 he => ?_⟩
  · obtain ⟨_, _, _, hdisjL, _⟩ := hcub fc hfc
    ext x
    simp only [L', hP, true_and, mem_biUnion, mem_union, mem_sdiff]
    grind only [disjoint_left]
  · obtain ⟨_, _, _, hdisjL, _⟩ := hcub fc' hfc'
    grind only [disjoint_left, mem_biUnion, List.mem_toFinset]
  · obtain ⟨c', hc', hlp'⟩ := mem_biUnion.mp hlp
    rcases hcase (List.mem_toFinset.mp hlp') with ho | ⟨hP, rfl, rfl, hm, hn⟩
    · obtain ⟨hpe, hpg⟩ := hold hfc' hc' ho
      split_ifs with hP
      · exact hpe.symm ▸ hpg_keep hP fc' hfc' c' hc' lp
          (by simpa only [L', hP, true_and, List.mem_toFinset] using hlp') (hpe ▸ hpg)
      · exact hpg
    · exact match hfresh hP lp hm hn with | ⟨_, hin, _⟩ => ite_eq_left hP ▸ hin
  · obtain ⟨c₁, hc₁, hm1⟩ := mem_biUnion.mp hl1
    obtain ⟨c₂, hc₂, hm2⟩ := mem_biUnion.mp hl2
    rcases hcase (List.mem_toFinset.mp hm1) with ho1 | ⟨hP, rfl, rfl, a1, b1⟩ <;>
    rcases hcase (List.mem_toFinset.mp hm2) with ho2 | ⟨hP', hf, _, a2, b2⟩
    · obtain ⟨hf, _, hl⟩ := vba_pageGOff_inj_cls hcub hdisjG h1 h2 hc₁ hc₂ ho1 ho2
        ((hold h1 hc₁ ho1).1.symm.trans (he.trans (hold h2 hc₂ ho2).1))
      exact ⟨hf, hl⟩
    · obtain ⟨_, _, hnin, _⟩ := hfresh hP' lp₂ a2 b2
      exact (hnin (hf ▸ he ▸ (hold h1 hc₁ ho1).2)).elim
    · obtain ⟨_, _, hnin, _⟩ := hfresh hP lp₁ a1 b1
      exact (hnin (he.symm ▸ (hold h2 hc₂ ho2).2)).elim
    · exact match hfresh hP lp₁ a1 b1 with | ⟨_, _, _, h⟩ => ⟨hf.symm, h lp₂ a2 b2 (hf ▸ he)⟩

/-- Reassembles `VarBitArrayRep` and records the new and old `vbaActivePageCount` values after
updating logical sub-chunk `sc` to `A'` and replacing class `(fc, c)`'s page list with `Lnew` and
the global active set with `Gnew` (changing size by one page) when `P` holds. -/
public theorem vba_rep_update_cls {vp : VBAParams} {arr : ℕ → MiniArray ℕ vp.G}
    {A' : MiniArray ℕ vp.G} {L : ℕ → ℕ → List ℕ} {Lnew : List ℕ} {G Gnew : Finset ℕ}
    {m m' : ℕ → ℕ} {P : Prop} [Decidable P] {sc fc c : ℕ}
    (hcMax_lt : 1 + vbaCMax vp.frp.b < vbaPLocal vp.ell)
    (hfc : fc < vp.numCubbies) (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hsz : ∀ sc' < vbaNumSc vp, vp.G + nibblePref (arr sc') vp.G ≤ vp.frp.b / 2)
    (hfit : vp.G + nibblePref A' vp.G ≤ vp.frp.b / 2)
    (hcub : ∀ fc' < vp.numCubbies, VBACubbySpec vp L G m fc')
    (hdisjG : ∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
      ∀ lp₁ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc₁ c').toFinset),
      ∀ lp₂ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc₂ c').toFinset),
        vbaPageGOff vp m fc₁ lp₁ ≠ vbaPageGOff vp m fc₂ lp₂)
    (hcardG : #G = ∑ fc' ∈ Finset.range vp.numCubbies,
      ∑ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b), (L fc' c').length)
    (haux : ∀ fc' < vp.numCubbies, ∀ r < 2 * vbaPLocal vp.ell,
      ¬(fc' = fc ∧ r = 1 + c) → (P → fc' = fc → 0 < r ∧ r < vbaPLocal vp.ell) →
      vbaAux1 vp m' (fc' * (2 * vbaPLocal vp.ell) + r) =
        vbaAux1 vp m (fc' * (2 * vbaPLocal vp.ell) + r))
    (hprev_fc : P → ∀ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b), c' ≠ c → ∀ lp ∈ L fc c',
      vbaAux1 vp m' (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell =
        vbaAux1 vp m (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell)
    (hfwd' : VBAFwdSpec vp (Function.update arr sc A')
      (fun fc' c' => if P ∧ fc' = fc ∧ c' = c then Lnew else L fc' c') m')
    (hpoolG_keep : ¬P → PoolInv vp.maxPages G (m' (vp.frp.base + 16 + 2 * vp.instIdx))
      (m' (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx m'))
    (hpoolG_new : P → PoolInv vp.maxPages Gnew (m' (vp.frp.base + 16 + 2 * vp.instIdx))
      (m' (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx m'))
    (hpoolL_new : P → PoolInv (vbaPLocal vp.ell)
      (((Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc c').toFinset) \
        (L fc c).toFinset) ∪ Lnew.toFinset)
      (vbaAux1 vp m' (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp m' (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp m' (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) /
        vbaPLocal vp.ell))
    (hfresh : P → ∀ lp ∈ Lnew, lp ∉ L fc c →
      lp ∉ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc c').toFinset) ∧
      vbaPageGOff vp m' fc lp ∈ Gnew ∧ vbaPageGOff vp m' fc lp ∉ G ∧
      ∀ lp' ∈ Lnew, lp' ∉ L fc c →
        vbaPageGOff vp m' fc lp = vbaPageGOff vp m' fc lp' → lp = lp')
    (hpg_old : ∀ fc' < vp.numCubbies,
      ∀ lp ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (L fc' c').toFinset),
        vbaPageGOff vp m' fc' lp = vbaPageGOff vp m fc' lp)
    (hpg_keep : P → ∀ fc' < vp.numCubbies, ∀ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
      ∀ lp ∈ (if fc' = fc ∧ c' = c then Lnew else L fc' c'),
        vbaPageGOff vp m fc' lp ∈ G → vbaPageGOff vp m fc' lp ∈ Gnew)
    (hcls_new : VBACubbyClsSpec vp
      (fun fc' c' => if P ∧ fc' = fc ∧ c' = c then Lnew else L fc' c') m' fc c)
    (hown_other : ∀ fc' < vp.numCubbies, ∀ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
      ¬(fc' = fc ∧ c' = c) →
      ∀ k < vbaAux1 vp m (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell),
        let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c'
        let L' := fun fc'' c'' => if P ∧ fc'' = fc ∧ c'' = c then Lnew else L fc'' c''
        let own := vbaOwnerOf vp m' L' fc' ⟨c', k⟩
        own < vbaScPerCubby vp ∧
          vbaScDir vp m' (fc' * vbaScPerCubby vp + own) =
            c' + (L' fc' c').getD (k / cap) 0 * 2 ^ vp.ell + (k % cap) * 2 ^ (5 * vp.ell))
    (hcard_step : P →
      (#G + 1 = #Gnew ∧ (L fc c).length + 1 = Lnew.length) ∨
      (#Gnew + 1 = #G ∧ Lnew.length + 1 = (L fc c).length)) :
    VarBitArrayRep vp (Function.update arr sc A') m' ∧
      vbaActivePageCount vp m' = (if P then #Gnew else #G) ∧ vbaActivePageCount vp m = #G := by
  let L' := fun fc' c' => if P ∧ fc' = fc ∧ c' = c then Lnew else L fc' c'
  obtain ⟨hpool_eq, hdisj', hinG', hinj'⟩ :=
    vba_page_sets_step hc_in hcub hdisjG hfresh hpg_old hpg_keep
  have hcM := (mem_Icc.mp hc_in).2
  have hmeta {fc' lp} (hfc' : fc' < vp.numCubbies) (hlp : lp < vbaPLocal vp.ell)
      (hnp : ¬(P ∧ fc' = fc)) := haux fc' hfc' (vbaPLocal vp.ell + lp) (by omega)
    (fun ⟨_, h⟩ => by omega) fun hp hf => (hnp ⟨hp, hf⟩).elim
  have hcub' : ∀ fc' < vp.numCubbies, VBACubbySpec vp L' (if P then Gnew else G) m' fc' :=
    fun fc' hfc' => by
      obtain ⟨_, _, hpoolL, _, _, _, hcls⟩ := hcub fc' hfc'
      refine ⟨readPacked_lt _ _ _ _ _, fun _ _ => readPacked_lt _ _ _ _ _, ?_, hdisj' fc' hfc',
        hinG' fc' hfc', fun _ h1 _ h2 he => (hinj' fc' hfc' fc' hfc' _ h1 _ h2 he).2,
        fun c' hc' => ?_⟩
      · by_cases hpf : P ∧ fc' = fc
        · obtain ⟨hP, rfl⟩ := hpf
          rw [hpool_eq hP hfc]
          exact hpoolL_new hP
        · have hhdr : vbaAux1 vp m' (fc' * (2 * vbaPLocal vp.ell)) =
              vbaAux1 vp m (fc' * (2 * vbaPLocal vp.ell)) :=
            haux fc' hfc' 0 (by omega) (fun ⟨_, h⟩ => by omega) fun hp hf => (hpf ⟨hp, hf⟩).elim
          simp only [L', show ∀ c', ¬(P ∧ fc' = fc ∧ c' = c) from fun _ ⟨p, f, _⟩ => hpf ⟨p, f⟩,
            ↓reduceIte, hhdr]
          exact hpoolL.congr_next fun lp hlp _ => by
            rw [Nat.add_assoc (fc' * _), hmeta hfc' (hlp.trans_le hpoolL.bp_le) hpf]
      · by_cases hcc : fc' = fc ∧ c' = c
        · obtain ⟨rfl, rfl⟩ := hcc
          exact hcls_new
        · have hc'M := (mem_Icc.mp hc').2
          refine (hcls c' hc').congr_of_eq (ite_eq_right fun h => hcc h.2)
            (Nat.add_assoc (fc' * _) 1 c' ▸ haux fc' hfc' (1 + c') (by omega)
              (fun ⟨hf, hr⟩ => hcc ⟨hf, by omega⟩) fun _ _ => ⟨by omega, by omega⟩)
            (fun lp hlp => if hpf : P ∧ fc' = fc then
              match hpf with | ⟨hP, rfl⟩ => hprev_fc hP c' hc' (fun h => hcc ⟨rfl, h⟩) lp hlp
            else by
              rw [Nat.add_assoc (fc' * _), hmeta hfc'
                (hpoolL.mem_lt (mem_biUnion.mpr ⟨c', hc', List.mem_toFinset.mpr hlp⟩)) hpf])
            (hown_other fc' hfc' c' hc' hcc)
  have hcard' : #(if P then Gnew else G) = ∑ fc' ∈ range vp.numCubbies,
      ∑ c' ∈ Icc 1 (vbaCMax vp.frp.b), (L' fc' c').length := by
    split_ifs with hP
    · have hL : L' fc c = Lnew := ite_eq_left ⟨hP, rfl, rfl⟩
      rcases hcard_step hP with ⟨hg, hl⟩ | ⟨hg, hl⟩
      · exact hg.symm.trans ((congrArg (· + 1) hcardG).trans (vbaPageCountSum_add_one hfc hc_in
          (hL.symm ▸ hl) fun _ _ _ _ h => congrArg List.length (ite_eq_right fun p => h p.2).symm))
      · exact Nat.add_right_cancel (hg.trans (hcardG.trans (vbaPageCountSum_add_one hfc hc_in
          (show (L' fc c).length + 1 = _ from hL.symm ▸ hl)
          fun _ _ _ _ h => congrArg List.length (ite_eq_right fun p => h p.2)).symm))
    · simpa only [L', hP, false_and, ↓reduceIte] using hcardG
  exact ⟨⟨L', if P then Gnew else G, fun sc' hsc' => if he : sc' = sc then
      ((congrArg (Function.update arr sc A') he).trans (Function.update_self sc A' arr)).symm ▸ hfit
    else (Function.update_of_ne he A' arr).symm ▸ hsz sc' hsc', hfwd',
    if hP : P then ite_eq_left hP ▸ hpoolG_new hP else ite_eq_right hP ▸ hpoolG_keep hP, hcub',
    fun fc₁ h1 fc₂ h2 hne _ hl₁ _ hl₂ he => hne (hinj' fc₁ h1 fc₂ h2 _ hl₁ _ hl₂ he).1, hcard'⟩,
    (vbaActivePageCount_eq_cardGlob hcub' hcard').trans (apply_ite Finset.card P Gnew G),
    vbaActivePageCount_eq_cardGlob hcub hcardG⟩

private theorem vba_tail_owner {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ} {fc c : ℕ}
    (hcub : VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hcnt_pos : 0 < vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) :
    let raw := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c)
    let cnt := raw % 2 ^ (6 * vp.ell)
    let tail := raw / 2 ^ (6 * vp.ell)
    let sw := vbaSlabBits vp.ell c
    let cap := vbaPageBits vp.ell / sw
    let own := vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + vbaPageGOff vp mem fc tail)
      (((cnt - 1) % cap) * sw) sw / 2 ^ (40 * c)
    tail ∈ locPagesOf fc c ∧
      tail ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset) ∧
      vbaPageGOff vp mem fc tail ∈ activeGlob ∧
      own < vbaScPerCubby vp ∧
      vbaScDir vp mem (fc * vbaScPerCubby vp + own) =
        c + tail * 2 ^ vp.ell + ((cnt - 1) % cap) * 2 ^ (5 * vp.ell) := by
  obtain ⟨_, hlast, hmem, hact, htg⟩ := vba_tail_page_mem hcub hc_in hcnt_pos
  obtain ⟨_, _, _, _, _, _, hcls⟩ := hcub
  obtain ⟨hcap, _, _, _, _, hlen, _, _, hown_c⟩ := hcls c hc_in
  have hown := hown_c _ (Nat.sub_lt hcnt_pos Nat.one_pos)
  dsimp only at hown
  rw [(pred_div_eq_ceil_div_sub_one hcnt_pos hcap).2, ← hlen, hlast] at hown
  exact ⟨hmem, hact, htg, hown.1, hown.2⟩

/-! ## Section 2: `vbaFinishRemoveClassGenProg` Contract -/

private theorem vbaFinishRemove_free_post {vp : VBAParams} {s s₁ s₂ : Memory.State}
    {fc c cntNew tailLoc tailGOff : ℕ} {activeLoc activeGlob : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hfc : fc < vp.numCubbies)
    (hcM : c ≤ vbaCMax vp.frp.b) (htg_act : tailGOff ∈ activeGlob)
    (hpoolG : PoolInv vp.maxPages activeGlob
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s.mem))
    (hpoolL₁ : PoolInv (vbaPLocal vp.ell) (activeLoc.erase tailLoc)
      (vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) /
        vbaPLocal vp.ell))
    (hprev₁ : ∀ lp < vbaPLocal vp.ell,
      vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell =
        vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell)
    (hcls₁ : vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) =
      if cntNew = 0 then 0 else cntNew +
        (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + tailLoc) %
          vbaPLocal vp.ell) * 2 ^ (6 * vp.ell))
    (hv₁ : VBAOtherViewsEq vp s₁.mem s.mem
      (fun idx => idx ≠ fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + tailLoc ∧
        idx ≠ fc * (2 * vbaPLocal vp.ell) ∧ idx ≠ fc * (2 * vbaPLocal vp.ell) + 1 + c)
      (fun _ => True) (fun _ _ _ => True))
    (hs₂ : s₂.mem = Function.update
      (writeBitSlice (vp.frp.base + vp.offMeta)
        (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + tailGOff) 0)
        (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + tailGOff) 0)
        (vbaPtrBits vp) vp.frp.w s₁.mem (s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx)))
      (vp.frp.base + 16 + 2 * vp.instIdx) (tailGOff + 1)) :
    let pL := vbaPLocal vp.ell
    let hdrIdx := fc * (2 * pL)
    let clsIdx := hdrIdx + 1 + c
    let metaIdx := hdrIdx + pL + tailLoc
    (∀ lp < pL, vbaAux1 vp s₂.mem (hdrIdx + pL + lp) % pL =
        vbaAux1 vp s.mem (hdrIdx + pL + lp) % pL) ∧
      vbaAux1 vp s₂.mem clsIdx = (if cntNew = 0 then 0 else cntNew +
        (vbaAux1 vp s.mem metaIdx % pL) * 2 ^ (6 * vp.ell)) ∧
      PoolInv pL (activeLoc.erase tailLoc) (vbaAux1 vp s₂.mem hdrIdx % 2 ^ (5 * vp.ell))
        (vbaAux1 vp s₂.mem hdrIdx / 2 ^ (5 * vp.ell))
        (fun lp => vbaAux1 vp s₂.mem (hdrIdx + pL + lp) / pL) ∧
      PoolInv vp.maxPages (activeGlob.erase tailGOff)
        (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx))
        (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s₂.mem) ∧
      (∀ idx < vp.numCubbies * (2 * pL), idx ≠ metaIdx → idx ≠ hdrIdx → idx ≠ clsIdx →
        vbaAux1 vp s₂.mem idx = vbaAux1 vp s.mem idx) ∧
      (∀ sc < vbaNumSc vp, vbaScDir vp s₂.mem sc = vbaScDir vp s.mem sc) ∧
      (∀ fc' < vp.numCubbies, ∀ lp < pL,
        vbaPageGOff vp s₂.mem fc' lp = vbaPageGOff vp s.mem fc' lp) ∧
      (∀ g < vp.maxPages, g ≠ tailGOff → ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
        vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g) bOff len =
          vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g) bOff len) := by
  intro pL hdrIdx clsIdx metaIdx
  obtain ⟨_, _, hptr_pg⟩ := vbaEnv_arith hctx.env
  have hptr0 : 0 + vbaPtrBits vp ≤ vbaPageBits vp.ell := Nat.zero_add _ ▸ hptr_pg
  have hr_aux : ∀ {r N k idx}, r ≤ 2 → idx < N → packedWords N k vp.frp.w ≤ vp.regWords →
      readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w s₂.mem idx =
        readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w s₁.mem idx :=
    fun hr hidx hpw => hs₂ ▸ (Nat.add_zero (vp.frp.base + 16 + 2 * vp.instIdx) ▸
      vba_readPacked_of_write_hdr hctx.env hctx.disj (off := 0) (by decide) _).trans
      (vba_readPacked_of_write_slice hctx.env.w_pos hctx.disj (hpoolG.mem_lt htg_act)
        (Nat.zero_le _) hr hidx hpw s₁.mem)
  have hsl_hdr := fun g bOff len => hs₂ ▸ Nat.add_zero (vp.frp.base + 16 + 2 * vp.instIdx) ▸
    vba_readSlice_of_write_hdr hctx.env hctx.disj (off := 0) (gOff := g) (bitOff := bOff)
      (len := len) (val := tailGOff + 1) (by decide) (writeBitSlice (vp.frp.base + vp.offMeta)
        (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + tailGOff) 0)
        (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + tailGOff) 0)
        (vbaPtrBits vp) vp.frp.w s₁.mem (s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx)))
  have hsl_eq : ∀ g < vp.maxPages, g ≠ tailGOff → ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
      vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g) bOff len =
        vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g) bOff len :=
    fun g hg hne bOff len hb => ((hsl_hdr g bOff len).trans
      (vba_readSlice_of_write_slice_disjoint hctx.env.w_pos (Or.inl hne) hb hptr0 s₁.mem)).trans
      (hv₁.pageSlice g hg bOff len hb trivial)
  have haux1_2 : ∀ idx < vp.numCubbies * (2 * pL), vbaAux1 vp s₂.mem idx = vbaAux1 vp s₁.mem idx :=
    fun _ hidx => by
      simpa only [vbaAux1, Nat.one_mul] using hr_aux (r := 1) (by decide) hidx hctx.env.aux1_le_reg
  have hh0_1 : s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx) =
      s.mem (vp.frp.base + 16 + 2 * vp.instIdx) := Nat.add_zero _ ▸ hv₁.hdr 0 (by decide)
  have hh1_2 : s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1) =
      s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1) := by
    rw [hs₂, Function.update_of_ne (Nat.succ_ne_self _),
      vba_hdr_of_write_slice hctx.env hctx.disj (off := 1) (by decide) s₁.mem]
    exact hv₁.hdr 1 (by decide)
  refine ⟨fun lp hlp => (haux1_2 _ (vbaAux1_meta_idx_lt hfc hlp)).symm ▸ hprev₁ lp hlp,
    (haux1_2 _ (vbaAux1_cls_idx_lt hctx.env.ell_ge hctx.env.b_le_pow_div hfc hcM)).trans hcls₁,
    ?_, ?_, fun idx hidx h1 h2 h3 => (haux1_2 idx hidx).trans (hv₁.aux1 idx hidx ⟨h1, h2, h3⟩),
    fun sc hsc => (show vbaScDir vp s₂.mem sc = vbaScDir vp s₁.mem sc by
      simpa only [vbaScDir, Nat.zero_mul, Nat.add_zero] using
        hr_aux (r := 0) (by decide) hsc hctx.env.dir_le_reg).trans (hv₁.scDir sc hsc trivial),
    fun fc' hfc' lp hlp => (hr_aux (r := 2) (by decide) (by stride_omega)
      hctx.env.pgoff_le_reg).trans (hv₁.pageGOff fc' hfc' lp hlp), hsl_eq⟩
  · rw [haux1_2 _ (Nat.mul_lt_mul_of_pos_right hfc (Nat.mul_pos Nat.two_pos (Nat.two_pow_pos _)))]
    exact hpoolL₁.congr_next fun lp hlp _ => by
      rw [haux1_2 _ (vbaAux1_meta_idx_lt hfc (hlp.trans_le hpoolL₁.bp_le))]
  · rw [hh1_2, show s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx) = tailGOff + 1 by
      rw [hs₂, Function.update_self]]
    refine (hpoolG.free htg_act).2.congr_next fun g hg _ => ?_
    by_cases hgg : g = tailGOff
    · subst hgg
      have hhd_lt : s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx) < 2 ^ vbaPtrBits vp :=
        hh0_1 ▸ (hpoolG.freeHead_le.trans_lt (Nat.lt_succ_of_le hpoolG.bp_le)).trans
          hctx.env.maxPages_succ_lt
      rw [Function.update_self, ← hh0_1]
      exact ((hsl_hdr g 0 (vbaPtrBits vp)).trans
        (readBitSlice_writeBitSlice_self _ _ _ _ _ _ hhd_lt)).symm
    · rw [Function.update_of_ne hgg]
      exact (hsl_eq g (hg.trans_le hpoolG.bp_le) hgg 0 (vbaPtrBits vp) hptr0).symm

/-- `Memory.FramedTriple` specification for `vbaFinishRemoveClassGenProg`: updates class `c`'s
counter/tail descriptor when a slab remains on the current tail page, or recycles `tailLoc` locally
and `tailGOff` globally when the tail page becomes empty, with `memoryCost ≤ 22` over
`vbaOwnedWords vp`. -/
public theorem vbaFinishRemoveClassGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {fc c cntNew tailLoc tailGOff : ℕ} {activeLoc activeGlob : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hfc : fc < vp.numCubbies) (hc1 : 1 ≤ c) (hcM : c ≤ vbaCMax vp.frp.b)
    (hcntNew : cntNew < 2 ^ (6 * vp.ell)) (htl_act : tailLoc ∈ activeLoc)
    (htg_act : tailGOff ∈ activeGlob)
    (hpoolL : PoolInv (vbaPLocal vp.ell) activeLoc
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) /
        vbaPLocal vp.ell))
    (hpoolG : PoolInv vp.maxPages activeGlob
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s.mem)) :
    let pL := vbaPLocal vp.ell
    let hdrIdx := fc * (2 * pL)
    let clsIdx := hdrIdx + 1 + c
    let metaIdx := hdrIdx + pL + tailLoc
    let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
    let prevTail := vbaAux1 vp s.mem metaIdx % pL
    Memory.FramedTriple vp.frp.w s
      (vbaFinishRemoveClassGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, fc, c, cntNew, tailLoc, tailGOff⟩)
      22 (vbaOwnedWords vp)
      fun _ s' =>
        Memory.WellFormed vp.frp.w s' ∧
        VBAModifiesOnly vp s s' ∧
        (∀ lp < pL, vbaAux1 vp s'.mem (hdrIdx + pL + lp) % pL =
          vbaAux1 vp s.mem (hdrIdx + pL + lp) % pL) ∧
        (cntNew % cap ≠ 0 →
          vbaAux1 vp s'.mem clsIdx = cntNew + tailLoc * 2 ^ (6 * vp.ell) ∧
          VBAOtherViewsEq vp s'.mem s.mem (· ≠ clsIdx) (fun _ => True) (fun _ _ _ => True)) ∧
        (cntNew % cap = 0 →
          vbaAux1 vp s'.mem clsIdx =
            (if cntNew = 0 then 0 else cntNew + prevTail * 2 ^ (6 * vp.ell)) ∧
          PoolInv pL (activeLoc.erase tailLoc) (vbaAux1 vp s'.mem hdrIdx % 2 ^ (5 * vp.ell))
            (vbaAux1 vp s'.mem hdrIdx / 2 ^ (5 * vp.ell))
            (fun lp => vbaAux1 vp s'.mem (hdrIdx + pL + lp) / pL) ∧
          PoolInv vp.maxPages (activeGlob.erase tailGOff)
            (s'.mem (vp.frp.base + 16 + 2 * vp.instIdx))
            (s'.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
            (vbaGlobNext vp.toQuotaCtx s'.mem) ∧
          (∀ idx < vp.numCubbies * (2 * pL), idx ≠ metaIdx → idx ≠ hdrIdx → idx ≠ clsIdx →
            vbaAux1 vp s'.mem idx = vbaAux1 vp s.mem idx) ∧
          (∀ sc < vbaNumSc vp, vbaScDir vp s'.mem sc = vbaScDir vp s.mem sc) ∧
          (∀ fc' < vp.numCubbies, ∀ lp < pL,
            vbaPageGOff vp s'.mem fc' lp = vbaPageGOff vp s.mem fc' lp) ∧
          (∀ g < vp.maxPages, g ≠ tailGOff → ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
            vbaReadPageSlice vp s'.mem (vp.instIdx * vp.maxPages + g) bOff len =
              vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g) bOff len)) := by
  intro pL hdrIdx clsIdx metaIdx cap prevTail
  obtain ⟨_, _, hcap_pos⟩ := vbaSlabBits_le_pageBits hctx.env hcM
  have htl_lt := hpoolL.mem_lt htl_act
  have htg_lt := hpoolG.mem_lt htg_act
  rw [vbaFinishRemoveClassGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, (vbaEnv_arith hctx.env).1, hfc, hc1,
    show c ≤ vp.frp.b / 16 + 1 from hcM,
    show 0 < 2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell) from hcap_pos,
    hcntNew, show tailLoc < 2 ^ (4 * vp.ell) from htl_lt, and_self, ↓reduceIte]
  by_cases hmod0 : cntNew % cap = 0
  · simp only [show cntNew % (2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell)) = 0 from hmod0,
      htg_lt, ↓reduceIte]
    refine ((vbaRecycleTailLocalGenProg_framedTriple hctx hwf hfc hcM hcntNew htl_act
      hpoolL).wellFormed hwf).call subset_rfl (c₂ := 6)
      fun _ s₁ ⟨⟨hmod₁, hpoolL₁, hprev₁, hcls₁, hv₁⟩, hwf₁⟩ _ => ?_
    refine ((vbaFreeGlobalPageGenProg_framedTriple (hctx.of_mod hmod₁) hwf₁ htg_lt).wellFormed
      hwf₁).mono le_rfl fun _ _ ⟨⟨hmod₂, hs₂⟩, hwf₂⟩ => ?_
    obtain ⟨hp, hrest⟩ := vbaFinishRemove_free_post hctx hfc hcM htg_act hpoolG
      hpoolL₁ hprev₁ hcls₁ hv₁ hs₂
    exact ⟨hwf₂, hmod₁.trans hmod₂, hp, fun hne => (hne hmod0).elim, fun _ => hrest⟩
  · simp only [show ¬(cntNew % (2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell)) = 0) from hmod0,
      ↓reduceIte, Nat.shiftLeft_eq]
    have hcls_lt := vbaAux1_cls_idx_lt hctx.env.ell_ge hctx.env.b_le_pow_div hfc hcM
    have hc_lt_pL : 1 + c < pL := vbaOneAddC_lt_pL hctx.env hcM
    obtain ⟨hmod, hwf', hft⟩ :=
      ft_writeAux1 hctx hwf (idx := clsIdx) hcls_lt (val := cntNew + tailLoc * 2 ^ (6 * vp.ell))
    exact hft.mono (by decide) fun _ _ ⟨_, hs'⟩ => hs' ▸ ⟨hwf', hmod,
      fun lp _ => congrArg (· % pL) (readPacked_writePacked_of_ne hctx.env.w_pos s.mem
        (show hdrIdx + pL + lp ≠ hdrIdx + 1 + c by omega) _),
      fun _ => ⟨readPacked_writePacked_self _ _ _ _ _ (vbaCls_pack_lt hcntNew htl_lt),
        vba_aux1_write_frame hctx hcls_lt⟩, fun h0 => (hmod0 h0).elim⟩

/-! ## Section 3: `VarBitArrayRep` Preservation Helpers -/

private abbrev rmFc (vp : VBAParams) (sc : ℕ) : ℕ := sc / vbaScPerCubby vp
private abbrev rmLocSc (vp : VBAParams) (sc : ℕ) : ℕ := sc % vbaScPerCubby vp
private abbrev rmC (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ := vbaScDir vp mem sc % 2 ^ vp.ell
private abbrev rmLocP0 (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  (vbaScDir vp mem sc / 2 ^ vp.ell) % vbaPLocal vp.ell
private abbrev rmSl0 (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  (vbaScDir vp mem sc / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell
private abbrev rmCap (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaPageBits vp.ell / vbaSlabBits vp.ell (rmC vp mem sc)
private abbrev rmCnt (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaAux1 vp mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + rmC vp mem sc) % 2 ^ (6 * vp.ell)
private abbrev rmTailLoc (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaAux1 vp mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + rmC vp mem sc) / 2 ^ (6 * vp.ell)
private abbrev rmTailGOff (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaPageGOff vp mem (rmFc vp sc) (rmTailLoc vp mem sc)
private abbrev rmTailSlab (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + rmTailGOff vp mem sc)
    (((rmCnt vp mem sc - 1) % rmCap vp mem sc) * vbaSlabBits vp.ell (rmC vp mem sc))
    (vbaSlabBits vp.ell (rmC vp mem sc))
private abbrev rmTailOwn (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  rmTailSlab vp mem sc / 2 ^ (40 * rmC vp mem sc)
private abbrev rmPoolL (vp : VBAParams) (locPagesOf : ℕ → ℕ → List ℕ) (fc : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset)
private abbrev rmLocPagesOf' (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ)
    (locPagesOf : ℕ → ℕ → List ℕ) (fc' c' : ℕ) : List ℕ :=
  if (rmCnt vp mem sc - 1) % rmCap vp mem sc = 0 ∧ fc' = rmFc vp sc ∧ c' = rmC vp mem sc then
    (locPagesOf (rmFc vp sc) (rmC vp mem sc)).dropLast
  else locPagesOf fc' c'

private structure RemoveStep (vp : VBAParams) (arr : ℕ → MiniArray ℕ vp.G)
    (s s₂ s₃ : Memory.State) (locPagesOf : ℕ → ℕ → List ℕ) (activeGlob : Finset ℕ)
    (sc k₀ : ℕ) : Prop where
  env : VBAEnv vp.frp.w vp
  hsc : sc < vbaNumSc vp
  hsz : ∀ sc' < vbaNumSc vp, vp.G + nibblePref (arr sc') vp.G ≤ vp.frp.b / 2
  hfwd : VBAFwdSpec vp arr locPagesOf s.mem
  hpoolG : PoolInv vp.maxPages activeGlob
    (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
    (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s.mem)
  hpoolG₂ : PoolInv vp.maxPages activeGlob
    (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx))
    (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s₂.mem)
  hcub : ∀ fc' < vp.numCubbies, VBACubbySpec vp locPagesOf activeGlob s.mem fc'
  hdisjG : ∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
    ∀ lp₁ ∈ rmPoolL vp locPagesOf fc₁, ∀ lp₂ ∈ rmPoolL vp locPagesOf fc₂,
      vbaPageGOff vp s.mem fc₁ lp₁ ≠ vbaPageGOff vp s.mem fc₂ lp₂
  hcardG : #activeGlob = ∑ fc' ∈ Finset.range vp.numCubbies,
    ∑ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b), (locPagesOf fc' c').length
  hc1 : 1 ≤ rmC vp s.mem sc
  hcM : rmC vp s.mem sc ≤ vbaCMax vp.frp.b
  hk0_lt : k₀ < rmCnt vp s.mem sc
  hlp0_eq : rmLocP0 vp s.mem sc =
    (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).getD (k₀ / rmCap vp s.mem sc) 0
  hsl0_eq : rmSl0 vp s.mem sc = k₀ % rmCap vp s.mem sc
  hhOld_pack : vbaScDir vp s.mem sc = rmC vp s.mem sc +
    rmLocP0 vp s.mem sc * 2 ^ vp.ell + rmSl0 vp s.mem sc * 2 ^ (5 * vp.ell)
  hown_k0 : vbaReadPageSlice vp s.mem
      (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem (rmFc vp sc) (rmLocP0 vp s.mem sc))
      (rmSl0 vp s.mem sc * vbaSlabBits vp.ell (rmC vp s.mem sc))
      (vbaSlabBits vp.ell (rmC vp s.mem sc)) / 2 ^ (40 * rmC vp s.mem sc) = rmLocSc vp sc
  hsw_clr : vbaScDir vp s₂.mem sc = 0
  hsw_swap :
    let slabW := vbaSlabBits vp.ell (rmC vp s.mem sc)
    rmTailOwn vp s.mem sc ≠ rmLocSc vp sc →
      vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages +
          vbaPageGOff vp s.mem (rmFc vp sc) (rmLocP0 vp s.mem sc))
        (rmSl0 vp s.mem sc * slabW) slabW = rmTailSlab vp s.mem sc ∧
      vbaScDir vp s₂.mem (rmFc vp sc * vbaScPerCubby vp + rmTailOwn vp s.mem sc) =
        vbaScDir vp s.mem sc
  hsw_views :
    let slabW := vbaSlabBits vp.ell (rmC vp s.mem sc)
    VBAOtherViewsEq vp s₂.mem s.mem (fun _ => True)
      (fun sc' => sc' ≠ sc ∧ (rmTailOwn vp s.mem sc ≠ rmLocSc vp sc →
        sc' ≠ rmFc vp sc * vbaScPerCubby vp + rmTailOwn vp s.mem sc))
      (fun g' bOff len => rmTailOwn vp s.mem sc ≠ rmLocSc vp sc →
        g' ≠ vbaPageGOff vp s.mem (rmFc vp sc) (rmLocP0 vp s.mem sc) ∨
        bOff + len ≤ rmSl0 vp s.mem sc * slabW ∨ rmSl0 vp s.mem sc * slabW + slabW ≤ bOff)
  hfin_prev : ∀ lp < vbaPLocal vp.ell,
    vbaAux1 vp s₃.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell =
      vbaAux1 vp s₂.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell
  hfin_keep :
    let clsIdx := rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + rmC vp s.mem sc
    (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc ≠ 0 →
      vbaAux1 vp s₃.mem clsIdx =
        (rmCnt vp s.mem sc - 1) + rmTailLoc vp s.mem sc * 2 ^ (6 * vp.ell) ∧
      VBAOtherViewsEq vp s₃.mem s₂.mem (· ≠ clsIdx) (fun _ => True) (fun _ _ _ => True)
  hfin_free :
    let pL := vbaPLocal vp.ell
    let hdrIdx := rmFc vp sc * (2 * pL)
    let clsIdx := hdrIdx + 1 + rmC vp s.mem sc
    let cntNew := rmCnt vp s.mem sc - 1
    cntNew % rmCap vp s.mem sc = 0 →
      vbaAux1 vp s₃.mem clsIdx =
        (if cntNew = 0 then 0 else cntNew + (vbaAux1 vp s₂.mem
          (hdrIdx + pL + rmTailLoc vp s.mem sc) % pL) * 2 ^ (6 * vp.ell)) ∧
      PoolInv pL (rmPoolL vp locPagesOf (rmFc vp sc) |>.erase (rmTailLoc vp s.mem sc))
        (vbaAux1 vp s₃.mem hdrIdx % 2 ^ (5 * vp.ell))
        (vbaAux1 vp s₃.mem hdrIdx / 2 ^ (5 * vp.ell))
        (fun lp => vbaAux1 vp s₃.mem (hdrIdx + pL + lp) / pL) ∧
      PoolInv vp.maxPages (activeGlob.erase (rmTailGOff vp s.mem sc))
        (s₃.mem (vp.frp.base + 16 + 2 * vp.instIdx))
        (s₃.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s₃.mem) ∧
      (∀ idx < vp.numCubbies * (2 * pL), idx ≠ hdrIdx + pL + rmTailLoc vp s.mem sc →
        idx ≠ hdrIdx → idx ≠ clsIdx → vbaAux1 vp s₃.mem idx = vbaAux1 vp s₂.mem idx) ∧
      (∀ sc' < vbaNumSc vp, vbaScDir vp s₃.mem sc' = vbaScDir vp s₂.mem sc') ∧
      (∀ fc' < vp.numCubbies, ∀ lp < pL,
        vbaPageGOff vp s₃.mem fc' lp = vbaPageGOff vp s₂.mem fc' lp) ∧
      (∀ g < vp.maxPages, g ≠ rmTailGOff vp s.mem sc → ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
        vbaReadPageSlice vp s₃.mem (vp.instIdx * vp.maxPages + g) bOff len =
          vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g) bOff len)

namespace RemoveStep

section
variable {vp : VBAParams} {arr : ℕ → MiniArray ℕ vp.G}
  {s s₂ s₃ : Memory.State} {locPagesOf : ℕ → ℕ → List ℕ} {activeGlob : Finset ℕ}
  {sc k₀ : ℕ} (R : RemoveStep vp arr s s₂ s₃ locPagesOf activeGlob sc k₀)
include R

private theorem fc_lt : rmFc vp sc < vp.numCubbies :=
  (Nat.div_lt_iff_lt_mul R.env.scPerCubby_pos).mpr R.hsc

private theorem c_in : rmC vp s.mem sc ∈ Finset.Icc 1 (vbaCMax vp.frp.b) :=
  Finset.mem_Icc.mpr ⟨R.hc1, R.hcM⟩

private theorem loc_lt {fc' c' lp : ℕ} (hfc' : fc' < vp.numCubbies)
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) (hlp : lp ∈ locPagesOf fc' c') :
    lp < vbaPLocal vp.ell :=
  let ⟨_, _, hpoolL, _⟩ := R.hcub fc' hfc'
  hpoolL.mem_lt (Finset.mem_biUnion.mpr ⟨c', hc', List.mem_toFinset.mpr hlp⟩)

private theorem cls_bounds :
    0 < (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).length ∧
      (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).getD
        ((locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).length - 1) 0 = rmTailLoc vp s.mem sc ∧
      (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).getD
        ((rmCnt vp s.mem sc - 1) / rmCap vp s.mem sc) 0 = rmTailLoc vp s.mem sc := by
  have hcnt_pos := Nat.zero_lt_of_lt R.hk0_lt
  obtain ⟨hlen_pos, hlast, _⟩ := vba_tail_page_mem (R.hcub _ R.fc_lt) R.c_in hcnt_pos
  obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub _ R.fc_lt
  obtain ⟨hcap, _, _, _, _, hlen, _⟩ := hcls _ R.c_in
  exact ⟨hlen_pos, hlast, by rwa [(pred_div_eq_ceil_div_sub_one hcnt_pos hcap).2, ← hlen]⟩

private theorem tail_mem :
    rmTailLoc vp s.mem sc ∈ locPagesOf (rmFc vp sc) (rmC vp s.mem sc) ∧
      rmTailLoc vp s.mem sc ∈ rmPoolL vp locPagesOf (rmFc vp sc) ∧
      rmTailGOff vp s.mem sc ∈ activeGlob ∧
      rmTailOwn vp s.mem sc < vbaScPerCubby vp ∧
      vbaScDir vp s.mem (rmFc vp sc * vbaScPerCubby vp + rmTailOwn vp s.mem sc) =
        rmC vp s.mem sc + rmTailLoc vp s.mem sc * 2 ^ vp.ell +
          ((rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc) * 2 ^ (5 * vp.ell) :=
  vba_tail_owner (R.hcub _ R.fc_lt) R.c_in (Nat.zero_lt_of_lt R.hk0_lt)

private theorem owner_k0_eq :
    vbaOwnerOf vp s.mem locPagesOf (rmFc vp sc) ⟨rmC vp s.mem sc, k₀⟩ = rmLocSc vp sc := by
  dsimp only [vbaOwnerOf]
  rw [← R.hlp0_eq, ← R.hsl0_eq]
  exact R.hown_k0

private theorem owner_tail_eq :
    vbaOwnerOf vp s.mem locPagesOf (rmFc vp sc) ⟨rmC vp s.mem sc, rmCnt vp s.mem sc - 1⟩ =
      rmTailOwn vp s.mem sc := by
  obtain ⟨_, _, hpred⟩ := R.cls_bounds
  dsimp only [vbaOwnerOf]
  rw [hpred]

private theorem pageGOff_eq (fc' : ℕ) (hfc' : fc' < vp.numCubbies) (lp : ℕ)
    (hlp : lp ∈ rmPoolL vp locPagesOf fc') :
    vbaPageGOff vp s₃.mem fc' lp = vbaPageGOff vp s.mem fc' lp := by
  obtain ⟨_, _, hp, _⟩ := R.hcub fc' hfc'
  have hlt := hp.mem_lt hlp
  refine Eq.trans ?_ (R.hsw_views.pageGOff fc' hfc' lp hlt)
  by_cases hm : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · obtain ⟨_, _, _, _, _, hpg, _⟩ := R.hfin_free hm
    exact hpg fc' hfc' lp hlt
  · exact (R.hfin_keep hm).2.pageGOff fc' hfc' lp hlt

private theorem scDir_s3 {sc' : ℕ} (hsc' : sc' < vbaNumSc vp) :
    vbaScDir vp s₃.mem sc' = vbaScDir vp s₂.mem sc' := by
  by_cases hm : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · obtain ⟨_, _, _, _, hsd, _⟩ := R.hfin_free hm
    exact hsd sc' hsc'
  · exact (R.hfin_keep hm).2.scDir sc' hsc' trivial

private theorem aux1_eq (fc' : ℕ) (hfc' : fc' < vp.numCubbies) (r : ℕ)
    (hr : r < 2 * vbaPLocal vp.ell) (hne_c : ¬(fc' = rmFc vp sc ∧ r = 1 + rmC vp s.mem sc))
    (hne_p : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0 → fc' = rmFc vp sc →
      0 < r ∧ r < vbaPLocal vp.ell) :
    vbaAux1 vp s₃.mem (fc' * (2 * vbaPLocal vp.ell) + r) =
      vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + r) := by
  have hc_lt := vbaOneAddC_lt_pL R.env R.hcM
  refine vba_aux1_eq_of_step (lp₀ := rmTailLoc vp s.mem sc) (by omega)
    (fun _ => vbaAux1_tail_lt) (fun idx hidx hnc hnp =>
      Eq.trans ?_ (R.hsw_views.aux1 idx hidx trivial)) hfc' hr hne_c
    fun hm hf =>
      ⟨Nat.ne_of_gt (hne_p hm hf).1, Nat.ne_of_lt ((hne_p hm hf).2.trans_le (Nat.le_add_right _ _))⟩
  by_cases hm : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · obtain ⟨_, _, _, haux, _⟩ := R.hfin_free hm
    exact haux idx hidx (hnp hm).2 (hnp hm).1 hnc
  · exact (R.hfin_keep hm).2.aux1 idx hidx hnc

omit R in
private theorem cntNew_lt (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) :
    rmCnt vp mem sc - 1 < 2 ^ (6 * vp.ell) :=
  (Nat.sub_le _ 1).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

private theorem aux1_cls_fc :
    let pL := vbaPLocal vp.ell
    let cntNew := rmCnt vp s.mem sc - 1
    let tail' := if cntNew % rmCap vp s.mem sc = 0 then
      vbaAux1 vp s₂.mem (rmFc vp sc * (2 * pL) + pL + rmTailLoc vp s.mem sc) % pL
      else rmTailLoc vp s.mem sc
    vbaAux1 vp s₃.mem (rmFc vp sc * (2 * pL) + 1 + rmC vp s.mem sc) =
        (if cntNew = 0 then 0 else cntNew + tail' * 2 ^ (6 * vp.ell)) ∧
      vbaAux1 vp s₃.mem (rmFc vp sc * (2 * pL) + 1 + rmC vp s.mem sc) %
        2 ^ (6 * vp.ell) = cntNew := by
  intro pL cntNew tail'
  have hraw : vbaAux1 vp s₃.mem (rmFc vp sc * (2 * pL) + 1 + rmC vp s.mem sc) =
      if cntNew = 0 then 0 else cntNew + tail' * 2 ^ (6 * vp.ell) := by
    dsimp only [tail']
    by_cases hm : cntNew % rmCap vp s.mem sc = 0
    · rw [ite_eq_left hm, (R.hfin_free hm).1]
    · rw [ite_eq_right hm,
        ite_eq_right fun hz : cntNew = 0 => hm ((congrArg (· % _) hz).trans (Nat.zero_mod _)),
        (R.hfin_keep hm).1]
  refine ⟨hraw, ?_⟩
  rw [hraw]
  split_ifs with hz
  · exact (Nat.zero_mod _).trans hz.symm
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (cntNew_lt vp s.mem sc)]

private theorem rm_len_fc_c :
    (rmLocPagesOf' vp s.mem sc locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).length =
      (rmCnt vp s.mem sc - 1 + rmCap vp s.mem sc - 1) / rmCap vp s.mem sc := by
  obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub _ R.fc_lt
  obtain ⟨hcap, _, _, _, _, hlen, _⟩ := hcls _ R.c_in
  obtain ⟨hge, hpd⟩ := pred_div_eq_ceil_div_sub_one (Nat.zero_lt_of_lt R.hk0_lt) hcap
  have h1 := Nat.add_sub_one_div_eq_ite (a := rmCnt vp s.mem sc - 1) hcap
  dsimp only [rmLocPagesOf', rmCnt, rmCap] at h1 hge hpd ⊢
  by_cases hm : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · rw [ite_eq_left ⟨hm, rfl, rfl⟩, List.length_dropLast, hlen, ← hpd, h1,
      ite_eq_right (Nat.not_lt.mpr hm.le)]
    rfl
  · rw [ite_eq_right (fun h => hm h.1), hlen, h1, ite_eq_left (Nat.pos_of_ne_zero hm), hpd,
      Nat.sub_add_cancel hge]

private theorem prevLoc3_eq {lp : ℕ} (hlp : lp < vbaPLocal vp.ell) :
    vbaAux1 vp s₃.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell =
      vbaAux1 vp s.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell :=
  (R.hfin_prev lp hlp).trans (congrArg (· % vbaPLocal vp.ell)
    (R.hsw_views.aux1 _ (vbaAux1_meta_idx_lt R.fc_lt hlp) trivial))

private theorem rm_poolL_erase :
    (rmPoolL vp locPagesOf (rmFc vp sc) \ (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).toFinset) ∪
        (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).dropLast.toFinset =
      (rmPoolL vp locPagesOf (rmFc vp sc)).erase (rmTailLoc vp s.mem sc) := by
  obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub _ R.fc_lt
  obtain ⟨_, _, _, _, hnd, _⟩ := hcls _ R.c_in
  obtain ⟨hlen_pos, hlast, _⟩ := R.cls_bounds
  have hsub : ∀ x ∈ locPagesOf (rmFc vp sc) (rmC vp s.mem sc),
      x ∈ rmPoolL vp locPagesOf (rmFc vp sc) :=
    fun _ hx => mem_biUnion.mpr ⟨_, R.c_in, List.mem_toFinset.mpr hx⟩
  have htl := R.tail_mem.1
  ext x
  simp only [mem_union, mem_sdiff, mem_erase, List.mem_toFinset,
    mem_dropLast_iff_of_nodup hnd (List.ne_nil_of_length_pos hlen_pos), hlast]
  grind only

private theorem rm_pg_ne_tail {fc' c' lp : ℕ} (hfc' : fc' < vp.numCubbies)
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hlp : lp ∈ if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then
      (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).dropLast else locPagesOf fc' c') :
    vbaPageGOff vp s.mem fc' lp ≠ rmTailGOff vp s.mem sc := by
  intro he
  have hmem : lp ∈ locPagesOf fc' c' := by
    split_ifs at hlp with hc
    · obtain ⟨rfl, rfl⟩ := hc
      exact List.dropLast_subset _ hlp
    · exact hlp
  obtain ⟨rfl, rfl, rfl⟩ := vba_pageGOff_inj_cls R.hcub R.hdisjG hfc' R.fc_lt hc' R.c_in
    hmem R.tail_mem.1 he
  rw [ite_eq_left (And.intro rfl rfl), ← List.mem_toFinset] at hlp
  exact (mem_erase.mp (R.rm_poolL_erase.subset (mem_union_right _ hlp))).1 rfl

private theorem slab_keep_s3 {fc' c' k : ℕ}
    (hfc' : fc' < vp.numCubbies) (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then rmCnt vp s.mem sc - 1
      else vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) :
    let sw := vbaSlabBits vp.ell c'
    let cap := vbaPageBits vp.ell / sw
    let lp := (locPagesOf fc' c').getD (k / cap) 0
    let g := vbaPageGOff vp s.mem fc' lp
    k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell) ∧
      k / cap < (locPagesOf fc' c').length ∧ g < vp.maxPages ∧
      (k % cap) * sw + sw ≤ vbaPageBits vp.ell ∧
      (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').getD (k / cap) 0 = lp ∧
      vbaPageGOff vp s₃.mem fc' lp = g ∧
      vbaReadPageSlice vp s₃.mem (vp.instIdx * vp.maxPages + g) ((k % cap) * sw) sw =
        vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g) ((k % cap) * sw) sw := by
  intro sw cap lp g
  have hk_orig : k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') %
      2 ^ (6 * vp.ell) := by
    split_ifs at hk with hc
    · obtain ⟨rfl, rfl⟩ := hc
      exact hk.trans_le (Nat.sub_le _ 1)
    · exact hk
  obtain ⟨hdiv, _, hact, hg_act, hbit⟩ := vba_slot_page_mem (R.hcub fc' hfc') hc' hk_orig
  have hg_lt := R.hpoolG.mem_lt hg_act
  have hdiv' : k / cap < (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').length := by
    by_cases hc : fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc
    · obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨_, _, hcap⟩ := vbaSlabBits_le_pageBits R.env R.hcM
      rw [R.rm_len_fc_c]
      exact Nat.div_lt_add_sub_one_div (hk.trans_eq (ite_eq_left (And.intro rfl rfl))) hcap
    · dsimp only [rmLocPagesOf']
      rwa [ite_eq_right fun h => hc h.2]
  have hgd : (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').getD (k / cap) 0 = lp := by
    dsimp only [rmLocPagesOf'] at hdiv' ⊢
    split_ifs with hcond
    · rw [ite_eq_left hcond] at hdiv'
      obtain ⟨_, rfl, rfl⟩ := hcond
      dsimp only [lp, cap, sw] at hdiv' hdiv ⊢
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hdiv', List.getElem?_eq_getElem hdiv, List.getElem_dropLast]
    · rfl
  refine ⟨hk_orig, hdiv, hg_lt, hbit, hgd, R.pageGOff_eq fc' hfc' lp hact, ?_⟩
  by_cases hm : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · obtain ⟨_, _, _, _, _, _, hsl⟩ := R.hfin_free hm
    have hlm := List.getD_mem 0 hdiv'
    rw [hgd] at hlm
    exact hsl g hg_lt (R.rm_pg_ne_tail hfc' hc'
      (by simpa only [rmLocPagesOf', hm, true_and] using hlm)) _ _ hbit
  · exact (R.hfin_keep hm).2.pageSlice g hg_lt _ _ hbit trivial

private theorem rm_swap_slot (hneq : rmTailOwn vp s.mem sc ≠ rmLocSc vp sc) :
    k₀ < rmCnt vp s.mem sc - 1 ∧
      (rmLocPagesOf' vp s.mem sc locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).getD
        (k₀ / rmCap vp s.mem sc) 0 = rmLocP0 vp s.mem sc ∧
      vbaPageGOff vp s₃.mem (rmFc vp sc) (rmLocP0 vp s.mem sc) =
        vbaPageGOff vp s.mem (rmFc vp sc) (rmLocP0 vp s.mem sc) ∧
      vbaReadPageSlice vp s₃.mem
        (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem (rmFc vp sc) (rmLocP0 vp s.mem sc))
        (rmSl0 vp s.mem sc * vbaSlabBits vp.ell (rmC vp s.mem sc))
        (vbaSlabBits vp.ell (rmC vp s.mem sc)) = rmTailSlab vp s.mem sc ∧
      vbaScDir vp s₃.mem (rmFc vp sc * vbaScPerCubby vp + rmTailOwn vp s.mem sc) =
        vbaScDir vp s.mem sc := by
  have hk0_new : k₀ < rmCnt vp s.mem sc - 1 :=
    Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt R.hk0_lt) fun he =>
      hneq (R.owner_tail_eq.symm.trans (he ▸ R.owner_k0_eq))
  obtain ⟨_, _, _, _, hgd, hpg, hs3⟩ := R.slab_keep_s3 (k := k₀) R.fc_lt R.c_in
    ((ite_eq_left (And.intro rfl rfl)).symm ▸ hk0_new)
  obtain ⟨_, _, _, hto_lt, _⟩ := R.tail_mem
  rw [← R.hlp0_eq] at hgd hpg hs3
  rw [← R.hsl0_eq] at hs3
  exact ⟨hk0_new, hgd, hpg, hs3.trans (R.hsw_swap hneq).1,
    (R.scDir_s3 (vbaSc_lt_numSc R.fc_lt hto_lt)).trans (R.hsw_swap hneq).2⟩

private theorem rm_slab_keep {fc' c' k : ℕ}
    (hfc' : fc' < vp.numCubbies) (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then rmCnt vp s.mem sc - 1
      else vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell))
    (hnot_k0 : ¬(fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc ∧
      rmTailOwn vp s.mem sc ≠ rmLocSc vp sc ∧ k = k₀)) :
    let sw := vbaSlabBits vp.ell c'
    let cap := vbaPageBits vp.ell / sw
    let lp := (locPagesOf fc' c').getD (k / cap) 0
    k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell) ∧
      k < vbaAux1 vp s₃.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell) ∧
      (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').getD (k / cap) 0 = lp ∧
      vbaPageGOff vp s₃.mem fc' lp = vbaPageGOff vp s.mem fc' lp ∧
      vbaReadPageSlice vp s₃.mem (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem fc' lp)
          ((k % cap) * sw) sw =
        vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem fc' lp)
          ((k % cap) * sw) sw := by
  obtain ⟨hk_orig, hdiv, hg_lt, hbit, hgd, hpg, hs3⟩ := R.slab_keep_s3 hfc' hc' hk
  refine ⟨hk_orig, ?_, hgd, hpg, hs3.trans (R.hsw_views.pageSlice _ hg_lt _ _ hbit fun hne => ?_)⟩
  · by_cases hcc : fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc
    · obtain ⟨rfl, rfl⟩ := hcc
      exact (ite_eq_left (And.intro rfl rfl) ▸ hk).trans_eq R.aux1_cls_fc.2.symm
    · have hc'_lt := vbaOneAddC_lt_pL R.env (mem_Icc.mp hc').2
      rw [Nat.add_assoc (fc' * _), R.aux1_eq fc' hfc' _ (by omega)
        (fun ⟨hf, hr⟩ => hcc ⟨hf, by omega⟩) (fun _ _ => ⟨by omega, hc'_lt⟩), ← Nat.add_assoc]
      exact hk_orig
  · rw [R.hlp0_eq, R.hsl0_eq]
    exact vba_slot_slice_disjoint R.hcub R.hdisjG hfc' R.fc_lt hc' R.c_in hdiv
      (vba_slot_page_mem (R.hcub _ R.fc_lt) R.c_in R.hk0_lt).1
      fun ⟨hf, hc, hke⟩ => hnot_k0 ⟨hf, hc, hne, hke⟩

private theorem rm_owner_keep_iff {fc' c' k loc : ℕ}
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) (hloc_lt : loc < vbaScPerCubby vp)
    (hk_orig : k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell))
    (hown_k : vbaOwnerOf vp s.mem locPagesOf fc' ⟨c', k⟩ = loc) :
    (fc' * vbaScPerCubby vp + loc ≠ sc ∧
      (rmTailOwn vp s.mem sc ≠ rmLocSc vp sc →
        fc' * vbaScPerCubby vp + loc ≠ rmFc vp sc * vbaScPerCubby vp + rmTailOwn vp s.mem sc)) ↔
    (k < (if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then rmCnt vp s.mem sc - 1
          else vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) ∧
      ¬(fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc ∧
        rmTailOwn vp s.mem sc ≠ rmLocSc vp sc ∧ k = k₀)) := by
  have heq_iff : ∀ {idx tgt}, tgt < vbaScPerCubby vp → idx < rmCnt vp s.mem sc →
      vbaOwnerOf vp s.mem locPagesOf (rmFc vp sc) ⟨rmC vp s.mem sc, idx⟩ = tgt →
      (fc' * vbaScPerCubby vp + loc = rmFc vp sc * vbaScPerCubby vp + tgt ↔
        fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc ∧ k = idx) := fun htgt hidx hown_t => by
    refine ⟨fun he => ?_, fun ⟨hf, hc, hke⟩ => ?_⟩
    · obtain ⟨rfl, hle⟩ := Nat.mul_add_inj_right hloc_lt htgt he
      obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub _ R.fc_lt
      obtain ⟨_, hinj⟩ := vbaOwnerFn_inj_and_mod (mem := s.mem) (locPagesOf := locPagesOf)
        (fc := rmFc vp sc) (vbaCMax_lt_two_pow_ell R.env.ell_ge R.env.b_le_pow_div)
        (fun _ hc'' _ hlp => R.loc_lt R.fc_lt hc'' hlp) fun c'' hc'' => by
          obtain ⟨hcp, _, _, _, hnd, hlen, _, _, ho⟩ := hcls c'' hc''
          exact ⟨hcp, hnd, hlen, ho⟩
      obtain ⟨rfl, hke⟩ := Sigma.mk.inj_iff.mp
        (hinj (mem_coe.mpr (mem_sigma.mpr ⟨hc', mem_range.mpr hk_orig⟩))
          (mem_coe.mpr (mem_sigma.mpr ⟨R.c_in, mem_range.mpr hidx⟩))
          (hown_k.trans (hle.trans hown_t.symm)))
      exact ⟨rfl, rfl, eq_of_heq hke⟩
    · subst hf hc hke
      rw [← hown_k, hown_t]
  obtain ⟨_, _, _, hto_lt, _⟩ := R.tail_mem
  have hsc_i := heq_iff (Nat.mod_lt _ R.env.scPerCubby_pos) R.hk0_lt R.owner_k0_eq
  have htl_i := heq_iff hto_lt (Nat.sub_lt (Nat.zero_lt_of_lt R.hk0_lt) Nat.one_pos)
    R.owner_tail_eq
  have hdec : rmFc vp sc * vbaScPerCubby vp + rmLocSc vp sc = sc := Nat.div_add_mod' sc _
  dsimp only [rmCnt] at htl_i ⊢
  grind only

private theorem fwdSpec :
    VBAFwdSpec vp (Function.update arr sc (MiniArray.init 0))
      (rmLocPagesOf' vp s.mem sc locPagesOf) s₃.mem := by
  intro fc' hfc' locSc' hloc'
  have hsc' := vbaSc_lt_numSc hfc' hloc'
  obtain ⟨_, _, _, hto_lt, htail_dir⟩ := R.tail_mem
  dsimp only
  by_cases hs : fc' * vbaScPerCubby vp + locSc' = sc
  · rw [R.scDir_s3 hsc', hs, R.hsw_clr, Function.update_self, Nat.zero_mod]
    exact ⟨Nat.two_pow_pos _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun h => (h rfl).elim⟩
  · by_cases ht : rmTailOwn vp s.mem sc ≠ rmLocSc vp sc ∧
        fc' = rmFc vp sc ∧ locSc' = rmTailOwn vp s.mem sc
    · obtain ⟨hneq, rfl, rfl⟩ := ht
      obtain ⟨hk0', hgd, hpg, hsl, hh⟩ := R.rm_swap_slot hneq
      obtain ⟨_, hc0, _, hcne⟩ := R.hfwd _ hfc' _ hloc'
      obtain ⟨_, _, hcap⟩ := vbaSlabBits_le_pageBits R.env R.hcM
      obtain ⟨_, hdc, hdlp, hdsl⟩ := scDir_pack_decode (lp := rmTailLoc vp s.mem sc)
        (R.hcM.trans_lt (vbaCMax_lt_two_pow_ell R.env.ell_ge R.env.b_le_pow_div)) vbaAux1_tail_lt
        ((Nat.mod_lt (rmCnt vp s.mem sc - 1) hcap).trans_le (Nat.div_le_self _ _))
      simp only [htail_dir, hdc, hdlp, hdsl] at hc0 hcne
      have hne : rmC vp s.mem sc ≠ 0 := Nat.ne_of_gt R.hc1
      obtain ⟨_, _, hlb, _, _, _, _, _, hdel, hdat, _⟩ := hcne hne
      rw [Function.update_of_ne hs, hh]
      exact ⟨readPacked_lt _ _ _ _ _, ⟨fun h => (hne h).elim, fun h => (hne (hc0.mpr h)).elim⟩,
        fun h => (hne h).elim, fun _ => ⟨R.hc1, R.hcM, hlb, k₀, hk0'.trans_eq R.aux1_cls_fc.2.symm,
          hgd.symm, R.hsl0_eq, R.hhOld_pack, hpg.symm ▸ hsl.symm ▸ ⟨hdel, hdat, rfl⟩⟩⟩
    · have hkp := And.intro hs fun hn he => ht ⟨hn, Nat.mul_add_inj_right hloc' hto_lt he⟩
      exact R.hfwd.preserve_at hfc' hloc' (Function.update_of_ne hs _ _)
        ((R.scDir_s3 hsc').trans (R.hsw_views.scDir _ hsc' hkp)) fun hc' _ hk _ _ ho =>
          let ⟨hk', hnk⟩ := (R.rm_owner_keep_iff hc' hloc' hk ho).mp hkp
          (R.rm_slab_keep hfc' hc' hk' hnk).2

private theorem cubbyCls_owner_ok {fc' c' k : ℕ}
    (hfc' : fc' < vp.numCubbies) (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then rmCnt vp s.mem sc - 1
      else vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) :
    let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c'
    let own := vbaOwnerOf vp s₃.mem (rmLocPagesOf' vp s.mem sc locPagesOf) fc' ⟨c', k⟩
    own < vbaScPerCubby vp ∧
      vbaScDir vp s₃.mem (fc' * vbaScPerCubby vp + own) =
        c' + (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').getD (k / cap) 0 * 2 ^ vp.ell +
          (k % cap) * 2 ^ (5 * vp.ell) := by
  obtain ⟨_, _, _, hto_lt, _⟩ := R.tail_mem
  dsimp only [vbaOwnerOf]
  by_cases hsw : fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc ∧
      rmTailOwn vp s.mem sc ≠ rmLocSc vp sc ∧ k = k₀
  · obtain ⟨rfl, rfl, hneq, rfl⟩ := hsw
    obtain ⟨_, hgd, hpg, hsl, hh_eq⟩ := R.rm_swap_slot hneq
    rw [hgd, hpg, ← R.hsl0_eq, hsl]
    exact ⟨hto_lt, hh_eq.trans R.hhOld_pack⟩
  · obtain ⟨hk_orig, _, hgd, hpg, hsl⟩ := R.rm_slab_keep hfc' hc' hk hsw
    obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub fc' hfc'
    obtain ⟨_, _, _, _, _, _, _, _, hown_c⟩ := hcls c' hc'
    obtain ⟨hown_lt, hsc_old⟩ := hown_c k hk_orig
    rw [hgd, hpg, hsl]
    have hsc_lt := vbaSc_lt_numSc hfc' hown_lt
    exact ⟨hown_lt, ((R.scDir_s3 hsc_lt).trans (R.hsw_views.scDir _ hsc_lt
      ((R.rm_owner_keep_iff hc' hown_lt hk_orig rfl).mpr ⟨hk, hsw⟩))).trans hsc_old⟩

private theorem cubbyCls_fc_c :
    VBACubbyClsSpec vp (rmLocPagesOf' vp s.mem sc locPagesOf) s₃.mem
      (rmFc vp sc) (rmC vp s.mem sc) := by
  obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub _ R.fc_lt
  obtain ⟨hcap, _, _, _, hnd, _, _, hch, _⟩ := hcls _ R.c_in
  have hch' := hch.congr_prev fun _ h => (R.prevLoc3_eq (R.loc_lt R.fc_lt R.c_in h)).symm
  refine vba_cubbyCls_of_pack hcap (cntNew_lt _ _ _) R.aux1_cls_fc.1 ?_ fun _ hk =>
    R.cubbyCls_owner_ok R.fc_lt R.c_in (hk.trans_eq (ite_eq_left (And.intro rfl rfl)).symm)
  have hlen := R.rm_len_fc_c
  by_cases hm : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0 <;>
    simp only [rmLocPagesOf', hm, and_self, false_and, ↓reduceIte] at hlen ⊢
  · exact ⟨hnd.sublist (List.dropLast_sublist _), hlen,
      fun _ => R.hfin_prev _ vbaAux1_tail_lt ▸ hch'.dropLast⟩
  · exact ⟨hnd, hlen, fun _ => hch'⟩

private theorem rep_post :
    VarBitArrayRep vp (Function.update arr sc (MiniArray.init 0)) s₃.mem ∧
      vbaActivePageCount vp s₃.mem ≤ vbaActivePageCount vp s.mem := by
  obtain ⟨_, _, htg_act, _⟩ := R.tail_mem
  obtain ⟨hrep, ha₃, ha₀⟩ := vba_rep_update_cls (vbaOneAddC_lt_pL R.env le_rfl) R.fc_lt R.c_in
    R.hsz (by simpa only [nibblePref_init_zero, Nat.add_zero] using R.env.G_le_half_b) R.hcub
    R.hdisjG R.hcardG R.aux1_eq (fun _ _ hc _ _ h => R.prevLoc3_eq (R.loc_lt R.fc_lt hc h))
    R.fwdSpec (fun hm => (R.hfin_keep hm).2.poolG R.env R.hpoolG₂ fun _ _ _ => trivial)
    (fun hm => match R.hfin_free hm with | ⟨_, _, hpg, _⟩ => hpg)
    (fun hm => match R.hfin_free hm with | ⟨_, hpl, _⟩ => R.rm_poolL_erase.symm ▸ hpl)
    (fun _ _ h hn => (hn (List.dropLast_subset _ h)).elim) R.pageGOff_eq
    (fun _ _ hfc' _ hc' _ hlp hg => mem_erase.mpr ⟨R.rm_pg_ne_tail hfc' hc' hlp, hg⟩)
    R.cubbyCls_fc_c (fun _ hf _ hc hn _ h => R.cubbyCls_owner_ok hf hc ((ite_eq_right hn).symm ▸ h))
    (fun _ => Or.inr ⟨card_erase_add_one htg_act,
      List.length_dropLast.symm ▸ Nat.sub_add_cancel R.cls_bounds.1⟩)
  exact ⟨hrep, ha₃.trans_le ((if hm : _ then (ite_eq_left hm).trans_le card_erase_le
    else (ite_eq_right hm).le).trans_eq ha₀.symm)⟩

end

end RemoveStep

/-! ## Section 4: `vbaRemoveCoreGenProg` Contract and Non-Vacuous Witness -/

/-- `Memory.FramedTriple` specification for `vbaRemoveCoreGenProg`: removes logical sub-chunk
`sc < vbaNumSc vp` from its size class by swapping in the tail slab of that class and recycling
any newly emptied local/global tail page, preserving `Memory.WellFormed`, `VBAModifiesOnly vp`,
`VarBitArrayRep vp (Function.update arr sc (MiniArray.init 0))`, and monotonicity of
`vbaActivePageCount vp` within `memoryCost ≤ 44` over `vbaOwnedWords vp`. -/
public theorem vbaRemoveCoreGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {arr : ℕ → MiniArray ℕ vp.G} {sc : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hrep : VarBitArrayRep vp arr s.mem) (hsc : sc < vbaNumSc vp) :
    Memory.FramedTriple vp.frp.w s
      (vbaRemoveCoreGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, sc⟩)
      44 (vbaOwnedWords vp)
      fun _ s' =>
        Memory.WellFormed vp.frp.w s' ∧
        VBAModifiesOnly vp s s' ∧
        VarBitArrayRep vp (Function.update arr sc (MiniArray.init 0)) s'.mem ∧
        vbaActivePageCount vp s'.mem ≤ vbaActivePageCount vp s.mem := by
  obtain ⟨_, _, hsz, hfwd, hpG, hcub, hdG, hcdG⟩ := id hrep
  have hfc : rmFc vp sc < vp.numCubbies := (Nat.div_lt_iff_lt_mul hctx.env.scPerCubby_pos).mpr hsc
  obtain ⟨hh_lt, h0, _, hcne⟩ := hfwd _ hfc _ (Nat.mod_lt sc hctx.env.scPerCubby_pos)
  simp only [Nat.div_add_mod' sc (vbaScPerCubby vp)] at hh_lt h0 hcne
  have hread := ft_readAux hctx (r := 0) (by decide) hsc hctx.env.dir_le_reg
  simp only [Nat.zero_mul, Nat.add_zero] at hread
  simp only [vbaRemoveCoreGenProg_eq, pure_bind, Nat.one_shiftLeft, (vbaEnv_arith hctx.env).1,
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hctx.env.G_ge, Nat.and_two_pow_sub_one_eq_mod,
    show 0 < 2 ^ (6 * vp.ell) / vp.G from hctx.env.scPerCubby_pos, and_self, ↓reduceIte,
    show sc < vp.numCubbies * (2 ^ (6 * vp.ell) / vp.G) from hsc]
  change Memory.FramedTriple _ _ _ (2 + 42) _ _
  framed_triple_step
  by_cases hc0 : rmC vp s.mem sc = 0
  · simp only [hc0, ↓reduceIte, (Function.update_eq_self_iff (f := arr)).mpr (h0.mp hc0).symm]
    exact Memory.FramedTriple.pure ⟨hwf, VBAModifiesOnly.refl vp s, hrep, le_rfl⟩
  · obtain ⟨hc1, hcM, _, _, hk0, hlp0, hsl0, hpk, _, _, hown⟩ := hcne hc0
    have hc_in := mem_Icc.mpr ⟨hc1, hcM⟩
    obtain ⟨_, _, hpL, _, _, _, hcls⟩ := hcub _ hfc
    obtain ⟨hcap, _, hcnt_lt, htl_lt, _⟩ := hcls _ hc_in
    have hpos := Nat.zero_lt_of_lt hk0
    obtain ⟨_, htl, htg, hto, _⟩ := vba_tail_owner (hcub _ hfc) hc_in hpos
    obtain ⟨_, _, _, hg0, hbit0⟩ := vba_slot_page_mem (hcub _ hfc) hc_in hk0
    simp only [hc0, show rmC vp s.mem sc ≤ vp.frp.b / 16 + 1 from hcM,
      show sc / (2 ^ (6 * vp.ell) / vp.G) < vp.numCubbies from hfc, and_self, ↓reduceIte,
      show 0 < 2 ^ (3 * vp.ell) / (40 * rmC vp s.mem sc + 6 * vp.ell) from hcap]
    refine (vbaReadTailInfoGenProg_framedTriple hctx hfc hc1 hcM hpos (hpG.mem_lt htg)).call
      (Set.empty_subset _) (c₂ := 14 + 22) fun _ _ ⟨hs₁, hi⟩ _ => ?_
    rw [hs₁, hi, ite_eq_left ⟨hpos, hcnt_lt.le, show _ < 2 ^ (4 * vp.ell) from htl_lt⟩]
    refine ((vbaSwapAndClearScGenProg_framedTriple hctx hwf hsc hh_lt hc1 hcM
      (fun _ => hpG.mem_lt (hlp0 ▸ hg0)) (fun _ => hsl0 ▸ hbit0) (fun _ => hto)).wellFormed
      hwf).call subset_rfl (c₂ := 22) fun _ _ ⟨⟨hm₂, hclr, hsw, hv⟩, hwf₂⟩ _ => ?_
    have hpG₂ := hv.poolG hctx.env hpG fun _ _ hn _ => Or.inl fun he => hn (he ▸ hlp0 ▸ hg0)
    exact (vbaFinishRemoveClassGenProg_framedTriple (hctx.of_mod hm₂) hwf₂ hfc hc1 hcM
      ((Nat.sub_le _ 1).trans_lt hcnt_lt) htl htg (hv.poolL hfc hpL trivial fun _ _ => trivial)
      hpG₂).mono le_rfl fun _ _ ⟨hwf₃, hm₃, hfp, hfk, hff⟩ => ⟨hwf₃, hm₂.trans hm₃,
        RemoveStep.rep_post ⟨hctx.env, hsc, hsz, hfwd, hpG, hpG₂, hcub, hdG, hcdG, hc1, hcM,
          hk0, hlp0, hsl0, hpk, hown, hclr, hsw, hv, hfp, hfk, hff⟩⟩

/-- Closed non-vacuity check inhabiting `VBAWriteCtx`, `Memory.WellFormed`, `VarBitArrayRep`,
and `vbaRemoveCoreGenProg_framedTriple` at `w = 266369`. -/
private example : ∃ (vp : VBAParams) (s : Memory.State) (arr : ℕ → MiniArray ℕ vp.G),
    VBAWriteCtx 266369 vp s.frontier ∧ Memory.WellFormed 266369 s ∧ VarBitArrayRep vp arr s.mem ∧
    Memory.FramedTriple 266369 s
      (vbaRemoveCoreGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, 0⟩)
      44 (vbaOwnedWords vp)
      (fun _ s' =>
        Memory.WellFormed 266369 s' ∧ VBAModifiesOnly vp s s' ∧
        VarBitArrayRep vp (Function.update arr 0 (MiniArray.init 0)) s'.mem ∧
        vbaActivePageCount vp s'.mem ≤ vbaActivePageCount vp s.mem) := by
  obtain ⟨vp, s, ⟨henv, _, hfrA, hfrM⟩, hwf, _, hrep, h32, hmeta_eq, _, _, hcub, _⟩ :=
    VBAPre.exists_init_witness
  have hwf' : Memory.WellFormed vp.frp.w s := henv.w_eq.symm ▸ hwf
  have hctx : VBAWriteCtx vp.frp.w vp s.frontier :=
    ⟨henv.w_eq.symm ▸ henv, ⟨by omega, by omega, Or.inl hmeta_eq.ge⟩, hfrA, henv.w_eq.symm ▸ hfrM⟩
  refine ⟨vp, s, fun _ => MiniArray.init 0, ?_⟩
  rw [← henv.w_eq]
  exact ⟨hctx, hwf', hrep, vbaRemoveCoreGenProg_framedTriple hctx hwf' hrep
    (Nat.mul_pos hcub henv.scPerCubby_pos)⟩

/-- Closed non-vacuity check instantiating `vbaFinishRemoveClassGenProg_framedTriple` on a
non-empty keep-branch witness (`fc = 0`, `c = 1`, `cntNew = 1`, `tailLoc = 0`, `tailGOff = 0`,
`activeLoc = {0}`, `activeGlob = {0}`) at `w = 266369`. -/
private example : ∃ (vp : VBAParams) (s : Memory.State),
    VBAWriteCtx 266369 vp s.frontier ∧ Memory.WellFormed 266369 s ∧
    Memory.FramedTriple 266369 s
      (vbaFinishRemoveClassGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, 0, 1, 1, 0, 0⟩)
      22 (vbaOwnedWords vp)
      (fun _ s' => Memory.WellFormed 266369 s' ∧ VBAModifiesOnly vp s s') := by
  obtain ⟨vp, s, ⟨henv, _, hfrA, hfrM⟩, hwf, _, hmeta_eq, hmax, hcub⟩ := VBAPre.exists_witness
  have hell := henv.ell_ge
  let m₁ := writePacked (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell) vp.frp.w
    (fun _ => 0) 0 (2 ^ (5 * vp.ell))
  let s₀ : Memory.State :=
    ⟨Function.update m₁ (vp.frp.base + 16 + 2 * vp.instIdx + 1) 1, s.frontier⟩
  have hctx₀ : VBAWriteCtx vp.frp.w vp s₀.frontier :=
    ⟨henv.w_eq.symm ▸ henv, ⟨by omega, by omega, Or.inl hmeta_eq.ge⟩, hfrA, henv.w_eq.symm ▸ hfrM⟩
  have hwf₀ : Memory.WellFormed vp.frp.w s₀ := ⟨henv.w_eq.symm ▸ hwf.frontier_fits, fun a => by
    dsimp only [s₀]
    by_cases ha : a = vp.frp.base + 16 + 2 * vp.instIdx + 1
    · rw [ha, Function.update_self]
      exact Nat.one_lt_two_pow hctx₀.env.w_pos.ne'
    · rw [Function.update_of_ne ha]
      exact writePacked_lt_two_pow (vbaEnv_arith hctx₀.env).1.le
        (fun _ => Nat.two_pow_pos _) 0 (2 ^ (5 * vp.ell)) a⟩
  have haux0 : vbaAux1 vp s₀.mem 0 = 2 ^ (5 * vp.ell) :=
    (Nat.one_mul vp.regWords ▸ vba_readPacked_of_write_hdr hctx₀.env hctx₀.disj
      (off := 1) (r := 1) (k := 10 * vp.ell) (idx := 0) (val := 1) (by decide) m₁).trans
      (readPacked_writePacked_self _ _ _ _ _ (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  have hpool1 : ∀ {cap nxt}, 1 ≤ cap → PoolInv cap {0} 0 1 nxt := fun hcap =>
    ⟨[], List.nodup_nil, (fun _ h => nomatch h),
      (fun _ hx => (Finset.mem_singleton.mp hx).symm ▸ Nat.one_pos), hcap, rfl, rfl⟩
  refine ⟨vp, s₀, henv.w_eq ▸ hctx₀, henv.w_eq ▸ hwf₀, ?_⟩
  rw [← henv.w_eq]
  exact (vbaFinishRemoveClassGenProg_framedTriple hctx₀ hwf₀ hcub le_rfl (Nat.le_add_left 1 _)
    (Nat.one_lt_two_pow (by omega)) (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 0)
    (by
      rw [Nat.zero_mul, haux0, Nat.mod_self, Nat.div_self (Nat.two_pow_pos _)]
      exact hpool1 Nat.one_le_two_pow)
    (by
      dsimp only [s₀, m₁]
      rw [Function.update_of_ne (by omega), Function.update_self,
        ← Nat.add_zero (vp.frp.base + 16 + 2 * vp.instIdx), ← Nat.one_mul vp.regWords,
        vba_hdr_of_write_aux hctx₀.env hctx₀.disj (r := 1) (off := 0) (by decide)]
      exact hpool1 hmax)).mono
    le_rfl fun _ _ ⟨hwf', hmod, _⟩ => ⟨hwf', hmod⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
