/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.Basic
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDCharacterization
import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDCanonicalize
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.Nat.Bitwise

/-!
# Word-RAM `O((n + 1) * 3 ^ n)` Decider for Unknown-Order Reduced OBDD Node-Count MCSP

Verifies Phase 2 of the unknown-order Bryant reduced OBDD decision-node decider
(`OBDDReg.nodeDPCode`) over the canonicalized subcube table from `OBDDCanonicalize`, and packages
the complete structured Word-RAM decider `permOBDDReducedNodeCode` with its execution theorem
`permOBDDReducedNodeCode_exec`.

## Main definitions

* `Cslib.MCSP.permOBDDReducedNodeCode`: structured 28-register Word-RAM decider for
  `PermOBDDReducedNodeMCSP`.

## Main results

* `Cslib.MCSP.permOBDDReducedNodeCode_exec`: structured execution bound
  (`≤ 80 * (n + 1) * 3 ^ n + 255`) at word width `w ≥ 2 * n + 4`.

## Implementation notes

Each `(S, i)` transition deduplicates non-redundant canonical subfunction IDs by reusing
`stampTable` with a strictly increasing epoch register `rEpoch` starting at `2 ^ n + 1`, avoiding
re-clearing `stampTable`. All three loop invariants (`NodeInnerInv`, `NodeMidInv`, `NodeOuterInv`)
and the inner postcondition (`NodeCheckPost`) are structured records with named fields.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

namespace OBDDReg

attribute [local wram_arith] cntBase dpBase idBase stampBase valBase

/-! ### Non-redundant subfunction helpers -/

private theorem nodeDP_add_levelNodes_lt {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n))
    (v : Fin n) :
    nodeDP f (S.erase v) + levelNodes f (S.erase v) v < 2 ^ n := by
  have h1 := nodeDP_le_two_pow_sub_one f (S.erase v)
  have h2 : levelNodes f (S.erase v) v ≤ 2 ^ (S.erase v).card :=
    (Finset.card_filter_le _ _).trans (card_subfunctions_compl_le f (S.erase v))
  have hcard : (S.erase v).card + 1 ≤ n := by finset_card
  have hpow : 2 ^ ((S.erase v).card + 1) ≤ 2 ^ n := Nat.pow_le_pow_right Nat.two_pos hcard
  have hpos : 1 ≤ 2 ^ (S.erase v).card := Nat.one_le_two_pow
  rw [pow_succ] at hpow
  omega

/-- Subfunction non-redundancy predicate for `sub ∈ submaskSet S'` at variable `fi`. -/
private def IsNonRedSub (x : MCSP.Instance) (S' : ℕ) (fi : Fin x.arity) (sub : ℕ) : Prop :=
  ∃ a : BitString x.arity,
    subfunAt x.function (2 ^ x.arity - 1 - S') sub (Function.update a fi false) ≠
      subfunAt x.function (2 ^ x.arity - 1 - S') sub (Function.update a fi true)

private instance decIsNonRedSub (x : MCSP.Instance) (S' : ℕ) (fi : Fin x.arity) (sub : ℕ) :
    Decidable (IsNonRedSub x S' fi sub) := by
  unfold IsNonRedSub
  infer_instance

/-- Canonical IDs of non-redundant subfunctions processed so far in `nodeInnerBody`. -/
private def stampedNodeIds (x : MCSP.Instance) (mem0 : ℕ → ℕ) (S' : ℕ) (fi : Fin x.arity)
    (P : Finset ℕ) : Finset ℕ :=
  (P.filter fun sub => IsNonRedSub x S' fi sub).image fun sub =>
    mem0 (idBase x.arity + ((2 ^ x.arity - 1 - S') <<< x.arity) + sub)

/-- Processed submasks in `nodeInnerBody` (strictly greater than `rStamp`, or all when done). -/
private def nodeProcessed (S' : ℕ) (d : Data 28) : Finset ℕ :=
  if d.regs rDone = 0 then submaskSet S'
  else (submaskSet S').filter fun s => d.regs rStamp < s

/-- Inner-loop invariant for counting `levelNodes f (maskToFinset S') fi`. -/
private structure NodeInnerInv (x : MCSP.Instance) (mem0 : ℕ → ℕ)
    (S : ℕ) (fi : Fin x.arity) (epoch best : ℕ) (d : Data 28) : Prop where
  base : BaseRegs x d
  rU_eq : d.regs rU = S
  rS_eq : d.regs rS = S - 2 ^ fi.val
  rRowU_eq : d.regs rRowU = fi.val
  rBitJ_eq : d.regs rBitJ = 2 ^ fi.val
  rRowUp_eq : d.regs rRowUp = idBase x.arity + ((2 ^ x.arity - 1 - S) <<< x.arity)
  rTmp4_eq : d.regs rTmp4 = idBase x.arity + ((2 ^ x.arity - 1 - (S - 2 ^ fi.val)) <<< x.arity)
  rEpoch_eq : d.regs rEpoch = epoch
  rSub_eq : d.regs rSub = best
  rDone_le : d.regs rDone ≤ 1
  rStamp_mem : d.regs rDone = 1 → d.regs rStamp ∈ submaskSet (S - 2 ^ fi.val)
  rNextId_eq : d.regs rNextId =
    (stampedNodeIds x mem0 (S - 2 ^ fi.val) fi (nodeProcessed (S - 2 ^ fi.val) d)).card
  stamp_spec : ∀ key < 4 ^ x.arity,
    (d.mem (stampBase x.arity + key) = epoch ↔
      key ∈ stampedNodeIds x mem0 (S - 2 ^ fi.val) fi (nodeProcessed (S - 2 ^ fi.val) d)) ∧
    d.mem (stampBase x.arity + key) ≤ epoch
  frame : ∀ a, ¬(stampBase x.arity ≤ a ∧ a < valBase x.arity) → d.mem a = mem0 a

/-- Postcondition of `nodeCheckCountCode` before advancing the submask cursor `rStamp`. -/
private structure NodeCheckPost (x : MCSP.Instance) (mem0 : ℕ → ℕ) (S epoch best cur : ℕ)
    (fi : Fin x.arity) (P' : Finset ℕ) (y : Data 28) : Prop where
  rU_eq : y.regs rU = S
  rS_eq : y.regs rS = S - 2 ^ fi.val
  rRowU_eq : y.regs rRowU = fi.val
  rBitJ_eq : y.regs rBitJ = 2 ^ fi.val
  rRowUp_eq : y.regs rRowUp = idBase x.arity + ((2 ^ x.arity - 1 - S) <<< x.arity)
  rTmp4_eq : y.regs rTmp4 = idBase x.arity + ((2 ^ x.arity - 1 - (S - 2 ^ fi.val)) <<< x.arity)
  rEpoch_eq : y.regs rEpoch = epoch
  rSub_eq : y.regs rSub = best
  rDone_eq : y.regs rDone = 1
  rStamp_eq : y.regs rStamp = cur
  rNextId_eq : y.regs rNextId = (stampedNodeIds x mem0 (S - 2 ^ fi.val) fi P').card
  stamp_spec : ∀ key < 4 ^ x.arity,
    (y.mem (stampBase x.arity + key) = epoch ↔
      key ∈ stampedNodeIds x mem0 (S - 2 ^ fi.val) fi P') ∧
    y.mem (stampBase x.arity + key) ≤ epoch
  frame : ∀ a, ¬(stampBase x.arity ≤ a ∧ a < valBase x.arity) → y.mem a = mem0 a

private theorem card_stampedNodeIds_all (x : MCSP.Instance) {mem0 memId : ℕ → ℕ}
    (hc : CanonUpTo x (2 ^ x.arity) memId)
    (hmem_id : ∀ a, idBase x.arity ≤ a → a < stampBase x.arity → mem0 a = memId a)
    {S' : ℕ} (hS' : S' < 2 ^ x.arity) (fi : Fin x.arity) :
    (stampedNodeIds x mem0 S' fi (submaskSet S')).card =
      levelNodes x.function (maskToFinset (n := x.arity) S') fi := by
  let N := 2 ^ x.arity
  let U := N - 1 - S'
  have hU_lt : U < N :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos x.arity) one_pos)
  have hS'_eq : N - 1 - U = S' := by omega
  have hmaskU : maskToFinset (n := x.arity) U = (maskToFinset (n := x.arity) S')ᶜ := by
    simpa only [U, N] using maskToFinset_compl hS'
  have hmem_sub (sub : ℕ) (hsub : sub ∈ submaskSet S') :
      mem0 (idBase x.arity + (U <<< x.arity) + sub) =
        memId (idBase x.arity + (U <<< x.arity) + sub) := by
    have hsh_lt := obdd_shift_add_lt_four_pow hU_lt ((mem_submaskSet_iff_subset hS').mp hsub).1
    exact hmem_id _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (by wram_omega)
  let P := (submaskSet S').filter fun sub => IsNonRedSub x S' fi sub
  let gId : ℕ → ℕ := fun sub => mem0 (idBase x.arity + (U <<< x.arity) + sub)
  let gFun : ℕ → BooleanFunction x.arity := subfunAt x.function U
  have h1 (a : ℕ) (ha : a ∈ P) (b : ℕ) (hb : b ∈ P) : gId a = gId b ↔ gFun a = gFun b := by
    have haS := (Finset.mem_filter.mp ha).1
    have hbS := (Finset.mem_filter.mp hb).1
    dsimp only [gId, gFun]
    rw [hmem_sub a haS, hmem_sub b hbS]
    exact hc.id_iff U hU_lt a (hS'_eq.symm ▸ haS) b (hS'_eq.symm ▸ hbS)
  have hcard_eq : (P.image gId).card = (P.image gFun).card := by
    classical
    refine Finset.card_bij (fun _ hid => gFun (Classical.choose (Finset.mem_image.mp hid)))
      (fun _ hid =>
        Finset.mem_image.mpr ⟨_, (Classical.choose_spec (Finset.mem_image.mp hid)).1, rfl⟩)
      (fun _ hid₁ _ hid₂ heq => by
        have hs₁ := Classical.choose_spec (Finset.mem_image.mp hid₁)
        have hs₂ := Classical.choose_spec (Finset.mem_image.mp hid₂)
        rw [← hs₁.2, ← hs₂.2]
        exact (h1 _ hs₁.1 _ hs₂.1).mpr heq)
      fun h hh => by
        obtain ⟨sub, hsub, rfl⟩ := Finset.mem_image.mp hh
        have hmem : gId sub ∈ P.image gId := Finset.mem_image.mpr ⟨sub, hsub, rfl⟩
        have hs := Classical.choose_spec (Finset.mem_image.mp hmem)
        exact ⟨gId sub, hmem, (h1 _ hs.1 _ hsub).mp hs.2⟩
  have himg_eq : P.image gFun =
      (subfunctions x.function (maskToFinset (n := x.arity) S')ᶜ).filter fun h =>
        ∃ a : BitString x.arity,
          h (Function.update a fi false) ≠ h (Function.update a fi true) := by
    rw [← hmaskU, ← image_subfunAt_eq_subfunctions x.function hU_lt, hS'_eq]
    refine Finset.ext fun h => ?_
    rw [Finset.mem_image, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨s, hsP, rfl⟩
      obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hsP
      exact ⟨⟨s, hs, rfl⟩, hn⟩
    · rintro ⟨⟨s, hs, rfl⟩, hn⟩
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hn⟩, rfl⟩
  change (P.image gId).card = _
  rw [hcard_eq, himg_eq]
  rfl

private theorem node_submask_erase_info {n S cur : ℕ} {fi : Fin n}
    (hS_lt : S < 2 ^ n) (hfi : fi ∈ maskToFinset (n := n) S)
    (hcur_mem : cur ∈ submaskSet (S - 2 ^ fi.val)) :
    fi ∈ maskToFinset (n := n) (2 ^ n - 1 - (S - 2 ^ fi.val)) ∧
      maskToFinset (n := n) (2 ^ n - 1 - S) =
        (maskToFinset (n := n) (2 ^ n - 1 - (S - 2 ^ fi.val))).erase fi ∧
      cur ∈ submaskSet (2 ^ n - 1 - (2 ^ n - 1 - (S - 2 ^ fi.val))) ∧
      cur ∈ submaskSet (2 ^ n - 1 - (2 ^ n - 1 - S)) ∧
      cur + 2 ^ fi.val ∈ submaskSet (2 ^ n - 1 - (2 ^ n - 1 - S)) := by
  set Ubefore := 2 ^ n - 1 - (S - 2 ^ fi.val)
  set Uafter := 2 ^ n - 1 - S
  have ⟨_, hmaskS'⟩ := maskToFinset_sub_two_pow hS_lt hfi
  have hS'_lt : S - 2 ^ fi.val < 2 ^ n := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  have hUb_lt : Ubefore < 2 ^ n := by
    dsimp only [Ubefore]
    omega
  have hUa_lt : Uafter < 2 ^ n := by
    dsimp only [Uafter]
    omega
  have hfi_Ub : fi ∈ maskToFinset (n := n) Ubefore := by
    rw [maskToFinset_compl hS'_lt, Finset.mem_compl, hmaskS']
    exact Finset.notMem_erase fi _
  have herase_Ua : maskToFinset (n := n) Uafter = (maskToFinset (n := n) Ubefore).erase fi := by
    rw [maskToFinset_compl hS_lt, maskToFinset_compl hS'_lt, hmaskS']
    ext v
    simp only [Finset.mem_compl, Finset.mem_erase]
    exact ⟨fun hv => ⟨fun heq => hv (heq ▸ hfi), fun h => hv h.2⟩, fun ⟨hne, hv⟩ hS => hv ⟨hne, hS⟩⟩
  have hcur_mem_Ub : cur ∈ submaskSet (2 ^ n - 1 - Ubefore) := by
    have : 2 ^ n - 1 - Ubefore = S - 2 ^ fi.val := by
      dsimp only [Ubefore]
      omega
    rwa [this]
  have ⟨hcur_Ua, hcur_add_Ua⟩ :=
    add_two_pow_mem_submaskSet_of_erase hUb_lt hUa_lt hfi_Ub herase_Ua hcur_mem_Ub
  exact ⟨hfi_Ub, herase_Ua, hcur_mem_Ub, hcur_Ua, hcur_add_Ua⟩

private theorem isNonRedSub_iff_id_ne (x : MCSP.Instance) {S cur : ℕ} {fi : Fin x.arity}
    {memId : ℕ → ℕ} (hS_lt : S < 2 ^ x.arity) (hfi : fi ∈ maskToFinset (n := x.arity) S)
    (hc : CanonUpTo x (2 ^ x.arity) memId)
    (hcur_mem : cur ∈ submaskSet (S - 2 ^ fi.val)) :
    IsNonRedSub x (S - 2 ^ fi.val) fi cur ↔
      memId (idBase x.arity + ((2 ^ x.arity - 1 - S) <<< x.arity) + cur) ≠
        memId (idBase x.arity + ((2 ^ x.arity - 1 - S) <<< x.arity) + (cur + 2 ^ fi.val)) := by
  set S' := S - 2 ^ fi.val
  set Uafter := 2 ^ x.arity - 1 - S
  let Ubefore := 2 ^ x.arity - 1 - S'
  have hUb_lt : Ubefore < 2 ^ x.arity := by
    dsimp only [Ubefore]
    omega
  have hUa_lt : Uafter < 2 ^ x.arity := by
    dsimp only [Uafter]
    omega
  obtain ⟨hfi_Ub, herase_Ua, hcur_mem_Ub, hcur_Ua, hcur_add_Ua⟩ :=
    node_submask_erase_info hS_lt hfi hcur_mem
  rw [ne_eq, hc.id_iff Uafter hUa_lt cur hcur_Ua (cur + 2 ^ fi.val) hcur_add_Ua]
  constructor
  · rintro ⟨a, ha⟩ heq
    have hcon := congrFun heq a
    rw [subfunAt_split_false x.function hUb_lt hfi_Ub herase_Ua hcur_mem_Ub a,
      subfunAt_split_true x.function hUb_lt hfi_Ub herase_Ua hcur_mem_Ub a] at hcon
    exact ha hcon
  · intro hne
    by_contra hnot
    dsimp only [IsNonRedSub] at hnot
    push Not at hnot
    apply hne
    funext a
    rw [subfunAt_split_false x.function hUb_lt hfi_Ub herase_Ua hcur_mem_Ub a,
      subfunAt_split_true x.function hUb_lt hfi_Ub herase_Ua hcur_mem_Ub a]
    exact hnot a

private theorem card_stampedNodeIds_le (x : MCSP.Instance) (mem0 : ℕ → ℕ) {S' : ℕ}
    (hS'_lt : S' < 2 ^ x.arity) (fi : Fin x.arity) (d : Data 28) :
    (stampedNodeIds x mem0 S' fi (nodeProcessed S' d)).card ≤ 2 ^ x.arity := by
  calc (stampedNodeIds x mem0 S' fi (nodeProcessed S' d)).card
      ≤ (nodeProcessed S' d).card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
    _ ≤ (submaskSet S').card := by
        dsimp only [nodeProcessed]
        split_ifs
        · exact le_rfl
        · exact Finset.card_filter_le _ _
    _ = 2 ^ (maskToFinset (n := x.arity) S').card := card_submaskSet hS'_lt
    _ ≤ 2 ^ x.arity := Nat.pow_le_pow_right Nat.two_pos
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin x.arity))

/-! ### Inner submask loop execution (`nodeCheckCountCode`, `nodeSubStepCode`, `nodeInnerBody`) -/

private theorem nodeCheckPost_keep (x : MCSP.Instance) {mem0 : ℕ → ℕ} {S epoch best : ℕ}
    {fi : Fin x.arity} {d y : Data 28} (hInv : NodeInnerInv x mem0 S fi epoch best d)
    (hdDone : d.regs rDone = 1)
    (hr : ∀ r, r = rU ∨ r = rS ∨ r = rRowU ∨ r = rBitJ ∨ r = rRowUp ∨ r = rTmp4 ∨
        r = rEpoch ∨ r = rSub ∨ r = rDone ∨ r = rNextId → y.regs r = d.regs r)
    (hSt : y.regs rStamp = d.regs rStamp) (hm : y.mem = d.mem) {P' : Finset ℕ}
    (hst_eq : stampedNodeIds x mem0 (S - 2 ^ fi.val) fi P' =
      stampedNodeIds x mem0 (S - 2 ^ fi.val) fi (nodeProcessed (S - 2 ^ fi.val) d)) :
    NodeCheckPost x mem0 S epoch best (d.regs rStamp) fi P' y where
  rU_eq := (hr rU (by simp)).trans hInv.rU_eq
  rS_eq := (hr rS (by simp)).trans hInv.rS_eq
  rRowU_eq := (hr rRowU (by simp)).trans hInv.rRowU_eq
  rBitJ_eq := (hr rBitJ (by simp)).trans hInv.rBitJ_eq
  rRowUp_eq := (hr rRowUp (by simp)).trans hInv.rRowUp_eq
  rTmp4_eq := (hr rTmp4 (by simp)).trans hInv.rTmp4_eq
  rEpoch_eq := (hr rEpoch (by simp)).trans hInv.rEpoch_eq
  rSub_eq := (hr rSub (by simp)).trans hInv.rSub_eq
  rDone_eq := (hr rDone (by simp)).trans hdDone
  rStamp_eq := hSt
  rNextId_eq := (hr rNextId (by simp)).trans (by rw [hInv.rNextId_eq, hst_eq])
  stamp_spec := fun key hkey => by simpa only [hm, hst_eq] using hInv.stamp_spec key hkey
  frame := fun a ha => hm ▸ hInv.frame a ha

/-- First half of `nodeInnerBody`: checks non-redundancy of submask `rStamp` and deduplicates its
canonical ID via `stampTable` at `epoch`. -/
private theorem exec_nodeCheckCountCode (x : MCSP.Instance) {w S epoch best : ℕ}
    {fi : Fin x.arity} {mem0 memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    (hfi : fi ∈ maskToFinset (n := x.arity) S)
    (hc : CanonUpTo x (2 ^ x.arity) memId)
    (hmem_id : ∀ a, idBase x.arity ≤ a → a < stampBase x.arity → mem0 a = memId a)
    {d : Data 28}
    (hInv : NodeInnerInv x mem0 S fi epoch best d) (hdDone : d.regs rDone = 1) :
    ∃ y, ExecWithin w nodeCheckCountCode d y 14 ∧ BaseRegs x y ∧
      NodeCheckPost x mem0 S epoch best (d.regs rStamp) fi
        (insert (d.regs rStamp) (nodeProcessed (S - 2 ^ fi.val) d)) y := by
  set S' := S - 2 ^ fi.val
  set cur := d.regs rStamp
  set P' := insert cur (nodeProcessed S' d)
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  let Uafter := 2 ^ x.arity - 1 - S
  let Ubefore := 2 ^ x.arity - 1 - S'
  have hS'_lt : S' < 2 ^ x.arity := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  have hcur_mem : cur ∈ submaskSet S' := hInv.rStamp_mem hdDone
  have hcur_lt : cur < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS'_lt).mp hcur_mem).1
  obtain ⟨_, _, hcur_Ub, _, hcur_add_Ua⟩ := node_submask_erase_info hS_lt hfi hcur_mem
  have hcur_add_lt : cur + 2 ^ fi.val < 2 ^ x.arity :=
    ((mem_submaskSet_iff_subset (by omega : 2 ^ x.arity - 1 - Uafter < 2 ^ x.arity)).mp
      hcur_add_Ua).1
  have hUb_sh := obdd_shift_add_lt_four_pow (by omega : Ubefore < 2 ^ x.arity) hcur_lt
  have hUa_sh := obdd_shift_add_lt_four_pow (by omega : Uafter < 2 ^ x.arity) hcur_lt
  have hUa_sh1 := obdd_shift_add_lt_four_pow (by omega : Uafter < 2 ^ x.arity) hcur_add_lt
  have hmem_at (U t : ℕ) (hlt : U <<< x.arity + t < 4 ^ x.arity) :
      d.mem (idBase x.arity + (U <<< x.arity) + t) = mem0 (idBase x.arity + (U <<< x.arity) + t) :=
    hInv.frame _ (by wram_omega)
  have hmem_a0 := hmem_at Uafter cur hUa_sh
  have hmem_a1 : d.mem (idBase x.arity + (Uafter <<< x.arity) + cur + 2 ^ fi.val) =
      mem0 (idBase x.arity + (Uafter <<< x.arity) + (cur + 2 ^ fi.val)) :=
    add_assoc (idBase x.arity + (Uafter <<< x.arity)) cur (2 ^ fi.val) ▸
      hmem_at Uafter (cur + 2 ^ fi.val) hUa_sh1
  have hmem_ab := hmem_at Ubefore cur hUb_sh
  have hid_eq (U t : ℕ) (hlt : U <<< x.arity + t < 4 ^ x.arity) :
      mem0 (idBase x.arity + (U <<< x.arity) + t) = memId (idBase x.arity + (U <<< x.arity) + t) :=
    hmem_id _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (by wram_omega)
  dsimp only [Uafter, Ubefore, S', cur] at hmem_a0 hmem_a1 hmem_ab
  set idCur := mem0 (idBase x.arity + ((2 ^ x.arity - 1 - (S - 2 ^ fi.val)) <<< x.arity) +
    d.regs rStamp)
  have hidCur_lt : idCur < 2 ^ x.arity := by
    change mem0 (idBase x.arity + (Ubefore <<< x.arity) + cur) < 2 ^ x.arity
    rw [hid_eq Ubefore cur hUb_sh]
    exact hc.id_lt Ubefore (by omega) cur hcur_Ub (Fin.pos fi)
  have hcard_le := card_stampedNodeIds_le x mem0 hS'_lt fi d
  dsimp only [S'] at hcard_le
  have hf_next1 : Fits w (d.regs rNextId + 1) := hInv.rNextId_eq ▸ obdd_addr_fits hw (by omega)
  have hnr_iff : IsNonRedSub x S' fi cur ↔
      mem0 (idBase x.arity + (Uafter <<< x.arity) + cur) ≠
        mem0 (idBase x.arity + (Uafter <<< x.arity) + (cur + 2 ^ fi.val)) :=
    (isNonRedSub_iff_id_ne x hS_lt hfi hc hcur_mem).trans
      (by rw [hid_eq Uafter cur hUa_sh, hid_eq Uafter (cur + 2 ^ fi.val) hUa_sh1])
  dsimp only [Uafter, S', cur] at hnr_iff
  have hdb := hInv.base
  wram_exec [nodeCheckCountCode, obdd_addr_fits hw, hInv.rRowUp_eq, hInv.rBitJ_eq, hInv.rTmp4_eq,
    hdb.stampB, hdb.one, hInv.rEpoch_eq, hmem_a0, hmem_a1, hmem_ab]
  · refine ⟨by regs_frame, ?_⟩
    apply nodeCheckPost_keep x hInv hdDone
    · rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp
    · wram_simp
    · rfl
    · simp only [stampedNodeIds, P', S', cur, Finset.filter_insert,
        ite_eq_right (fun h => hnr_iff.mp h ‹_›)]
  · refine ⟨by regs_frame, ?_⟩
    apply nodeCheckPost_keep x hInv hdDone
    · rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> wram_simp
    · wram_simp
    · rfl
    · simp only [stampedNodeIds, P', S', cur, Finset.filter_insert,
        ite_eq_left (hnr_iff.mpr ‹_›), Finset.image_insert]
      exact Finset.insert_eq_of_mem
        ((hInv.stamp_spec idCur (lt_of_lt_of_le hidCur_lt h24)).1.mp ‹_›)
  · have hid_notmem : idCur ∉ stampedNodeIds x mem0 S' fi (nodeProcessed S' d) :=
      fun h => ‹¬d.mem (stampBase x.arity + idCur) = epoch›
        ((hInv.stamp_spec idCur (lt_of_lt_of_le hidCur_lt h24)).1.mpr h)
    have hst_ins : stampedNodeIds x mem0 S' fi P' =
        insert idCur (stampedNodeIds x mem0 S' fi (nodeProcessed S' d)) := by
      dsimp only [stampedNodeIds, P', S', cur]
      rw [Finset.filter_insert, ite_eq_left (hnr_iff.mpr ‹_›), Finset.image_insert]
    dsimp only [S'] at hst_ins hid_notmem
    refine ⟨by regs_frame,
      { rU_eq := by wram_simp [hInv.rU_eq], rS_eq := by wram_simp [hInv.rS_eq]
        rRowU_eq := by wram_simp [hInv.rRowU_eq], rBitJ_eq := by wram_simp [hInv.rBitJ_eq]
        rRowUp_eq := by wram_simp [hInv.rRowUp_eq], rTmp4_eq := by wram_simp [hInv.rTmp4_eq]
        rEpoch_eq := by wram_simp [hInv.rEpoch_eq], rSub_eq := by wram_simp [hInv.rSub_eq]
        rDone_eq := by wram_simp [hdDone], rStamp_eq := by wram_simp [cur]
        rNextId_eq := by
          wram_simp [hInv.rNextId_eq, hst_ins, Finset.card_insert_of_notMem hid_notmem]
        stamp_spec := fun key hkey => by
          by_cases hkeq : key = idCur
          · subst hkeq
            update_simp
            exact ⟨by simp [hst_ins], le_rfl⟩
          · update_simp
            rw [hst_ins, Finset.mem_insert]
            exact ⟨(hInv.stamp_spec key hkey).1.trans (or_iff_right hkeq).symm,
              (hInv.stamp_spec key hkey).2⟩
        frame := fun a ha => by update_simp using hInv.frame a ha }⟩

/-- Second half of `nodeInnerBody`: advances `rStamp` to the next submask of `rS`. -/
private theorem exec_nodeSubStepCode (x : MCSP.Instance) {w S : ℕ} {fi : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity) {d : Data 28}
    (hb : BaseRegs x d) (hdS : d.regs rS = S - 2 ^ fi.val) (hdDone : d.regs rDone = 1)
    (hcur : d.regs rStamp ∈ submaskSet (S - 2 ^ fi.val)) :
    ∃ y, ExecWithin w nodeSubStepCode d y 4 ∧
      BaseRegs x y ∧
      y.regs rU = d.regs rU ∧ y.regs rS = S - 2 ^ fi.val ∧ y.regs rRowU = d.regs rRowU ∧
      y.regs rBitJ = d.regs rBitJ ∧ y.regs rRowUp = d.regs rRowUp ∧
      y.regs rTmp4 = d.regs rTmp4 ∧ y.regs rEpoch = d.regs rEpoch ∧
      y.regs rSub = d.regs rSub ∧ y.regs rNextId = d.regs rNextId ∧
      y.mem = d.mem ∧
      y.regs rDone ≤ 1 ∧
      (y.regs rDone = 1 → y.regs rStamp ∈ submaskSet (S - 2 ^ fi.val)) ∧
      nodeProcessed (S - 2 ^ fi.val) y =
        insert (d.regs rStamp) (nodeProcessed (S - 2 ^ fi.val) d) ∧
      (if y.regs rDone = 0 then 0 else y.regs rStamp + 1) < d.regs rStamp + 1 := by
  set S' := S - 2 ^ fi.val
  set cur := d.regs rStamp
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hS'_lt : S' < 2 ^ x.arity := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  have hcur_lt : cur < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS'_lt).mp hcur).1
  have hand_le : (cur - 1) &&& S' ≤ S' := Nat.and_le_right
  wram_exec [nodeSubStepCode, obdd_addr_fits hw, hb.zero, hb.one, hdS]
  · have hcur0 : cur = 0 := ‹_›
    have hproc : nodeProcessed S' (d.set rDone 0) = insert cur (nodeProcessed S' d) := by
      dsimp only [nodeProcessed]
      rw [show (d.set rDone 0).regs rDone = 0 by wram_simp, ite_eq_left rfl,
        ite_eq_right (by omega : d.regs rDone ≠ 0)]
      simpa only [cur, hcur0] using submask_filter_step_zero (hcur0 ▸ hcur)
    exact ⟨by regs_frame, by wram_simp, by wram_simp [hdS, S'], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl, by wram_simp,
      fun h => by wram_simp at h, hproc, by wram_simp⟩
  · have hpos : 0 < cur := Nat.pos_of_ne_zero ‹_›
    obtain ⟨hstep_mem, hstep_lt, _⟩ := submask_step_spec hcur hpos
    have hproc : nodeProcessed S' ((d.set rStamp (cur - 1)).set rStamp ((cur - 1) &&& S')) =
        insert cur (nodeProcessed S' d) := by
      dsimp only [nodeProcessed]
      rw [show ((d.set rStamp (cur - 1)).set rStamp ((cur - 1) &&& S')).regs rDone = 1 by
          wram_simp [hdDone],
        show ((d.set rStamp (cur - 1)).set rStamp ((cur - 1) &&& S')).regs rStamp =
          (cur - 1) &&& S' by wram_simp,
        ite_eq_right (by decide), ite_eq_right (by omega : d.regs rDone ≠ 0)]
      exact submask_filter_step_pos hcur hpos
    refine ⟨by regs_frame, by wram_simp, by wram_simp [hdS, S'], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl,
      by wram_simp [hdDone], fun _ => by wram_simp [S', cur, hstep_mem], hproc, ?_⟩
    wram_simp [hdDone]
    exact Nat.succ_lt_succ hstep_lt

/-- Full execution of the `nodeInnerBody` submask loop computing `levelNodes`. -/
private theorem exec_nodeInnerLoop (x : MCSP.Instance) {w S epoch best : ℕ}
    {fi : Fin x.arity} {mem0 memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    (hfi : fi ∈ maskToFinset (n := x.arity) S)
    (hc : CanonUpTo x (2 ^ x.arity) memId)
    (hmem_id : ∀ a, idBase x.arity ≤ a → a < stampBase x.arity → mem0 a = memId a)
    {d0 : Data 28}
    (hInv0 : NodeInnerInv x mem0 S fi epoch best d0)
    (hd0_proc : nodeProcessed (S - 2 ^ fi.val) d0 = ∅) :
    ∃ y, ExecWithin w (.loop (.lt rZero rDone) nodeInnerBody) d0 y
        (2 ^ (maskToFinset (n := x.arity) (S - 2 ^ fi.val)).card * 20 + 2) ∧
      NodeInnerInv x mem0 S fi epoch best y ∧
      y.regs rDone = 0 ∧
      y.regs rNextId = levelNodes x.function (maskToFinset (n := x.arity) (S - 2 ^ fi.val)) fi := by
  set S' := S - 2 ^ fi.val
  have hS'_lt : S' < 2 ^ x.arity := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  let μ : Data 28 → ℕ := fun d => (submaskSet S' \ nodeProcessed S' d).card
  let I : Data 28 → Data 28 → Prop := fun s d => d = s ∧ NodeInnerInv x mem0 S fi epoch best d
  have hloop := ExecWithin.loop_invariant_state (w := w) (T := 18) (cond := .lt rZero rDone)
    (body := nodeInnerBody) I μ (s := d0) (x := d0) (by
      intro s d ⟨rfl, hInv⟩ hcond
      have hdDone : d.regs rDone = 1 := by
        simp only [Cond.holds_lt, hInv.base.zero] at hcond
        have := hInv.rDone_le
        omega
      have hcur_mem : d.regs rStamp ∈ submaskSet S' := hInv.rStamp_mem hdDone
      have hcur_not_proc : d.regs rStamp ∉ nodeProcessed S' d := by
        dsimp only [nodeProcessed]
        rw [ite_eq_right (by omega)]
        simp
      obtain ⟨y1, he1, hy1b, hP1⟩ :=
        exec_nodeCheckCountCode x hw hS_lt hfi hc hmem_id hInv hdDone
      have hy1_proc : nodeProcessed S' y1 = nodeProcessed S' d := by
        simp only [nodeProcessed, hP1.rDone_eq, hdDone, hP1.rStamp_eq]
      obtain ⟨y2, he2, hy2b, hy2U, hy2S, hy2RU, hy2BJ, hy2RUp, hy2T4, hy2Ep, hy2Sub, hy2Next,
        hy2Mem, hy2Done, hy2StMem, hy2Proc, _⟩ :=
        exec_nodeSubStepCode x hw hS_lt hy1b hP1.rS_eq hP1.rDone_eq (hP1.rStamp_eq ▸ hcur_mem)
      have hy2Proc' : nodeProcessed S' y2 = insert (d.regs rStamp) (nodeProcessed S' d) := by
        rw [hy2Proc, hP1.rStamp_eq, hy1_proc]
      have hInv2 : NodeInnerInv x mem0 S fi epoch best y2 :=
        { base := hy2b, rU_eq := hy2U.trans hP1.rU_eq, rS_eq := hy2S,
          rRowU_eq := hy2RU.trans hP1.rRowU_eq, rBitJ_eq := hy2BJ.trans hP1.rBitJ_eq,
          rRowUp_eq := hy2RUp.trans hP1.rRowUp_eq, rTmp4_eq := hy2T4.trans hP1.rTmp4_eq,
          rEpoch_eq := hy2Ep.trans hP1.rEpoch_eq, rSub_eq := hy2Sub.trans hP1.rSub_eq,
          rDone_le := hy2Done, rStamp_mem := hy2StMem,
          rNextId_eq := by rw [hy2Next, hP1.rNextId_eq, hy2Proc'],
          stamp_spec := fun key hkey => hy2Mem ▸ hy2Proc'.symm ▸ hP1.stamp_spec key hkey,
          frame := fun a ha => hy2Mem ▸ hP1.frame a ha }
      have hμ_lt : μ y2 < μ d := by
        dsimp only [μ]
        rw [hy2Proc']
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert _ _), fun heq => ?_⟩)
        have hmem_rhs : d.regs rStamp ∈ submaskSet S' \ nodeProcessed S' d :=
          Finset.mem_sdiff.mpr ⟨hcur_mem, hcur_not_proc⟩
        rw [← heq, Finset.mem_sdiff] at hmem_rhs
        exact hmem_rhs.2 (Finset.mem_insert_self _ _)
      exact ⟨y2, y2, (he1.seq he2), ⟨rfl, hInv2⟩, hμ_lt⟩) ⟨rfl, hInv0⟩
  obtain ⟨_, y, he, ⟨rfl, hInvY⟩, hexit⟩ := hloop
  have hyDone0 : y.regs rDone = 0 := by
    simp only [Cond.holds_lt, hInvY.base.zero] at hexit
    omega
  have hμ0 : μ d0 = 2 ^ (maskToFinset (n := x.arity) S').card := by
    dsimp only [μ]
    rw [hd0_proc, Finset.sdiff_empty]
    exact card_submaskSet hS'_lt
  have hprocY : nodeProcessed S' y = submaskSet S' := by simp [nodeProcessed, hyDone0]
  have hnextY : y.regs rNextId = levelNodes x.function (maskToFinset (n := x.arity) S') fi := by
    rw [hInvY.rNextId_eq, hprocY]
    exact card_stampedNodeIds_all x hc hmem_id hS'_lt fi
  exact ⟨y, hμ0 ▸ he, hInvY, hyDone0, hnextY⟩

/-! ### Middle and outer DP loops (`nodeMidBody`, `nodeOuterBody`, `nodeDPCode`) -/

private theorem exec_nodeMidSetupCode (x : MCSP.Instance) {w S epoch best : ℕ}
    {fi : Fin x.arity} {mem0 : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    {d : Data 28} (hb : BaseRegs x d) (hdU : d.regs rU = S)
    (hdRowU : d.regs rRowU = fi.val) (hdBitJ : d.regs rBitJ = 2 ^ fi.val)
    (hdEpoch : d.regs rEpoch = epoch) (hdSub : d.regs rSub = best)
    (hdMem : d.mem = mem0)
    (hstamp_lt : ∀ key < 4 ^ x.arity, mem0 (stampBase x.arity + key) < epoch) :
    ∃ y, ExecWithin w nodeMidSetupCode d y 10 ∧
      NodeInnerInv x mem0 S fi epoch best y ∧
      nodeProcessed (S - 2 ^ fi.val) y = ∅ := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  let S' := S - 2 ^ fi.val
  have hS'_lt : S' < 2 ^ x.arity := lt_of_le_of_lt (Nat.sub_le S _) hS_lt
  have hsh_lt (U : ℕ) (hU : U < 2 ^ x.arity) : U <<< x.arity < 4 ^ x.arity := by
    simpa only [Nat.add_zero] using obdd_shift_add_lt_four_pow hU (Nat.two_pow_pos x.arity)
  have hshUa := hsh_lt (2 ^ x.arity - 1 - S) (by omega)
  have hshUb := hsh_lt (2 ^ x.arity - 1 - S') (by omega)
  have hS'_self : S' ∈ submaskSet S' :=
    (mem_submaskSet_iff_subset hS'_lt).mpr ⟨hS'_lt, subset_rfl⟩
  wram_exec [nodeMidSetupCode, obdd_addr_fits hw, fits_zero w, hb.all, hb.n, hb.idB, hdU, hdBitJ]
  have hproc_empty (d' : Data 28) (h1 : d'.regs rDone = 1) (hst : d'.regs rStamp = S') :
      nodeProcessed S' d' = ∅ := Finset.ext fun s => by
    dsimp only [nodeProcessed]
    rw [h1, hst, ite_eq_right Nat.one_ne_zero]
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
    exact fun hs => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
  refine ⟨{
    base := by regs_frame, rU_eq := by wram_simp [hdU], rS_eq := by wram_simp [S']
    rRowU_eq := by wram_simp [hdRowU], rBitJ_eq := by wram_simp [hdBitJ]
    rRowUp_eq := by wram_simp, rTmp4_eq := by wram_simp [S']
    rEpoch_eq := by wram_simp [hdEpoch], rSub_eq := by wram_simp [hdSub]
    rDone_le := by wram_simp, rStamp_mem := fun _ => by wram_simp [S', hS'_self]
    rNextId_eq := by
      rw [hproc_empty _ (by wram_simp) (by wram_simp [S'])]
      wram_simp [stampedNodeIds, Finset.filter_empty, Finset.image_empty, Finset.card_empty]
    stamp_spec := fun key hkey => by
      rw [hproc_empty _ (by wram_simp) (by wram_simp [S'])]
      have := hstamp_lt key hkey
      simp only [Data.set_mem, hdMem, stampedNodeIds, Finset.filter_empty, Finset.image_empty,
        Finset.notMem_empty, iff_false]
      omega
    frame := fun _ _ => by simp only [Data.set_mem, hdMem] },
    hproc_empty _ (by wram_simp) (by wram_simp [S'])⟩

private theorem exec_nodeMidPostCode (x : MCSP.Instance) {w S epoch best : ℕ}
    {fi : Fin x.arity} {d : Data 28}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    (hb : BaseRegs x d) (hdU : d.regs rU = S) (hdS : d.regs rS = S - 2 ^ fi.val)
    (hdRowU : d.regs rRowU = fi.val) (hdBitJ : d.regs rBitJ = 2 ^ fi.val)
    (hdEpoch : d.regs rEpoch = epoch) (hepoch_fits : Fits w (epoch + 1))
    (hdSub : d.regs rSub = best)
    (hdNext : d.regs rNextId =
      levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi)
    (hdp_val : d.mem (dpBase x.arity + (S - 2 ^ fi.val)) =
      nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi)) :
    ∃ y, ExecWithin w nodeMidPostCode d y 8 ∧
      BaseRegs x y ∧
      y.regs rU = S ∧ y.regs rRowU = fi.val + 1 ∧ y.regs rBitJ = 2 ^ fi.val ∧
      y.regs rEpoch = epoch + 1 ∧
      y.regs rSub = min (nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) +
        levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi) best ∧
      y.mem = d.mem := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hn2 : x.arity ≤ 2 ^ x.arity := Nat.lt_two_pow_self.le
  have hcand_lt := nodeDP_add_levelNodes_lt x.function (maskToFinset (n := x.arity) S) fi
  wram_exec [nodeMidPostCode, obdd_addr_fits hw, hb.one, hb.dpB, hdEpoch, hdS, hdNext, hdSub,
    hdRowU, hdp_val]
  · exact ⟨by regs_frame, by wram_simp [hdU], by wram_simp, by wram_simp [hdBitJ], by wram_simp,
      by wram_simp [min_eq_left (le_of_lt ‹_›)], rfl⟩
  · exact ⟨by regs_frame, by wram_simp [hdU], by wram_simp, by wram_simp [hdBitJ], by wram_simp,
      by wram_simp [hdSub, min_eq_right (Nat.le_of_not_lt ‹_›)], rfl⟩

/-- Per-variable inner charge for `nodeMidBody`: `2 ^ (|S| - 1)` when `i ∈ S`, else `0`. -/
private def nodeMidCharge (n S i : ℕ) : ℕ :=
  if S.testBit i then 2 ^ ((maskToFinset (n := n) S).card - 1) else 0

/-- Per-mask charge for `nodeOuterBody`: `∑ v ∈ maskToFinset S, 2 ^ (|S| - 1)`. -/
private def nodeOuterCharge (n S : ℕ) : ℕ :=
  ∑ _ ∈ maskToFinset (n := n) S, 2 ^ ((maskToFinset (n := n) S).card - 1)

private theorem sum_nodeMidCharge_eq_nodeOuterCharge {n S : ℕ} :
    ∑ i ∈ Finset.range n, nodeMidCharge n S i = nodeOuterCharge n S := by
  dsimp only [nodeMidCharge, nodeOuterCharge]
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    if S.testBit i then 2 ^ ((maskToFinset (n := n) S).card - 1) else 0)]
  rw [← Finset.sum_filter]
  rfl

/-- Running minimum of `nodeDP(S \ {v}) + levelNodes(S \ {v}, v)` over `v ∈ S` with `v < i`. -/
private def nodeMinUpTo (x : MCSP.Instance) (S i : ℕ) : ℕ :=
  let F := (maskToFinset (n := x.arity) S).filter fun v : Fin x.arity => v.val < i
  if hF : F.Nonempty then
    F.inf' hF fun v =>
      nodeDP x.function ((maskToFinset (n := x.arity) S).erase v) +
        levelNodes x.function ((maskToFinset (n := x.arity) S).erase v) v
  else 2 ^ x.arity

/-- Outer subset-DP loop invariant for `nodeDPCode`. -/
private structure NodeOuterInv (x : MCSP.Instance) (memId : ℕ → ℕ) (rem S : ℕ)
    (d : Data 28) : Prop where
  sum_eq : S + rem = 2 ^ x.arity
  s_pos : 1 ≤ S
  base : BaseRegs x d
  rU_eq : d.regs rU = S
  rEpoch_le : d.regs rEpoch ≤ 2 ^ x.arity + 1 + (S - 1) * x.arity
  dp_eq : ∀ T < S, d.mem (dpBase x.arity + T) =
    nodeDP x.function (maskToFinset (n := x.arity) T)
  stamp_lt : ∀ key < 4 ^ x.arity, d.mem (stampBase x.arity + key) < d.regs rEpoch
  id_eq : ∀ a, idBase x.arity ≤ a → a < stampBase x.arity → d.mem a = memId a

/-- Middle loop invariant for `nodeMidBody` scanning candidate last variables `0..i` in `S`. -/
private structure NodeMidInv (x : MCSP.Instance) (memId : ℕ → ℕ) (S mrem i : ℕ)
    (y : Data 28) : Prop where
  sum_eq : i + mrem = x.arity
  base : BaseRegs x y
  rU_eq : y.regs rU = S
  rRowU_eq : y.regs rRowU = i
  rBitJ_eq : y.regs rBitJ = 2 ^ i
  rSub_eq : y.regs rSub = nodeMinUpTo x S i
  rEpoch_le : y.regs rEpoch ≤ 2 ^ x.arity + 1 + (S - 1) * x.arity + i
  dp_eq : ∀ T < S, y.mem (dpBase x.arity + T) =
    nodeDP x.function (maskToFinset (n := x.arity) T)
  stamp_lt : ∀ key < 4 ^ x.arity, y.mem (stampBase x.arity + key) < y.regs rEpoch
  id_eq : ∀ a, idBase x.arity ≤ a → a < stampBase x.arity → y.mem a = memId a

private theorem exec_nodeMidBody_zero (x : MCSP.Instance) {w S mrem i : ℕ} {memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity) (hi_lt : i < x.arity)
    (hbit : S.testBit i = false) {y : Data 28}
    (hy : NodeMidInv x memId S (mrem + 1) i y) :
    ∃ z, ExecWithin w nodeMidBody y z 4 ∧ NodeMidInv x memId S mrem (i + 1) z := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have h2i_add : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := (two_mul _).symm.trans (pow_succ' 2 i).symm
  have hand_le := Nat.and_le_left (n := S) (m := 2 ^ i)
  have h2i_le := Nat.pow_le_pow_right Nat.two_pos hi_lt
  have hn_lt := Nat.lt_two_pow_self (n := x.arity)
  have hf_and : Fits w (S &&& 2 ^ i) := obdd_addr_fits hw (by omega)
  have hf_2i1 : Fits w (2 ^ i + 2 ^ i) := obdd_addr_fits hw (by omega)
  have hf_i1 : Fits w (i + 1) := obdd_addr_fits hw (by omega)
  have hnotmem : (⟨i, hi_lt⟩ : Fin x.arity) ∉ maskToFinset (n := x.arity) S := by
    simp [maskToFinset, hbit]
  have hmin_eq : nodeMinUpTo x S (i + 1) = nodeMinUpTo x S i := by
    dsimp only [nodeMinUpTo]
    rw [finsetFilter_lt_succ_of_notMem (i := i) hi_lt hnotmem]
  have hand0 : S &&& 2 ^ i = 0 := by simp [Nat.and_two_pow, hbit]
  wram_exec * [nodeMidBody, obdd_addr_fits hw, hand0]
  exact
    { sum_eq := by
        have := hy.sum_eq
        omega
      base := by regs_frame, rU_eq := by wram_simp [hy.rU_eq], rRowU_eq := by wram_simp
      rBitJ_eq := by wram_simp [h2i_add], rSub_eq := by wram_simp [hy.rSub_eq, hmin_eq]
      rEpoch_le := by
        have := hy.rEpoch_le
        wram_simp
        omega
      dp_eq := hy.dp_eq
      stamp_lt := fun key hkey => by simpa [Data.set_mem, Data.set_regs] using hy.stamp_lt key hkey
      id_eq := hy.id_eq }

private theorem exec_nodeMidBody_one (x : MCSP.Instance) {w S mrem i : ℕ} {memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS1 : 1 ≤ S) (hS_lt : S < 2 ^ x.arity) (hi_lt : i < x.arity)
    (hbit : S.testBit i = true) (hc : CanonUpTo x (2 ^ x.arity) memId) {y : Data 28}
    (hy : NodeMidInv x memId S (mrem + 1) i y) :
    ∃ z, ExecWithin w nodeMidBody y z (20 * (nodeMidCharge x.arity S i + 1) + 4) ∧
      NodeMidInv x memId S mrem (i + 1) z := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  let fi : Fin x.arity := ⟨i, hi_lt⟩
  have h2i_add : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := (two_mul _).symm.trans (pow_succ' 2 i).symm
  have hand_le := Nat.and_le_left (n := S) (m := 2 ^ i)
  have h2i1_le := Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_of_lt hi_lt)
  have hand_ne : S &&& 2 ^ i ≠ 0 := by simp [Nat.and_two_pow, hbit]
  have hfi : fi ∈ maskToFinset (n := x.arity) S := by simp [maskToFinset, fi, hbit]
  have ⟨_, hmaskS'⟩ := maskToFinset_sub_two_pow hS_lt hfi
  have hcardS' : (maskToFinset (n := x.arity) (S - 2 ^ i)).card =
      (maskToFinset (n := x.arity) S).card - 1 :=
    hmaskS'.symm ▸ Finset.card_erase_of_mem hfi
  have hf_ep1 : Fits w (y.regs rEpoch + 1) := by
    have hmul : (S - 1) * x.arity + x.arity ≤ x.arity * 2 ^ x.arity := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hS1, mul_comm]
      exact Nat.mul_le_mul_left _ hS_lt.le
    have := hy.rEpoch_le
    exact obdd_epoch_fits hw (by omega)
  unfold nodeMidBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec * [obdd_addr_fits hw, hand_ne]
  wram_call (exec_nodeMidSetupCode x (fi := fi) (epoch := y.regs rEpoch) (best := nodeMinUpTo x S i)
      hw hS_lt (by regs_frame) (by wram_simp [hy.rU_eq]) (by wram_simp [hy.rRowU_eq, fi])
      (by wram_simp [hy.rBitJ_eq, fi]) (by wram_simp) (by wram_simp [hy.rSub_eq]) rfl hy.stamp_lt)
    with y1 ⟨hInv1, hproc1⟩
  wram_call (exec_nodeInnerLoop x hw hS_lt hfi hc hy.id_eq hInv1 hproc1)
    with y2 ⟨hInv2, _, hnext2⟩
  have hdp_y2 : y2.mem (dpBase x.arity + (S - 2 ^ fi.val)) =
      nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) := by
    rw [hInv2.frame _ (by wram_omega),
      hy.dp_eq (S - 2 ^ fi.val) (Nat.sub_lt (by omega) (Nat.two_pow_pos _)), hmaskS']
  wram_call (exec_nodeMidPostCode x hw hS_lt hInv2.base hInv2.rU_eq hInv2.rS_eq
      hInv2.rRowU_eq hInv2.rBitJ_eq hInv2.rEpoch_eq hf_ep1 hInv2.rSub_eq
      (hnext2.trans (hmaskS' ▸ rfl)) hdp_y2)
    with y3 ⟨hy3b, hy3U, hy3RU, hy3BJ, hy3Ep, hy3Sub, hy3Mem⟩
  wram_exec * [obdd_addr_fits hw]
  have hmin_next : min (nodeDP x.function ((maskToFinset (n := x.arity) S).erase fi) +
      levelNodes x.function ((maskToFinset (n := x.arity) S).erase fi) fi)
      (nodeMinUpTo x S i) = nodeMinUpTo x S (i + 1) := by
    dsimp only [nodeMinUpTo]
    rw [finsetFilter_lt_succ_of_mem (i := i) hi_lt hfi]
    exact (inf'_insert_dite fi _
      (fun v => nodeDP x.function ((maskToFinset (n := x.arity) S).erase v) +
        levelNodes x.function ((maskToFinset (n := x.arity) S).erase v) v)
      (2 ^ x.arity)
      (nodeDP_add_levelNodes_lt x.function (maskToFinset (n := x.arity) S) fi).le).symm
  refine ⟨by
      simp only [nodeMidCharge, fi, hbit, ↓reduceIte, ← hcardS']
      omega,
    { sum_eq := by
        have := hy.sum_eq
        omega
      base := by regs_frame, rU_eq := by wram_simp [hy3U], rRowU_eq := by wram_simp [hy3RU, fi]
      rBitJ_eq := by wram_simp [fi, h2i_add], rSub_eq := by wram_simp [hy3Sub, hmin_next]
      rEpoch_le := by
        have := hy.rEpoch_le
        wram_simp [hy3Ep]
        omega
      dp_eq := fun T hT => (congrFun hy3Mem _).trans ((hInv2.frame _ (by wram_omega)).trans
        (hy.dp_eq T hT))
      stamp_lt := fun key hkey => by
        have := (hInv2.stamp_spec key hkey).2
        wram_simp [hy3Mem, hy3Ep]
        omega
      id_eq := fun a ha1 ha2 => (congrFun hy3Mem _).trans ((hInv2.frame _ (by omega)).trans
        (hy.id_eq a ha1 ha2)) }⟩

private theorem exec_nodeOuterBody (x : MCSP.Instance) {w rem S : ℕ} {memId : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hc : CanonUpTo x (2 ^ x.arity) memId)
    {d : Data 28} (hd : NodeOuterInv x memId (rem + 1) S d) :
    ∃ z, ExecWithin w nodeOuterBody d z (20 * (nodeOuterCharge x.arity S + 1) + 26 * x.arity) ∧
      NodeOuterInv x memId rem (S + 1) z := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hS_lt : S < 2 ^ x.arity := by
    have := hd.sum_eq
    omega
  have hS_ne := maskToFinset_nonempty_of_pos hd.s_pos hS_lt
  unfold nodeOuterBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec * [obdd_addr_fits hw, fits_zero w]
  refine WP.name fun d2 hd2 => ?_
  have hd2_I : NodeMidInv x memId S x.arity 0 d2 := by
    subst hd2
    exact
      { sum_eq := by omega, base := by regs_frame, rU_eq := by wram_simp [hd.rU_eq]
        rRowU_eq := by wram_simp, rBitJ_eq := by wram_simp [Nat.pow_zero]
        rSub_eq := by wram_simp [nodeMinUpTo, Nat.not_lt_zero, Finset.filter_false,
          Finset.not_nonempty_empty, dite_false]
        rEpoch_le := by
          have := hd.rEpoch_le
          wram_simp
          omega
        dp_eq := hd.dp_eq
        stamp_lt := fun key hkey => by
          wram_simp
          exact hd.stamp_lt key hkey
        id_eq := hd.id_eq }
  have hmid_loop : ∃ z1, ExecWithin w (.loop (.lt rRowU rN) nodeMidBody) d2 z1
      (20 * iterationSum (· + 1) (nodeMidCharge x.arity S) x.arity 0 +
        (20 + 4 + 2) * x.arity + 2) ∧
      NodeMidInv x memId S 0 ((· + 1)^[x.arity] 0) z1 := by
    refine ExecWithin.loop_invariant_state_additive (C := 20) (D := 4)
      (NodeMidInv x memId S) (· + 1) (nodeMidCharge x.arity S)
      (fun i y hy => by
        simp only [Cond.holds_lt, hy.rRowU_eq, hy.base.n]
        have := hy.sum_eq
        omega)
      (fun mrem i y hy => ?_) hd2_I
    have hi_lt : i < x.arity := by
      have := hy.sum_eq
      omega
    refine ⟨by simpa only [Cond.holds_lt, hy.rRowU_eq, hy.base.n] using hi_lt, ?_⟩
    cases hbit : S.testBit i
    · obtain ⟨z, hz, hIz⟩ := exec_nodeMidBody_zero x hw hS_lt hi_lt hbit hy
      exact ⟨z, hz.mono (by
        dsimp only [nodeMidCharge]
        omega), hIz⟩
    · exact exec_nodeMidBody_one x hw hd.s_pos hS_lt hi_lt hbit hc hy
  wram_call hmid_loop with z1 hz1I
  have hiter_zero : (· + 1)^[x.arity] 0 = x.arity := by simp
  have hz1Sub := hiter_zero ▸ hz1I.rSub_eq
  have hz1Ep := hiter_zero ▸ hz1I.rEpoch_le
  have hsum_mid : iterationSum (· + 1) (nodeMidCharge x.arity S) x.arity 0 =
      nodeOuterCharge x.arity S := by
    rw [iterationSum_add_one]
    simpa only [Nat.zero_add] using sum_nodeMidCharge_eq_nodeOuterCharge
  have hmin_all : nodeMinUpTo x S x.arity = nodeDP x.function (maskToFinset (n := x.arity) S) := by
    have hfilt : ((maskToFinset (n := x.arity) S).filter
        fun v : Fin x.arity => v.val < x.arity) = maskToFinset (n := x.arity) S :=
      Finset.ext fun _ => by simp
    simp only [nodeMinUpTo, hfilt, dite_eq_left hS_ne]
    exact (nodeDP_eq_of_nonempty x.function hS_ne).symm
  wram_exec [obdd_addr_fits hw, hz1I.base.dpB, hz1I.base.one, hz1I.rU_eq, hz1Sub,
    hmin_all, hsum_mid]
  refine
    { sum_eq := by
        have := hd.sum_eq
        omega
      s_pos := by omega, base := by regs_frame, rU_eq := by wram_simp
      rEpoch_le := by
        have hmul_step : (S - 1) * x.arity + x.arity = S * x.arity := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hd.s_pos]
        wram_simp
        omega
      dp_eq := fun T hT => by
        by_cases hTS : T = S
        · subst hTS
          update_simp
        · update_simp using hz1I.dp_eq T (by omega)
      stamp_lt := fun key hkey => by update_simp using hz1I.stamp_lt key hkey
      id_eq := fun a ha1 ha2 => by update_simp using hz1I.id_eq a ha1 ha2 }

/-- Phase 2 execution for `PermOBDDReducedNodeMCSP` (`nodeDPCode`). -/
private theorem exec_nodeDPCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) {d0 : Data 28}
    (hb : BaseRegs x d0) (hc : CanonUpTo x (2 ^ x.arity) d0.mem) :
    ∃ y, ExecWithin w nodeDPCode d0 y
        (7 * x.arity * 3 ^ x.arity + (26 * x.arity + 22) * 2 ^ x.arity + 16) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ PermOBDDReducedNodeMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  set N := 2 ^ x.arity
  unfold nodeDPCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec * [obdd_addr_fits hw]
  refine WP.name fun d1 hd1 => ?_
  have hd1_I : NodeOuterInv x d0.mem (N - 1) 1 d1 := by
    subst hd1
    refine
      { sum_eq := by omega, s_pos := le_rfl, base := by regs_frame
        rU_eq := by wram_simp, rEpoch_le := by wram_simp [Nat.zero_mul, le_rfl]
        dp_eq := fun T hT => by
          obtain rfl : T = 0 := by omega
          simp only [Data.set_mem, Data.write_mem, Nat.add_zero, Function.update_self,
            maskToFinset_zero, nodeDP_empty]
        stamp_lt := fun key hkey => by
          update_simp
          have := hc.stamp_le key hkey
          omega
        id_eq := fun a ha1 ha2 => by update_simp }
  have hloop : ∃ z, ExecWithin w (.loop (.lt rU rTwoN) nodeOuterBody) d1 z
      (20 * iterationSum (· + 1) (nodeOuterCharge x.arity) (N - 1) 1 +
        (20 + (26 * x.arity) + 2) * (N - 1) + 2) ∧
      NodeOuterInv x d0.mem 0 ((· + 1)^[N - 1] 1) z :=
    ExecWithin.loop_invariant_state_additive (C := 20) (D := 26 * x.arity)
      (NodeOuterInv x d0.mem) (· + 1) (nodeOuterCharge x.arity)
      (fun S d hd => by
        simp only [Cond.holds_lt, hd.rU_eq, hd.base.twoN]
        have := hd.sum_eq
        omega)
      (fun rem S d hd => by
        have hS_lt : S < 2 ^ x.arity := by
          have := hd.sum_eq
          omega
        exact ⟨by simpa only [Cond.holds_lt, hd.rU_eq, hd.base.twoN] using hS_lt,
          exec_nodeOuterBody x hw hc hd⟩)
      hd1_I
  wram_call hloop with z hzI
  have hsum_out : 3 * iterationSum (· + 1) (nodeOuterCharge x.arity) (N - 1) 1 =
      x.arity * 3 ^ x.arity := by
    rw [iterationSum_add_one]
    have hch0 : nodeOuterCharge x.arity 0 = 0 := by simp [nodeOuterCharge, maskToFinset_zero]
    have hrange : ∑ i ∈ Finset.range (N - 1), nodeOuterCharge x.arity (1 + i) =
        ∑ S ∈ Finset.range N, nodeOuterCharge x.arity S := by
      conv_rhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ', hch0, Nat.add_zero]
      exact Finset.sum_congr rfl fun i _ => congrArg (nodeOuterCharge x.arity) (by omega)
    rw [hrange]
    exact sum_level_submasks_mul_three x.arity
  have h20_le : 20 * iterationSum (· + 1) (nodeOuterCharge x.arity) (N - 1) 1 ≤
      7 * x.arity * 3 ^ x.arity := by
    have : 7 * x.arity * 3 ^ x.arity = 7 * (x.arity * 3 ^ x.arity) := by ring
    omega
  have hlin_le : (20 + 26 * x.arity + 2) * (N - 1) ≤ (26 * x.arity + 22) * N := by
    rw [show 20 + 26 * x.arity + 2 = 26 * x.arity + 22 by omega]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
  have hdp_all : z.mem (dpBase x.arity + (2 ^ x.arity - 1)) = nodeDP x.function Finset.univ := by
    have hiter_eq : (· + 1)^[N - 1] 1 = N := by simp [Nat.add_sub_of_le h2n]
    rw [hzI.dp_eq (N - 1) (by omega), maskToFinset_all]
  wram_call (exec_dpDecisionCode x hw hzI.base hdp_all) with y ⟨hy1, hyiff⟩
  exact ⟨by omega, hy1, hyiff.trans (mem_permOBDDReducedNodeMCSP_iff_nodeDP_le x).symm⟩

end OBDDReg

/-- Structured Word-RAM decider for `PermOBDDReducedNodeMCSP`. -/
def permOBDDReducedNodeCode : Code .standard 28 :=
  ram[ ⟪OBDDReg.canonicalizeCode⟫; ⟪OBDDReg.nodeDPCode⟫ ]

/-- Structured execution bound for `permOBDDReducedNodeCode` (`≤ 80 * (n + 1) * 3 ^ n + 255`). -/
theorem permOBDDReducedNodeCode_exec (x : MCSP.Instance) {w : ℕ} (hw : 2 * x.arity + 4 ≤ w) :
    permOBDDReducedNodeCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ PermOBDDReducedNodeMCSP) (80 * (x.arity + 1) * 3 ^ x.arity + 255) := by
  obtain ⟨y1, he1, hb1, hc1⟩ := OBDDReg.exec_canonicalizeCode x hw
  obtain ⟨y2, he2, hle, hiff⟩ := OBDDReg.exec_nodeDPCode x hw hb1 hc1
  refine ⟨y2, (he1.seq he2).mono ?_, hle, hiff⟩
  have h23 : 2 ^ x.arity ≤ 3 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  calc 23 * 3 ^ x.arity + 29 * 2 ^ x.arity + 26 +
        (7 * x.arity * 3 ^ x.arity + (26 * x.arity + 22) * 2 ^ x.arity + 16)
      ≤ 23 * 3 ^ x.arity + 29 * 3 ^ x.arity + 26 +
        (7 * x.arity * 3 ^ x.arity + (26 * x.arity + 22) * 3 ^ x.arity + 16) := by gcongr
    _ = 33 * (x.arity * 3 ^ x.arity) + 74 * 3 ^ x.arity + 42 := by ring
    _ ≤ 80 * (x.arity * 3 ^ x.arity) + 80 * 3 ^ x.arity + 255 := by omega
    _ = 80 * (x.arity + 1) * 3 ^ x.arity + 255 := by ring

end Cslib.MCSP
