/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.PermOBDDAndAffineSubspace.OBDDProgram
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp

/-!
# Phase 1 OBDD Subcube Canonicalizer Execution Proof

Verifies `OBDDReg.canonicalizeCode`, the shared bottom-up subcube canonicalizer that visits all
`3 ^ n` subcubes `(U, sub)` in increasing order of free-variable mask `U = 0, …, 2 ^ n - 1` and
assigns canonical subfunction IDs in `idTable[U, sub]` alongside counts `countArr[U]` in
`23 * 3 ^ n + 29 * 2 ^ n + 26` Word-RAM instructions (`OBDDReg.exec_canonicalizeCode`).

## Main results

* `Cslib.MCSP.OBDDReg.exec_canonicalizeCode`: executes `canonicalizeCode` on `encodeMCSPWords x`
  within `23 * 3 ^ x.arity + 29 * 2 ^ x.arity + 26` steps and establishes `CanonUpTo x (2 ^ n)`.

## Implementation notes

Each positive mask `U` clears its lowest set bit `j` to reach `U' = U &&& (U - 1)` and hashes the
child-ID pair `(id[U', sub], id[U', sub + 2^j])` into the `4 ^ n`-entry timestamped table
`(stampTable, valTable)` stamped with `U + 1`. The named helper `canonNextState` models the
submask cursor transition `(sub, done) ↦ st'`, avoiding repeated inline `let` bindings in
specification statements, and `CanonInnerInv` splits processed-submask properties into named
fields (`proc_id_lt`, `proc_stamp_eq`, `proc_val_eq`).
-/

public section

namespace Cslib.MCSP.OBDDReg

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

attribute [local wram_arith] cntBase dpBase idBase stampBase valBase

/-! ### Canonicalization invariants -/

/-- Processed submask set during canonicalization at free-variable mask `U`. -/
private def canonProc (n U sub done : ℕ) : Finset ℕ :=
  if done = 1 then (submaskSet (2 ^ n - 1 - U)).filter (sub < ·)
  else submaskSet (2 ^ n - 1 - U)

/-- Next `(sub, done)` cursor state after processing submask `sub` of `2 ^ n - 1 - U`. -/
private def canonNextState (n U sub : ℕ) : ℕ × ℕ :=
  if sub = 0 then (0, 0) else ((sub - 1) &&& (2 ^ n - 1 - U), 1)

/-- Pair hash key `(id0 <<< n) + id1` for subcube `(U, t)` split along bit `bitJ`. -/
private def canonPairKey (n U' bitJ : ℕ) (mem0 : ℕ → ℕ) (t : ℕ) : ℕ :=
  (mem0 (idBase n + (U' <<< n) + t) <<< n) + mem0 (idBase n + (U' <<< n) + t + bitJ)

/-- Context for the inner subcube canonicalization loop at free-variable mask `U`. -/
private structure CanonInnerInv (x : MCSP.Instance) (U U' bitJ : ℕ) (d0 : Data 28)
    (sub done : ℕ) (d : Data 28) : Prop where
  base : BaseRegs x d
  rU_eq : d.regs rU = U
  rS_eq : d.regs rS = 2 ^ x.arity - 1 - U
  rRowU_eq : d.regs rRowU = idBase x.arity + (U <<< x.arity)
  rRowUp_eq : d.regs rRowUp = idBase x.arity + (U' <<< x.arity)
  rBitJ_eq : d.regs rBitJ = bitJ
  rStamp_eq : d.regs rStamp = U + 1
  rSub_eq : d.regs rSub = sub
  rDone_eq : d.regs rDone = done
  state_ok : done = 0 ∨ (done = 1 ∧ sub ∈ submaskSet (2 ^ x.arity - 1 - U))
  nextId_eq : d.regs rNextId =
    ((canonProc x.arity U sub done).image (subfunAt x.function U)).card
  proc_id_lt : ∀ t ∈ canonProc x.arity U sub done,
    d.mem (idBase x.arity + (U <<< x.arity) + t) < d.regs rNextId
  proc_stamp_eq : ∀ t ∈ canonProc x.arity U sub done,
    d.mem (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem t) = U + 1
  proc_val_eq : ∀ t ∈ canonProc x.arity U sub done,
    d.mem (valBase x.arity + canonPairKey x.arity U' bitJ d0.mem t) =
      d.mem (idBase x.arity + (U <<< x.arity) + t)
  stamp_back : ∀ key < 4 ^ x.arity,
    d.mem (stampBase x.arity + key) = U + 1 →
      ∃ t ∈ canonProc x.arity U sub done,
        canonPairKey x.arity U' bitJ d0.mem t = key ∧
        d.mem (valBase x.arity + key) = d.mem (idBase x.arity + (U <<< x.arity) + t)
  proc_iff : ∀ t₁ ∈ canonProc x.arity U sub done,
    ∀ t₂ ∈ canonProc x.arity U sub done,
      d.mem (idBase x.arity + (U <<< x.arity) + t₁) =
        d.mem (idBase x.arity + (U <<< x.arity) + t₂) ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂
  stamp_le : ∀ key < 4 ^ x.arity, d.mem (stampBase x.arity + key) ≤ U + 1
  frame : ∀ a, a < idBase x.arity + (U <<< x.arity) ∨
      (idBase x.arity + (U <<< x.arity) + 2 ^ x.arity ≤ a ∧ a < stampBase x.arity) →
    d.mem a = d0.mem a

/-- Outer loop invariant for `canonicalizeCode` at remaining count `rem` and current mask `U`. -/
private structure CanonOuterInv (x : MCSP.Instance) (rem U : ℕ) (d : Data 28) : Prop where
  sum_eq : U + rem = 2 ^ x.arity
  u_pos : 1 ≤ U
  base : BaseRegs x d
  rU_eq : d.regs rU = U
  canon : CanonUpTo x U d.mem

private theorem canonPairKey_spec (x : MCSP.Instance) {U U' : ℕ} {j : Fin x.arity}
    (hUlt : U < 2 ^ x.arity) (hjU : j ∈ maskToFinset (n := x.arity) U)
    (hU'_eq : U' = U - 2 ^ j.val)
    (hU'_mask : maskToFinset (n := x.arity) U' = (maskToFinset (n := x.arity) U).erase j)
    {mem0 : ℕ → ℕ} (hc : CanonUpTo x U mem0) :
    (∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' (2 ^ j.val) mem0 t < 4 ^ x.arity) ∧
    (∀ t₁ ∈ submaskSet (2 ^ x.arity - 1 - U), ∀ t₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' (2 ^ j.val) mem0 t₁ =
        canonPairKey x.arity U' (2 ^ j.val) mem0 t₂ ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂) := by
  have hn_pos : 0 < x.arity := Fin.pos j
  have hU_ge : 2 ^ j.val ≤ U := by
    by_contra hlt
    simp [maskToFinset, Nat.testBit_lt_two_pow (by omega : U < 2 ^ j.val)] at hjU
  have hU'_lt : U' < U := hU'_eq ▸ Nat.sub_lt (lt_of_lt_of_le (Nat.two_pow_pos j.val) hU_ge)
    (Nat.two_pow_pos j.val)
  have hU'_ltN : U' < 2 ^ x.arity := lt_trans hU'_lt hUlt
  refine ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  · obtain ⟨ht1, ht2⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask ht
    have h0lt := hc.id_lt U' hU'_lt t ht1 hn_pos
    have h1lt := hc.id_lt U' hU'_lt (t + 2 ^ j.val) ht2 hn_pos
    rw [← Nat.add_assoc] at h1lt
    exact obdd_shift_add_lt_four_pow h0lt h1lt
  · obtain ⟨ht₁a, ht₁b⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask ht₁
    obtain ⟨ht₂a, ht₂b⟩ := add_two_pow_mem_submaskSet_of_erase hUlt hU'_ltN hjU hU'_mask ht₂
    have h0b := hc.id_lt U' hU'_lt (t₁ + 2 ^ j.val) ht₁b hn_pos
    have h1b := hc.id_lt U' hU'_lt (t₂ + 2 ^ j.val) ht₂b hn_pos
    rw [← Nat.add_assoc] at h0b h1b
    simp only [Nat.shiftLeft_eq] at h0b h1b
    rw [subfunAt_eq_iff_split x.function hUlt hjU hU'_mask ht₁ ht₂,
      ← hc.id_iff U' hU'_lt t₁ ht₁a t₂ ht₂a,
      ← hc.id_iff U' hU'_lt (t₁ + 2 ^ j.val) ht₁b (t₂ + 2 ^ j.val) ht₂b,
      ← Nat.add_assoc, ← Nat.add_assoc]
    dsimp only [canonPairKey]
    simp only [Nat.shiftLeft_eq]
    refine ⟨fun heq => ⟨?_, ?_⟩, fun ⟨hL, hR⟩ => by rw [hL, hR]⟩
    · have hdiv := congrArg (· / 2 ^ x.arity) heq
      rwa [add_comm (mem0 _ * _), add_comm (mem0 _ * _),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt h0b, Nat.div_eq_of_lt h1b, zero_add, zero_add] at hdiv
    · have hmod := congrArg (· % 2 ^ x.arity) heq
      rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt h0b, Nat.mod_eq_of_lt h1b] at hmod

private theorem canonProc_step {n U sub : ℕ} (hsub : sub ∈ submaskSet (2 ^ n - 1 - U)) :
    ((canonNextState n U sub).2 = 0 ∨
      ((canonNextState n U sub).2 = 1 ∧
        (canonNextState n U sub).1 ∈ submaskSet (2 ^ n - 1 - U))) ∧
    canonProc n U (canonNextState n U sub).1 (canonNextState n U sub).2 =
      insert sub (canonProc n U sub 1) := by
  by_cases hsub0 : sub = 0
  · subst hsub0
    exact ⟨Or.inl (by simp [canonNextState]),
      by simpa [canonNextState, canonProc] using submask_filter_step_zero hsub⟩
  · have hpos : 0 < sub := Nat.pos_of_ne_zero hsub0
    exact ⟨Or.inr ⟨by simp [canonNextState, hsub0],
        by simp [canonNextState, hsub0, (submask_step_spec hsub hpos).1]⟩,
      by simpa [canonNextState, hsub0, canonProc] using submask_filter_step_pos hsub hpos⟩

/-! ### Inner submask step: cache hit and cache miss updates -/

private theorem canonInnerInv_hit (x : MCSP.Instance) {U U' bitJ sub : ℕ}
    (hUlt : U < 2 ^ x.arity) {d0 d d' : Data 28}
    (hInv : CanonInnerInv x U U' bitJ d0 sub 1 d)
    (hsubS : sub ∈ submaskSet (2 ^ x.arity - 1 - U))
    (hpairKey_lt : ∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' bitJ d0.mem t < 4 ^ x.arity)
    (hpairKey_iff : ∀ t₁ ∈ submaskSet (2 ^ x.arity - 1 - U),
      ∀ t₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
        canonPairKey x.arity U' bitJ d0.mem t₁ = canonPairKey x.arity U' bitJ d0.mem t₂ ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂)
    (hcur : d.mem (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) = U + 1)
    (hd'm : d'.mem = Function.update d.mem (idBase x.arity + (U <<< x.arity) + sub)
      (d.mem (valBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub)))
    (hd'b : BaseRegs x d') (hd'U : d'.regs rU = U) (hd'S : d'.regs rS = 2 ^ x.arity - 1 - U)
    (hd'RowU : d'.regs rRowU = idBase x.arity + (U <<< x.arity))
    (hd'RowUp : d'.regs rRowUp = idBase x.arity + (U' <<< x.arity))
    (hd'BitJ : d'.regs rBitJ = bitJ) (hd'Stamp : d'.regs rStamp = U + 1)
    (hd'Next : d'.regs rNextId = d.regs rNextId)
    (hd'Sub : d'.regs rSub = (canonNextState x.arity U sub).1)
    (hd'Done : d'.regs rDone = (canonNextState x.arity U sub).2) :
    CanonInnerInv x U U' bitJ d0 (canonNextState x.arity U sub).1
      (canonNextState x.arity U sub).2 d' := by
  have hS_lt : 2 ^ x.arity - 1 - U < 2 ^ x.arity :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
  have hsub_lt : sub < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  have hrowU_lt_st := obdd_row_lt_stampBase hUlt hsub_lt
  have hst_lt_val : stampBase x.arity < valBase x.arity := by
    have : 1 ≤ 4 ^ x.arity := Nat.one_le_pow _ _ (by decide)
    wram_omega
  obtain ⟨hstate', hproc_step⟩ := canonProc_step (n := x.arity) hsubS
  have hne_sub : ∀ t ∈ canonProc x.arity U sub 1, t ≠ sub := fun t ht h => by
    simp [canonProc, h] at ht
  obtain ⟨t0, ht0_proc, ht0_key, ht0_val⟩ := hInv.stamp_back _ (hpairKey_lt sub hsubS) hcur
  have hsf_eq : subfunAt x.function U sub = subfunAt x.function U t0 :=
    (hpairKey_iff sub hsubS t0 (Finset.filter_subset _ _ (by simpa [canonProc] using ht0_proc))).mp
      ht0_key.symm
  refine
    { base := hd'b, rU_eq := hd'U, rS_eq := hd'S, rRowU_eq := hd'RowU, rRowUp_eq := hd'RowUp
      rBitJ_eq := hd'BitJ, rStamp_eq := hd'Stamp, rSub_eq := hd'Sub, rDone_eq := hd'Done
      state_ok := hstate'
      nextId_eq := by
        rw [hd'Next, hInv.nextId_eq, hproc_step, Finset.image_insert,
          Finset.insert_eq_of_mem (hsf_eq ▸ Finset.mem_image_of_mem _ ht0_proc)]
      proc_id_lt := fun t ht => by
        rw [hd'Next]
        rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
        · update_simp [hd'm] using ht0_val ▸ hInv.proc_id_lt t0 ht0_proc
        · have := hne_sub t ht
          update_simp [hd'm] using hInv.proc_id_lt t ht
      proc_stamp_eq := fun t ht => by
        rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
        · update_simp [hd'm] using hcur
        · update_simp [hd'm] using hInv.proc_stamp_eq t ht
      proc_val_eq := fun t ht => by
        rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
        · update_simp [hd'm]
        · have := hne_sub t ht
          update_simp [hd'm] using hInv.proc_val_eq t ht
      stamp_back := fun key hkey hst => by
        update_simp [hd'm] at hst
        obtain ⟨t, ht, htk, htv⟩ := hInv.stamp_back key hkey hst
        have := hne_sub t ht
        exact ⟨t, hproc_step ▸ Finset.mem_insert_of_mem ht, htk, by update_simp [hd'm] using htv⟩
      proc_iff := fun t₁ ht₁ t₂ ht₂ => by
        rcases Finset.mem_insert.mp (hproc_step ▸ ht₁) with rfl | ht₁ <;>
          rcases Finset.mem_insert.mp (hproc_step ▸ ht₂) with rfl | ht₂
        · simp
        · have := hne_sub t₂ ht₂
          update_simp [hd'm]
          rw [ht0_val, hsf_eq]
          exact hInv.proc_iff t0 ht0_proc t₂ ht₂
        · have := hne_sub t₁ ht₁
          update_simp [hd'm]
          rw [ht0_val, hsf_eq]
          exact hInv.proc_iff t₁ ht₁ t0 ht0_proc
        · have := hne_sub t₁ ht₁
          have := hne_sub t₂ ht₂
          update_simp [hd'm] using hInv.proc_iff t₁ ht₁ t₂ ht₂
      stamp_le := fun key hkey => by update_simp [hd'm] using hInv.stamp_le key hkey
      frame := fun a ha => by
        have : a ≠ idBase x.arity + (U <<< x.arity) + sub := by
          rcases ha with h1 | ⟨h1, _⟩ <;> omega
        update_simp [hd'm] using hInv.frame a ha }

private theorem canonInnerInv_miss (x : MCSP.Instance) {U U' bitJ sub : ℕ}
    (hUlt : U < 2 ^ x.arity) {d0 d d' : Data 28}
    (hInv : CanonInnerInv x U U' bitJ d0 sub 1 d)
    (hsubS : sub ∈ submaskSet (2 ^ x.arity - 1 - U))
    (hpairKey_lt : ∀ t ∈ submaskSet (2 ^ x.arity - 1 - U),
      canonPairKey x.arity U' bitJ d0.mem t < 4 ^ x.arity)
    (hpairKey_iff : ∀ t₁ ∈ submaskSet (2 ^ x.arity - 1 - U),
      ∀ t₂ ∈ submaskSet (2 ^ x.arity - 1 - U),
        canonPairKey x.arity U' bitJ d0.mem t₁ = canonPairKey x.arity U' bitJ d0.mem t₂ ↔
          subfunAt x.function U t₁ = subfunAt x.function U t₂)
    (hcur_ne : d.mem (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) ≠ U + 1)
    (hd'm : d'.mem =
      Function.update
        (Function.update
          (Function.update d.mem
            (stampBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) (U + 1))
          (valBase x.arity + canonPairKey x.arity U' bitJ d0.mem sub) (d.regs rNextId))
        (idBase x.arity + (U <<< x.arity) + sub) (d.regs rNextId))
    (hd'b : BaseRegs x d') (hd'U : d'.regs rU = U) (hd'S : d'.regs rS = 2 ^ x.arity - 1 - U)
    (hd'RowU : d'.regs rRowU = idBase x.arity + (U <<< x.arity))
    (hd'RowUp : d'.regs rRowUp = idBase x.arity + (U' <<< x.arity))
    (hd'BitJ : d'.regs rBitJ = bitJ) (hd'Stamp : d'.regs rStamp = U + 1)
    (hd'Next : d'.regs rNextId = d.regs rNextId + 1)
    (hd'Sub : d'.regs rSub = (canonNextState x.arity U sub).1)
    (hd'Done : d'.regs rDone = (canonNextState x.arity U sub).2) :
    CanonInnerInv x U U' bitJ d0 (canonNextState x.arity U sub).1
      (canonNextState x.arity U sub).2 d' := by
  set keyS := canonPairKey x.arity U' bitJ d0.mem sub
  have hS_lt : 2 ^ x.arity - 1 - U < 2 ^ x.arity :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
  have hrow_lt (t : ℕ) (ht : t ∈ submaskSet (2 ^ x.arity - 1 - U)) :=
    obdd_row_lt_stampBase hUlt ((mem_submaskSet_iff_subset hS_lt).mp ht).1
  have hsub_lt : sub < 2 ^ x.arity := ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1
  have hrowU_lt_st := hrow_lt sub hsubS
  have hst_lt_val (k : ℕ) (hk : k < 4 ^ x.arity) : stampBase x.arity + k < valBase x.arity := by
    wram_omega
  have hstS_lt_val := hst_lt_val keyS (hpairKey_lt sub hsubS)
  obtain ⟨hstate', hproc_step⟩ := canonProc_step (n := x.arity) hsubS
  have hproc_sub {t : ℕ} (ht : t ∈ canonProc x.arity U sub 1) :
      t ∈ submaskSet (2 ^ x.arity - 1 - U) ∧ t ≠ sub := by
    simp only [canonProc, ↓reduceIte, Finset.mem_filter] at ht
    exact ⟨ht.1, ne_of_gt ht.2⟩
  have hsf_notmem : subfunAt x.function U sub ∉
      (canonProc x.arity U sub 1).image (subfunAt x.function U) := fun hmem => by
    obtain ⟨t0, ht0_proc, ht0_eq⟩ := Finset.mem_image.mp hmem
    dsimp only [keyS] at hcur_ne
    exact hcur_ne (((hpairKey_iff t0 (hproc_sub ht0_proc).1 sub hsubS).mpr ht0_eq) ▸
      hInv.proc_stamp_eq t0 ht0_proc)
  have hread_proc {t : ℕ} (ht : t ∈ canonProc x.arity U sub 1) :
      d'.mem (idBase x.arity + (U <<< x.arity) + t) =
        d.mem (idBase x.arity + (U <<< x.arity) + t) := by
    have := hrow_lt t (hproc_sub ht).1
    have := (hproc_sub ht).2
    update_simp [hd'm]
  refine
    { base := hd'b, rU_eq := hd'U, rS_eq := hd'S, rRowU_eq := hd'RowU, rRowUp_eq := hd'RowUp
      rBitJ_eq := hd'BitJ, rStamp_eq := hd'Stamp, rSub_eq := hd'Sub, rDone_eq := hd'Done
      state_ok := hstate'
      nextId_eq := by
        rw [hd'Next, hproc_step, Finset.image_insert, Finset.card_insert_of_notMem hsf_notmem,
          hInv.nextId_eq]
      proc_id_lt := fun t ht => by
        rw [hd'Next]
        rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
        · update_simp [hd'm] using Nat.lt_succ_self _
        · exact hread_proc ht ▸ Nat.lt_succ_of_lt (hInv.proc_id_lt t ht)
      proc_stamp_eq := fun t ht => by
        rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
        · update_simp [hd'm]
        · have : canonPairKey x.arity U' bitJ d0.mem t ≠ keyS := fun h =>
            hcur_ne (h ▸ hInv.proc_stamp_eq t ht)
          have := hst_lt_val _ (hpairKey_lt t (hproc_sub ht).1)
          update_simp [hd'm] using hInv.proc_stamp_eq t ht
      proc_val_eq := fun t ht => by
        rcases Finset.mem_insert.mp (hproc_step ▸ ht) with rfl | ht
        · update_simp [hd'm]
        · have : canonPairKey x.arity U' bitJ d0.mem t ≠ keyS := fun h =>
            hcur_ne (h ▸ hInv.proc_stamp_eq t ht)
          have := hst_lt_val _ (hpairKey_lt t (hproc_sub ht).1)
          rw [hread_proc ht]
          update_simp [hd'm] using hInv.proc_val_eq t ht
      stamp_back := fun key hkey hst => by
        have := hst_lt_val key hkey
        by_cases hkeq : key = keyS
        · subst hkeq
          exact ⟨sub, hproc_step ▸ Finset.mem_insert_self _ _, rfl, by update_simp [hd'm]⟩
        · update_simp [hd'm] at hst
          obtain ⟨t, ht, htk, htv⟩ := hInv.stamp_back key hkey hst
          exact ⟨t, hproc_step ▸ Finset.mem_insert_of_mem ht, htk,
            by
              rw [hread_proc ht]
              update_simp [hd'm] using htv⟩
      proc_iff := fun t₁ ht₁ t₂ ht₂ => by
        rcases Finset.mem_insert.mp (hproc_step ▸ ht₁) with rfl | ht₁ <;>
          rcases Finset.mem_insert.mp (hproc_step ▸ ht₂) with rfl | ht₂
        · simp
        · rw [hread_proc ht₂]
          update_simp [hd'm]
          exact ⟨fun h => absurd h (ne_of_gt (hInv.proc_id_lt t₂ ht₂)),
            fun h => absurd (h ▸ Finset.mem_image_of_mem _ ht₂) hsf_notmem⟩
        · rw [hread_proc ht₁]
          update_simp [hd'm]
          exact ⟨fun h => absurd h (ne_of_lt (hInv.proc_id_lt t₁ ht₁)),
            fun h => absurd (h.symm ▸ Finset.mem_image_of_mem _ ht₁) hsf_notmem⟩
        · exact hread_proc ht₁ ▸ hread_proc ht₂ ▸ hInv.proc_iff t₁ ht₁ t₂ ht₂
      stamp_le := fun key hkey => by
        have := hst_lt_val key hkey
        by_cases hkeq : key = keyS
        · subst hkeq
          update_simp [hd'm] using le_rfl
        · update_simp [hd'm] using hInv.stamp_le key hkey
      frame := fun a ha => by
        have : a < stampBase x.arity := by rcases ha with h1 | ⟨_, h2⟩ <;> omega
        have : a ≠ idBase x.arity + (U <<< x.arity) + sub := by
          rcases ha with h1 | ⟨h1, _⟩ <;> omega
        update_simp [hd'm] using hInv.frame a ha }

/-! ### Execution of inner and outer canonicalization blocks -/

/-- Standalone specification of `canonHashStoreCode` for a single subcube `(U, sub)`. -/
private theorem exec_canonHashStoreCode (x : MCSP.Instance) {w U U' sub : ℕ} {j : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    (hjU : j ∈ maskToFinset (n := x.arity) U)
    (hU'_eq : U' = U - 2 ^ j.val)
    (hU'_mask : maskToFinset (n := x.arity) U' = (maskToFinset (n := x.arity) U).erase j)
    {d0 d : Data 28} (hc : CanonUpTo x U d0.mem)
    (hInv : CanonInnerInv x U U' (2 ^ j.val) d0 sub 1 d) :
    ∃ m, ExecWithin w canonHashStoreCode d m 17 ∧
      BaseRegs x m ∧
      m.regs rU = U ∧ m.regs rS = 2 ^ x.arity - 1 - U ∧
      m.regs rRowU = idBase x.arity + (U <<< x.arity) ∧
      m.regs rRowUp = idBase x.arity + (U' <<< x.arity) ∧
      m.regs rBitJ = 2 ^ j.val ∧ m.regs rStamp = U + 1 ∧
      m.regs rSub = sub ∧ m.regs rDone = 1 ∧
      (∀ (d' : Data 28), d'.mem = m.mem →
        BaseRegs x d' → d'.regs rU = U → d'.regs rS = 2 ^ x.arity - 1 - U →
        d'.regs rRowU = idBase x.arity + (U <<< x.arity) →
        d'.regs rRowUp = idBase x.arity + (U' <<< x.arity) →
        d'.regs rBitJ = 2 ^ j.val → d'.regs rStamp = U + 1 →
        d'.regs rNextId = m.regs rNextId →
        d'.regs rSub = (canonNextState x.arity U sub).1 →
        d'.regs rDone = (canonNextState x.arity U sub).2 →
        CanonInnerInv x U U' (2 ^ j.val) d0 (canonNextState x.arity U sub).1
          (canonNextState x.arity U sub).2 d') := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  set N := 2 ^ x.arity
  set S := N - 1 - U
  have hU'_lt : U' < U := hU'_eq ▸ Nat.sub_lt (by omega) (Nat.two_pow_pos j.val)
  have hsubS : sub ∈ submaskSet S := (hInv.state_ok.resolve_left fun h => by omega).2
  have hsub_ltN : sub < N := ((mem_submaskSet_iff_subset (by omega : S < N)).mp hsubS).1
  obtain ⟨hpairKey_lt, hpairKey_iff⟩ := canonPairKey_spec x hUlt hjU hU'_eq hU'_mask hc
  obtain ⟨hsub1, hsub2⟩ :=
    add_two_pow_mem_submaskSet_of_erase hUlt (lt_trans hU'_lt hUlt) hjU hU'_mask hsubS
  have hsub_add_ltN : sub + 2 ^ j.val < N :=
    ((mem_submaskSet_iff_subset (by omega : N - 1 - U' < N)).mp hsub2).1
  have hread0 : d.mem (idBase x.arity + (U' <<< x.arity) + sub) =
      d0.mem (idBase x.arity + (U' <<< x.arity) + sub) :=
    hInv.frame _ (Or.inl (obdd_row_lt_of_lt hU'_lt hsub_ltN))
  have hread1 : d.mem (idBase x.arity + (U' <<< x.arity) + sub + 2 ^ j.val) =
      d0.mem (idBase x.arity + (U' <<< x.arity) + sub + 2 ^ j.val) :=
    hInv.frame _ (Or.inl (add_assoc (idBase x.arity + (U' <<< x.arity)) sub (2 ^ j.val) ▸
      obdd_row_lt_of_lt hU'_lt hsub_add_ltN))
  have hkey_lt : canonPairKey x.arity U' (2 ^ j.val) d0.mem sub < 4 ^ x.arity :=
    hpairKey_lt sub hsubS
  dsimp only [canonPairKey] at hkey_lt
  have hnext_lt : d.regs rNextId < N := by
    have hproc_ss : canonProc x.arity U sub 1 ⊂ submaskSet S :=
      (Finset.ssubset_iff_of_subset (by simp [canonProc, S, N])).mpr
        ⟨sub, hsubS, by simp [canonProc]⟩
    have h1 := (hInv.nextId_eq ▸ Finset.card_image_le.trans_lt (Finset.card_lt_card hproc_ss))
    rw [card_submaskSet (by omega : S < N)] at h1
    exact h1.trans_le (Nat.pow_le_pow_right Nat.two_pos
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin x.arity)))
  have hshU := obdd_shift_add_lt_four_pow hUlt hsub_ltN
  have hshU' := obdd_shift_add_lt_four_pow (lt_trans hU'_lt hUlt) hsub_ltN
  have hshU'1 := obdd_shift_add_lt_four_pow (lt_trans hU'_lt hUlt) hsub_add_ltN
  have hshId0 := obdd_shift_add_lt_four_pow (hc.id_lt U' hU'_lt sub hsub1 (Fin.pos j))
    (Nat.two_pow_pos x.arity)
  have hdb := hInv.base
  wram_exec [canonHashStoreCode, obdd_addr_fits hw, hInv.rRowUp_eq, hInv.rSub_eq, hInv.rBitJ_eq,
    hdb.n, hdb.stampB, hdb.valB, hInv.rStamp_eq, hInv.rRowU_eq, hdb.one, hread0, hread1]
  · exact ⟨by regs_frame, by wram_simp [hInv.rU_eq], by wram_simp [hInv.rS_eq, S, N],
      by wram_simp [hInv.rRowU_eq], by wram_simp [hInv.rRowUp_eq],
      by wram_simp [hInv.rBitJ_eq], by wram_simp [hInv.rStamp_eq],
      by wram_simp [hInv.rSub_eq], by wram_simp [hInv.rDone_eq],
      fun d' hd'm hd'b hd'U hd'S hd'RowU hd'RowUp hd'BitJ hd'Stamp hd'Next hd'Sub hd'Done =>
        canonInnerInv_hit x hUlt hInv hsubS hpairKey_lt hpairKey_iff ‹_›
          (by simpa only [Data.write_mem, Data.set_mem, canonPairKey] using hd'm) hd'b hd'U hd'S
          hd'RowU hd'RowUp hd'BitJ hd'Stamp (hd'Next.trans (by wram_simp)) hd'Sub hd'Done⟩
  · exact ⟨by regs_frame, by wram_simp [hInv.rU_eq], by wram_simp [hInv.rS_eq, S, N],
      by wram_simp [hInv.rRowU_eq], by wram_simp [hInv.rRowUp_eq],
      by wram_simp [hInv.rBitJ_eq], by wram_simp [hInv.rStamp_eq],
      by wram_simp [hInv.rSub_eq], by wram_simp [hInv.rDone_eq],
      fun d' hd'm hd'b hd'U hd'S hd'RowU hd'RowUp hd'BitJ hd'Stamp hd'Next hd'Sub hd'Done =>
        canonInnerInv_miss x hUlt hInv hsubS hpairKey_lt hpairKey_iff ‹_›
          (by simpa only [Data.write_mem, Data.set_mem, canonPairKey] using hd'm) hd'b hd'U hd'S
          hd'RowU hd'RowUp hd'BitJ hd'Stamp (hd'Next.trans (by wram_simp)) hd'Sub hd'Done⟩

/-- Standalone specification of `canonSubStepCode` advancing `(sub, 1)` to `canonNextState`. -/
private theorem exec_canonSubStepCode (x : MCSP.Instance) {w U U' sub : ℕ} {j : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hUlt : U < 2 ^ x.arity)
    {d0 m : Data 28} (hmb : BaseRegs x m)
    (hmU : m.regs rU = U) (hmS : m.regs rS = 2 ^ x.arity - 1 - U)
    (hmRowU : m.regs rRowU = idBase x.arity + (U <<< x.arity))
    (hmRowUp : m.regs rRowUp = idBase x.arity + (U' <<< x.arity))
    (hmBitJ : m.regs rBitJ = 2 ^ j.val) (hmStamp : m.regs rStamp = U + 1)
    (hmSub : m.regs rSub = sub) (hmDone : m.regs rDone = 1) (hsub_lt : sub < 2 ^ x.arity)
    (hlift : ∀ (d' : Data 28), d'.mem = m.mem →
      BaseRegs x d' → d'.regs rU = U → d'.regs rS = 2 ^ x.arity - 1 - U →
      d'.regs rRowU = idBase x.arity + (U <<< x.arity) →
      d'.regs rRowUp = idBase x.arity + (U' <<< x.arity) →
      d'.regs rBitJ = 2 ^ j.val → d'.regs rStamp = U + 1 →
      d'.regs rNextId = m.regs rNextId →
      d'.regs rSub = (canonNextState x.arity U sub).1 →
      d'.regs rDone = (canonNextState x.arity U sub).2 →
      CanonInnerInv x U U' (2 ^ j.val) d0 (canonNextState x.arity U sub).1
        (canonNextState x.arity U sub).2 d') :
    ∃ y, ExecWithin w canonSubStepCode m y 4 ∧
      CanonInnerInv x U U' (2 ^ j.val) d0 (canonNextState x.arity U sub).1
        (canonNextState x.arity U sub).2 y := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hand_le : (sub - 1) &&& (2 ^ x.arity - 1 - U) ≤ 2 ^ x.arity - 1 - U := Nat.and_le_right
  wram_exec * [canonSubStepCode, obdd_addr_fits hw]
  · exact hlift _ rfl (by regs_frame) (by wram_simp [hmU]) (by wram_simp [hmS])
      (by wram_simp [hmRowU]) (by wram_simp [hmRowUp]) (by wram_simp [hmBitJ])
      (by wram_simp [hmStamp]) (by wram_simp) (by wram_simp [canonNextState, ‹sub = 0›, hmSub])
      (by wram_simp [canonNextState, ‹sub = 0›, hmb.zero])
  · exact hlift _ rfl (by regs_frame) (by wram_simp [hmU]) (by wram_simp [hmS])
      (by wram_simp [hmRowU]) (by wram_simp [hmRowUp]) (by wram_simp [hmBitJ])
      (by wram_simp [hmStamp]) (by wram_simp) (by wram_simp [canonNextState, ‹¬sub = 0›])
      (by wram_simp [canonNextState, ‹¬sub = 0›, hmDone])

/-- Standalone specification of `canonOuterSetupCode` establishing `CanonInnerInv` at `(S, 1)`. -/
private theorem exec_canonOuterSetupCode (x : MCSP.Instance) {w U : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    {j : Fin x.arity} (hU'_eq : (U &&& (U - 1)) = U - 2 ^ j.val)
    (hbitJ_eq : U - (U &&& (U - 1)) = 2 ^ j.val)
    {d0 : Data 28} (hb : BaseRegs x d0) (hrU : d0.regs rU = U)
    (hc : CanonUpTo x U d0.mem) :
    ∃ d1, ExecWithin w canonOuterSetupCode d0 d1 12 ∧
      CanonInnerInv x U (U &&& (U - 1)) (2 ^ j.val) d0 (2 ^ x.arity - 1 - U) 1 d1 := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h4n : 1 ≤ 4 ^ x.arity := Nat.one_le_pow _ _ (by omega)
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  set S := 2 ^ x.arity - 1 - U
  set U' := U &&& (U - 1)
  have hU'_lt : U' < U := hU'_eq ▸ Nat.sub_lt hUpos (Nat.two_pow_pos j.val)
  have hshU : U <<< x.arity < 4 ^ x.arity := by
    simpa only [Nat.add_zero] using obdd_shift_add_lt_four_pow hUlt (Nat.two_pow_pos x.arity)
  have hshU' : U' <<< x.arity < 4 ^ x.arity := by
    simpa only [Nat.add_zero] using
      obdd_shift_add_lt_four_pow (lt_trans hU'_lt hUlt) (Nat.two_pow_pos x.arity)
  have hproc0 : canonProc x.arity U S 1 = ∅ := Finset.ext fun t => by
    simp only [canonProc, ↓reduceIte, Finset.mem_filter, Finset.notMem_empty, iff_false,
      not_and, not_lt]
    exact fun ht => mem_submaskSet_iff.mp ht ▸ Nat.and_le_right
  wram_exec * [canonOuterSetupCode, obdd_addr_fits hw, fits_zero w, hbitJ_eq]
  exact
    { base := by regs_frame
      rU_eq := by wram_simp [hrU], rS_eq := by wram_simp [S]
      rRowU_eq := by wram_simp, rRowUp_eq := by wram_simp [U']
      rBitJ_eq := by wram_simp [U', hbitJ_eq], rStamp_eq := by wram_simp
      rSub_eq := by wram_simp [S], rDone_eq := by wram_simp
      state_ok := Or.inr ⟨rfl, mem_submaskSet_iff.mpr (Nat.and_self S)⟩
      nextId_eq := by wram_simp [hproc0, Finset.image_empty, Finset.card_empty]
      proc_id_lt := fun _ h => by simp [hproc0] at h
      proc_stamp_eq := fun _ h => by simp [hproc0] at h
      proc_val_eq := fun _ h => by simp [hproc0] at h
      stamp_back := fun key hkey hst => by
        have := hc.stamp_le key hkey
        simp only [Data.set_mem] at hst
        omega
      proc_iff := fun _ h => by simp [hproc0] at h
      stamp_le := fun key hkey => (hc.stamp_le key hkey).trans (Nat.le_succ U)
      frame := fun _ _ => rfl }

/-- Standalone loop lemma for the inner submask loop of `canonOuterBody`. -/
private theorem exec_canonInnerLoop (x : MCSP.Instance) {w U U' : ℕ} {j : Fin x.arity}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    (hjU : j ∈ maskToFinset (n := x.arity) U)
    (hU'_eq : U' = U - 2 ^ j.val)
    (hU'_mask : maskToFinset (n := x.arity) U' = (maskToFinset (n := x.arity) U).erase j)
    {d0 d1 : Data 28} (hc : CanonUpTo x U d0.mem)
    (hd1 : CanonInnerInv x U U' (2 ^ j.val) d0 (2 ^ x.arity - 1 - U) 1 d1) :
    ∃ (st' : ℕ × ℕ) (z : Data 28),
      ExecWithin w (.loop (.lt rZero rDone) canonInnerBody) d1 z
        (2 ^ (x.arity - (maskToFinset (n := x.arity) U).card) * (21 + 2) + 2) ∧
      CanonInnerInv x U U' (2 ^ j.val) d0 st'.1 st'.2 z ∧ ¬Cond.Holds (.lt rZero rDone) z := by
  set S := 2 ^ x.arity - 1 - U
  have hS_lt : S < 2 ^ x.arity :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos x.arity) one_pos)
  let μ : ℕ × ℕ → ℕ := fun st => if st.2 = 1 then ((submaskSet S).filter (· ≤ st.1)).card else 0
  have hμ_init : μ (S, 1) = 2 ^ (x.arity - (maskToFinset (n := x.arity) U).card) := by
    dsimp only [μ]
    rw [ite_eq_left rfl, Finset.filter_true_of_mem fun t ht =>
        mem_submaskSet_iff.mp ht ▸ Nat.and_le_right,
      card_submaskSet hS_lt, maskToFinset_compl hUlt, Finset.card_compl, Fintype.card_fin]
  rw [← hμ_init]
  refine ExecWithin.loop_invariant_state (T := 21)
    (fun st d => CanonInnerInv x U U' (2 ^ j.val) d0 st.1 st.2 d) μ (s := (S, 1)) (x := d1) ?_ hd1
  rintro ⟨sub, done⟩ d hInv hcond
  have hdone1 : done = 1 ∧ sub ∈ submaskSet S := by
    simp only [Cond.holds_lt, hInv.base.zero, hInv.rDone_eq] at hcond
    exact hInv.state_ok.resolve_left (by omega)
  rcases hdone1 with ⟨rfl, hsubS⟩
  have hrem_dec : μ (canonNextState x.arity U sub) < μ (sub, 1) := by
    by_cases hsub0 : sub = 0
    · subst hsub0
      simp only [canonNextState, ↓reduceIte, μ]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨hsubS, le_rfl⟩⟩
    · simp only [canonNextState, hsub0, ↓reduceIte, μ]
      obtain ⟨_, hstep_lt, _⟩ := submask_step_spec hsubS (by omega)
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun t ht => ?_).mpr
        ⟨sub, Finset.mem_filter.mpr ⟨hsubS, le_rfl⟩,
          fun h => Nat.not_le.mpr hstep_lt (Finset.mem_filter.mp h).2⟩)
      obtain ⟨htS, htle⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨htS, htle.trans hstep_lt.le⟩
  obtain ⟨m, hm_exec, hmb, hmU, hmS, hmRowU, hmRowUp, hmBitJ, hmStamp, hmSub, hmDone, hlift⟩ :=
    exec_canonHashStoreCode x hw hUpos hUlt hjU hU'_eq hU'_mask hc hInv
  obtain ⟨y, hy_exec, hy_inv⟩ :=
    exec_canonSubStepCode x hw hUlt hmb hmU hmS hmRowU hmRowUp hmBitJ hmStamp hmSub hmDone
      ((mem_submaskSet_iff_subset hS_lt).mp hsubS).1 hlift
  exact ⟨_, y, hm_exec.seq hy_exec, hy_inv, hrem_dec⟩

/-- Execution of `canonOuterBody` for a single positive free-variable mask `U` (`1 ≤ U < 2 ^ n`).
-/
private theorem exec_canonOuterBody (x : MCSP.Instance) {w U : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hUpos : 1 ≤ U) (hUlt : U < 2 ^ x.arity)
    {d0 : Data 28} (hb : BaseRegs x d0) (hrU : d0.regs rU = U)
    (hc : CanonUpTo x U d0.mem) :
    ∃ y, ExecWithin w canonOuterBody d0 y
        (23 * 2 ^ (x.arity - (maskToFinset (n := x.arity) U).card) + 17) ∧
      BaseRegs x y ∧ y.regs rU = U + 1 ∧ CanonUpTo x (U + 1) y.mem := by
  have hn_pos : 0 < x.arity := by
    by_contra h0
    rw [show x.arity = 0 by omega, pow_zero] at hUlt
    omega
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  obtain ⟨j, hjU, hU'_eq, hbitJ_eq, hU'_mask⟩ := clear_lowest_bit (by omega) hUlt
  set N := 2 ^ x.arity
  set S := N - 1 - U
  unfold canonOuterBody
  refine (WP.seq ?_).exists_execWithin
  wram_call (exec_canonOuterSetupCode x hw hUpos hUlt hU'_eq hbitJ_eq hb hrU hc) with d1 hd1_inv
  obtain ⟨st', hinner'⟩ := exec_canonInnerLoop x hw hUpos hUlt hjU hU'_eq hU'_mask hc hd1_inv
  wram_call hinner' with z ⟨hInvZ, hstopZ⟩
  have hdone0 : st'.2 = 0 := by
    simp only [Cond.holds_lt, hInvZ.base.zero, hInvZ.rDone_eq] at hstopZ
    exact hInvZ.state_ok.resolve_right fun ⟨h, _⟩ => by omega
  have hproc_all : canonProc x.arity U st'.1 st'.2 = submaskSet S := by
    simp [canonProc, hdone0, S, N]
  have hcntU : z.regs rNextId = (subfunctions x.function (maskToFinset (n := x.arity) U)).card := by
    rw [hInvZ.nextId_eq, hproc_all, image_subfunAt_eq_subfunctions x.function hUlt]
  have hnext_leN : z.regs rNextId ≤ N := by
    rw [hInvZ.nextId_eq, hproc_all]
    exact (Finset.card_image_le.trans_eq (card_submaskSet (by omega : S < N))).trans
      (Nat.pow_le_pow_right Nat.two_pos
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin x.arity)))
  have hcntU_lt_row (V sub : ℕ) : cntBase x.arity + U < idBase x.arity + (V <<< x.arity) + sub :=
    lt_of_lt_of_le (by wram_omega : cntBase x.arity + U < idBase x.arity)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  wram_exec * [obdd_addr_fits hw]
  refine ⟨by regs_frame, by wram_simp, {
    cnt := fun V hV => by
      by_cases hVU : V = U
      · subst hVU
        update_simp [hcntU]
      · update_simp
        rw [hInvZ.frame _ (Or.inl (lt_of_lt_of_le (by wram_omega) (Nat.le_add_right _ _)))]
        exact hc.cnt V (by omega)
    id_lt := fun V hV sub hsub _ => by
      have := hcntU_lt_row V sub
      update_simp
      by_cases hVU : V = U
      · subst hVU
        exact lt_of_lt_of_le (hInvZ.proc_id_lt sub (hproc_all ▸ hsub)) hnext_leN
      · have hsub_lt := ((mem_submaskSet_iff_subset (by omega : N - 1 - V < N)).mp hsub).1
        rw [hInvZ.frame _ (Or.inl (obdd_row_lt_of_lt (by omega) hsub_lt))]
        exact hc.id_lt V (by omega) sub hsub hn_pos
    id_iff := fun V hV sub₁ hsub₁ sub₂ hsub₂ => by
      have := hcntU_lt_row V sub₁
      have := hcntU_lt_row V sub₂
      update_simp
      by_cases hVU : V = U
      · subst hVU
        exact hInvZ.proc_iff sub₁ (hproc_all ▸ hsub₁) sub₂ (hproc_all ▸ hsub₂)
      · have hlt₁ := ((mem_submaskSet_iff_subset (by omega : N - 1 - V < N)).mp hsub₁).1
        have hlt₂ := ((mem_submaskSet_iff_subset (by omega : N - 1 - V < N)).mp hsub₂).1
        rw [hInvZ.frame _ (Or.inl (obdd_row_lt_of_lt (by omega) hlt₁)),
          hInvZ.frame _ (Or.inl (obdd_row_lt_of_lt (by omega) hlt₂))]
        exact hc.id_iff V (by omega) sub₁ hsub₁ sub₂ hsub₂
    stamp_le := fun key hkey => by update_simp using hInvZ.stamp_le key hkey
    table_eq := fun t ht => by
      update_simp
      rw [hInvZ.frame _ (Or.inl (lt_of_lt_of_le (by wram_omega) (Nat.le_add_right _ _)))]
      exact hc.table_eq t ht }⟩

/-- Execution of the shared `canonicalizeCode` across all `3 ^ x.arity` subcubes. -/
theorem exec_canonicalizeCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) :
    ∃ y, ExecWithin w canonicalizeCode (.init (encodeMCSPWords x)) y
        (23 * 3 ^ x.arity + 29 * 2 ^ x.arity + 26) ∧
      BaseRegs x y ∧ CanonUpTo x (2 ^ x.arity) y.mem := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  unfold canonicalizeCode
  refine (WP.seq ?_).exists_execWithin
  wram_call (exec_setupCode x hw) with y1 ⟨hb1, hmem1⟩
  wram_call (exec_initU0Code x hw hb1 hmem1) with y2 ⟨hb2, hc2⟩
  wram_exec [obdd_fits_bound hw]
  refine WP.name fun d1 hd1 => ?_
  set N := 2 ^ x.arity
  let charge (U : ℕ) : ℕ := 2 ^ (x.arity - (maskToFinset (n := x.arity) U).card)
  have hloop : ∃ z,
      ExecWithin w (.loop (.lt rU rTwoN) canonOuterBody) d1 z
        (23 * iterationSum (· + 1) charge (N - 1) 1 + (23 + 17 + 2) * (N - 1) + 2) ∧
      CanonOuterInv x 0 ((· + 1)^[N - 1] 1) z := by
    subst hd1
    refine ExecWithin.loop_invariant_state_additive (C := 23) (D := 17)
      (CanonOuterInv x) (· + 1) charge
      (fun U d hI => by
        simp only [Cond.holds_lt, hI.rU_eq, hI.base.twoN]
        have := hI.sum_eq
        omega)
      (fun rem U d hI => ?_)
      ⟨by omega, le_rfl, by regs_frame, by wram_simp, by wram_simp [hc2]⟩
    have hsum := hI.sum_eq
    have hUlt : U < N := by omega
    obtain ⟨y, hy, hyb, hyU, hyc⟩ :=
      exec_canonOuterBody x hw hI.u_pos hUlt hI.base hI.rU_eq hI.canon
    exact ⟨by simpa only [Cond.holds_lt, hI.rU_eq, hI.base.twoN] using hUlt,
      y, hy.mono (by
        dsimp only [charge]
        omega),
      ⟨by omega, by omega, hyb, hyU, hyc⟩⟩
  wram_call hloop with z hzI
  have hsum_bound : iterationSum (· + 1) charge (N - 1) 1 + N = 3 ^ x.arity := by
    rw [iterationSum_add_one]
    have hsplit : ∑ U ∈ Finset.range N, charge U =
        charge 0 + ∑ i ∈ Finset.range (N - 1), charge (1 + i) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
      rw [add_comm]
      exact congrArg (charge 0 + ·) (Finset.sum_congr rfl fun i _ => congrArg charge (by omega))
    have hc0 : charge 0 = N := by simp [charge, maskToFinset_zero, N]
    have htot : ∑ U ∈ Finset.range N, charge U = 3 ^ x.arity := sum_two_pow_sub_card x.arity
    omega
  have h23 : 23 * iterationSum (· + 1) charge (N - 1) 1 + 23 * N = 23 * 3 ^ x.arity := by
    rw [← Nat.mul_add, hsum_bound]
  have hiter_eq : (· + 1)^[N - 1] 1 = N := by simp [Nat.add_sub_of_le h2n]
  dsimp only [N] at h23
  exact ⟨by omega, hzI.base, hiter_eq ▸ hzI.canon⟩

end Cslib.MCSP.OBDDReg
