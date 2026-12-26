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
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Heap
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.Nat.Bitwise

/-!
# Word-RAM `O((n + 1) * 3 ^ n)` Decider for Unknown-Order OBDD Width MCSP

Verifies Phase 2 of the unknown-order layered OBDD width decider (`OBDDReg.widthDPCode`) on top of
the canonicalized subcube counts from `OBDDCanonicalize`, and packages the complete structured
Word-RAM decider `permOBDDWidthCode` with its execution theorem `permOBDDWidthCode_exec`.

## Main definitions

* `Cslib.MCSP.permOBDDWidthCode`: structured 28-register Word-RAM decider for `PermOBDDWidthMCSP`.

## Main results

* `Cslib.MCSP.permOBDDWidthCode_exec`: structured execution bound (`≤ 64 * (n + 1) * 3 ^ n + 255`)
  at word width `w ≥ 2 * n + 4`.

## Implementation notes

The subset-DP loop invariants `WidthDPInv` and `WidthInnerInv` are packaged as documented
`Prop`-valued structures with named fields so outer and inner loop steps access `dpArr`,
`countArr`, and base registers directly without tuple projection chains.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BitString Cslib.WordRAM
open Cslib.MCSP.PermOBDDAndAffineSubspace

namespace OBDDReg

attribute [local wram_arith] cntBase dpBase idBase stampBase valBase

/-- Outer subset-DP invariant for `widthDPCode` after filling `dpArr[0..lim)`. -/
private structure WidthDPInv (x : MCSP.Instance) (lim : ℕ) (d : Data 28) : Prop where
  lim_pos : 1 ≤ lim
  base : BaseRegs x d
  rU_eq : d.regs rU = lim
  dp_eq : ∀ S < lim, d.mem (dpBase x.arity + S) =
    widthDP x.function (maskToFinset (n := x.arity) S)
  cnt_eq : ∀ U < 2 ^ x.arity, d.mem (cntBase x.arity + U) =
    (subfunctions x.function (maskToFinset (n := x.arity) U)).card

/-- Running minimum of `widthDP x.function (S.erase v)` over variables `v ∈ S` with `v < i`. -/
private def widthMinUpTo (x : MCSP.Instance) (S i : ℕ) : ℕ :=
  if h : ((maskToFinset (n := x.arity) S).filter fun v : Fin x.arity => v.val < i).Nonempty
  then ((maskToFinset (n := x.arity) S).filter fun v : Fin x.arity => v.val < i).inf' h
    fun v => widthDP x.function ((maskToFinset (n := x.arity) S).erase v)
  else 2 ^ x.arity + 1

/-- Inner loop invariant for `widthInnerBody` scanning candidate last variables `0..i` in `S`. -/
private structure WidthInnerInv (x : MCSP.Instance) (S : ℕ) (mem0 : ℕ → ℕ) (i : ℕ)
    (d : Data 28) : Prop where
  base : BaseRegs x d
  rU_eq : d.regs rU = S
  rRowU_eq : d.regs rRowU = i
  rRowUp_eq : d.regs rRowUp = 2 ^ i
  rSub_eq : d.regs rSub = widthMinUpTo x S i
  mem_eq : d.mem = mem0

private theorem exec_widthInnerBody (x : MCSP.Instance) {w S i : ℕ} {mem0 : ℕ → ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity) (hilt : i < x.arity)
    (hydp : ∀ T < S, mem0 (dpBase x.arity + T) = widthDP x.function (maskToFinset (n := x.arity) T))
    {d : Data 28} (hd : WidthInnerInv x S mem0 i d) :
    ∃ z, ExecWithin w widthInnerBody d z 11 ∧
      WidthInnerInv x S mem0 (i + 1) z ∧ z.regs rRowU = i + 1 := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  let fi : Fin x.arity := ⟨i, hilt⟩
  have h2i_lt : 2 ^ i < 2 ^ x.arity := Nat.pow_lt_pow_right Nat.one_lt_two hilt
  have h2i_add : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := (two_mul _).symm.trans (pow_succ' 2 i).symm
  have hand_le := Nat.and_le_left (n := S) (m := 2 ^ i)
  have hn_lt := Nat.lt_two_pow_self (n := x.arity)
  have h2i_le := Nat.pow_le_pow_right Nat.two_pos hilt
  have h2i_pos := Nat.two_pow_pos i
  have hbit1 : ¬S &&& 2 ^ i = 0 →
      d.mem (dpBase x.arity + (S - 2 ^ i)) =
        widthDP x.function ((maskToFinset (n := x.arity) S).erase fi) ∧
      widthMinUpTo x S (i + 1) =
        min (widthDP x.function ((maskToFinset (n := x.arity) S).erase fi))
          (widthMinUpTo x S i) := fun hc_bit => by
    have hmem : fi ∈ maskToFinset (n := x.arity) S := by
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, fi]
      cases h : S.testBit i
      · exact absurd (by simp [Nat.and_two_pow, h]) hc_bit
      · rfl
    refine ⟨by rw [hd.mem_eq, hydp (S - 2 ^ i) (by omega), (maskToFinset_sub_two_pow hS_lt hmem).2],
      ?_⟩
    dsimp only [widthMinUpTo]
    rw [finsetFilter_lt_succ_of_mem hilt hmem]
    have hwdp := widthDP_le_two_pow x.function ((maskToFinset (n := x.arity) S).erase fi)
    exact inf'_insert_dite fi _ _ _ (by omega)
  wram_exec * [widthInnerBody, obdd_addr_fits hw, h2i_add]
  · have hnotmem : fi ∉ maskToFinset (n := x.arity) S := by
      have h0 : S &&& 2 ^ i = 0 := ‹_›
      have hbit : S.testBit i = false := by
        cases h : S.testBit i <;> simp [Nat.and_two_pow, h] at h0 ⊢
      simp [maskToFinset, fi, hbit]
    exact ⟨⟨by regs_frame, by wram_simp [hd.rU_eq], by wram_simp, by wram_simp [h2i_add],
      by wram_simp [hd.rSub_eq, widthMinUpTo, finsetFilter_lt_succ_of_notMem hilt hnotmem],
      by simp only [Data.set_mem, hd.mem_eq]⟩, by wram_simp⟩
  · have hc_lt : d.mem (dpBase x.arity + (S - 2 ^ i)) < widthMinUpTo x S i := ‹_›
    obtain ⟨hread_dp, hmin_eq⟩ := hbit1 ‹_›
    rw [hread_dp] at hc_lt
    exact ⟨⟨by regs_frame, by wram_simp [hd.rU_eq], by wram_simp, by wram_simp [h2i_add],
      by wram_simp [hread_dp, hmin_eq, min_eq_left hc_lt.le],
      by simp only [Data.set_mem, hd.mem_eq]⟩, by wram_simp⟩
  · have hc_ge : ¬d.mem (dpBase x.arity + (S - 2 ^ i)) < widthMinUpTo x S i := ‹_›
    obtain ⟨hread_dp, hmin_eq⟩ := hbit1 ‹_›
    rw [hread_dp] at hc_ge
    exact ⟨⟨by regs_frame, by wram_simp [hd.rU_eq], by wram_simp, by wram_simp [h2i_add],
      by wram_simp [hd.rSub_eq, hmin_eq, min_eq_right (Nat.le_of_not_lt hc_ge)],
      by simp only [Data.set_mem, hd.mem_eq]⟩, by wram_simp⟩

private theorem exec_widthOuterBody (x : MCSP.Instance) {w S : ℕ}
    (hw : 2 * x.arity + 4 ≤ w) (hS_lt : S < 2 ^ x.arity)
    {y : Data 28} (hy : WidthDPInv x S y) :
    ∃ z, ExecWithin w widthOuterBody y z (13 * x.arity + 21) ∧
      WidthDPInv x (S + 1) z ∧ z.regs rU = S + 1 := by
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  have hS_ne := maskToFinset_nonempty_of_pos hy.lim_pos hS_lt
  unfold widthOuterBody
  refine (WP.seq ?_).exists_execWithin
  wram_exec * [obdd_addr_fits hw, fits_zero w]
  refine WP.name fun d2 hd2 => ?_
  have hd2_Iin : WidthInnerInv x S y.mem 0 d2 := by
    subst hd2
    exact ⟨by regs_frame, by wram_simp [hy.rU_eq], by wram_simp, by wram_simp [Nat.pow_zero],
      by wram_simp [widthMinUpTo, Nat.not_lt_zero, Finset.filter_false, Finset.not_nonempty_empty,
        dite_false], rfl⟩
  have hinner : ∃ z1, ExecWithin w (.loop (.lt rRowU rN) widthInnerBody) d2 z1
      ((x.arity - 0) * (11 + 2) + 2) ∧ WidthInnerInv x S y.mem x.arity z1 ∧
      z1.regs rRowU = x.arity :=
    hd2_Iin.rRowU_eq ▸ ExecWithin.loop_count (index := rRowU) (limit := rN) (N := x.arity) (T := 11)
      (WidthInnerInv x S y.mem) (fun _ hd => hd.base.n)
      (fun _ hd hilt => exec_widthInnerBody x hw hS_lt hilt hy.dp_eq hd)
      (hd2_Iin.rRowU_eq.symm ▸ Nat.zero_le x.arity) (by simpa only [hd2_Iin.rRowU_eq] using hd2_Iin)
  wram_call hinner with z1 ⟨hz1I, _⟩
  have hmin_all : widthMinUpTo x S x.arity =
      (maskToFinset (n := x.arity) S).inf' hS_ne
        fun v => widthDP x.function ((maskToFinset (n := x.arity) S).erase v) := by
    have hfilt : ((maskToFinset (n := x.arity) S).filter
        fun v : Fin x.arity => v.val < x.arity) = maskToFinset (n := x.arity) S :=
      Finset.ext fun _ => by simp
    simp only [widthMinUpTo, hfilt, dite_eq_left hS_ne]
  have hcnt_comp : z1.mem (cntBase x.arity + (2 ^ x.arity - 1 - S)) =
      (subfunctions x.function (maskToFinset (n := x.arity) S)ᶜ).card := by
    rw [hz1I.mem_eq, hy.cnt_eq (2 ^ x.arity - 1 - S) (by omega), maskToFinset_compl hS_lt]
  have hfinish (v : ℕ) (hv : widthDP x.function (maskToFinset (n := x.arity) S) = v)
      {d' : Data 28} (hdb' : BaseRegs x d') (hdU' : d'.regs rU = S + 1)
      (hdm' : d'.mem = Function.update z1.mem (dpBase x.arity + S) v) :
      WidthDPInv x (S + 1) d' ∧ d'.regs rU = S + 1 :=
    ⟨{ lim_pos := by omega, base := hdb', rU_eq := hdU'
       dp_eq := fun T hT => by
         by_cases hTS : T = S
         · subst hTS
           update_simp [hdm'] using hv.symm
         · update_simp [hdm'] using hz1I.mem_eq ▸ hy.dp_eq T (by omega)
       cnt_eq := fun U hU => by update_simp [hdm'] using hz1I.mem_eq ▸ hy.cnt_eq U hU }, hdU'⟩
  wram_exec * [obdd_addr_fits hw, hcnt_comp, hmin_all]
  · exact hfinish _ ((widthDP_eq_of_nonempty x.function hS_ne).trans (max_eq_left (le_of_lt ‹_›)))
      (by regs_frame) (by wram_simp) (by simp only [Data.set_mem, Data.write_mem])
  · exact hfinish _
      ((widthDP_eq_of_nonempty x.function hS_ne).trans (max_eq_right (Nat.le_of_not_lt ‹_›)))
      (by regs_frame) (by wram_simp) (by simp only [Data.set_mem, Data.write_mem])

/-- Execution of `widthDPCode` starting from the canonicalized subcube table. -/
private theorem exec_widthDPCode (x : MCSP.Instance) {w : ℕ}
    (hw : 2 * x.arity + 4 ≤ w)
    {d0 : Data 28} (hb : BaseRegs x d0) (hc : CanonUpTo x (2 ^ x.arity) d0.mem) :
    ∃ y, ExecWithin w widthDPCode d0 y (15 * x.arity * 2 ^ x.arity + 23 * 2 ^ x.arity + 18) ∧
      y.regs outReg ≤ 1 ∧ (y.regs outReg = 1 ↔ x ∈ PermOBDDWidthMCSP) := by
  have h2n : 1 ≤ 2 ^ x.arity := Nat.one_le_two_pow
  have h24 : 2 ^ x.arity ≤ 4 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  set N := 2 ^ x.arity
  have hcnt_all : d0.mem (cntBase x.arity + (N - 1)) = widthDP x.function ∅ := by
    rw [hc.cnt (N - 1) (by omega), widthDP_empty, maskToFinset_all]
  unfold widthDPCode
  refine (WP.seq ?_).exists_execWithin
  wram_exec * [obdd_addr_fits hw, hcnt_all]
  refine WP.name fun d1 hd1 => ?_
  have hd1_I : WidthDPInv x 1 d1 := by
    subst hd1
    exact ⟨le_rfl, by regs_frame, by wram_simp, fun S hS => by
        obtain rfl : S = 0 := by omega
        simpa only [maskToFinset_zero, Data.set_mem, Data.write_mem, Nat.add_zero,
          Function.update_self] using hcnt_all,
      fun U hU => by update_simp using hc.cnt U hU⟩
  have hloop : ∃ z, ExecWithin w (.loop (.lt rU rTwoN) widthOuterBody) d1 z
      ((N - 1) * ((13 * x.arity + 21) + 2) + 2) ∧ WidthDPInv x N z ∧ z.regs rU = N :=
    hd1_I.rU_eq ▸ ExecWithin.loop_count (index := rU) (limit := rTwoN) (N := N)
      (T := 13 * x.arity + 21) (WidthDPInv x) (fun _ hy => hy.base.twoN)
      (fun _ hy hlt => exec_widthOuterBody x hw hlt hy) (hd1_I.rU_eq.symm ▸ h2n)
      (by simpa only [hd1_I.rU_eq] using hd1_I)
  wram_call hloop with z ⟨hzI, _⟩
  have hdp_all : z.mem (dpBase x.arity + (2 ^ x.arity - 1)) = widthDP x.function Finset.univ := by
    rw [hzI.dp_eq (N - 1) (by omega), maskToFinset_all]
  have hmul_le : (N - 1) * (13 * x.arity + 21 + 2) ≤ 15 * x.arity * N + 23 * N :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans (by
      have := Nat.mul_le_mul_right N (show 13 * x.arity ≤ 15 * x.arity by omega)
      have : N * (13 * x.arity + 21 + 2) = 13 * x.arity * N + 23 * N := by ring
      omega)
  wram_call (exec_dpDecisionCode x hw hzI.base hdp_all) with y ⟨hy1, hyiff⟩
  dsimp only [N] at hmul_le ⊢
  exact ⟨by omega, hy1, hyiff.trans (mem_permOBDDWidthMCSP_iff_widthDP_le x).symm⟩

end OBDDReg

/-- Structured Word-RAM decider for `PermOBDDWidthMCSP`. -/
def permOBDDWidthCode : Code .standard 28 :=
  ram[ ⟪OBDDReg.canonicalizeCode⟫; ⟪OBDDReg.widthDPCode⟫ ]

/-- Structured execution bound for `permOBDDWidthCode` (`≤ 64 * (n + 1) * 3 ^ n + 255`). -/
theorem permOBDDWidthCode_exec (x : MCSP.Instance) {w : ℕ} (hw : 2 * x.arity + 4 ≤ w) :
    permOBDDWidthCode.Answers outReg w (encodeMCSPWords x)
      (x ∈ PermOBDDWidthMCSP) (64 * (x.arity + 1) * 3 ^ x.arity + 255) := by
  obtain ⟨y1, he1, hb1, hc1⟩ := OBDDReg.exec_canonicalizeCode x hw
  obtain ⟨y2, he2, hle, hiff⟩ := OBDDReg.exec_widthDPCode x hw hb1 hc1
  refine ⟨y2, (he1.seq he2).mono ?_, hle, hiff⟩
  have h23 : 2 ^ x.arity ≤ 3 ^ x.arity := Nat.pow_le_pow_left (by omega) x.arity
  calc 23 * 3 ^ x.arity + 29 * 2 ^ x.arity + 26 +
        (15 * x.arity * 2 ^ x.arity + 23 * 2 ^ x.arity + 18)
      ≤ 23 * 3 ^ x.arity + 29 * 3 ^ x.arity + 26 +
        (15 * x.arity * 3 ^ x.arity + 23 * 3 ^ x.arity + 18) := by gcongr
    _ = 15 * (x.arity * 3 ^ x.arity) + 75 * 3 ^ x.arity + 44 := by ring
    _ ≤ 64 * (x.arity * 3 ^ x.arity) + 64 * 3 ^ x.arity + 255 := by
        cases hn : x.arity with
        | zero => simp
        | succ m =>
          have : 3 ^ (m + 1) ≤ (m + 1) * 3 ^ (m + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
          omega
    _ = 64 * (x.arity + 1) * 3 ^ x.arity + 255 := by ring

end Cslib.MCSP
