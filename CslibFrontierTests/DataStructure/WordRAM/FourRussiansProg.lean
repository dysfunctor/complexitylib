/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import Mathlib.Tactic.FinCases

/-!
# Concrete and Native Word-RAM Tests for `FourRussiansProg`

Ground-term 64-bit concrete tests (`b = 4`, nonzero base `10`) with external sentinels
(`mem 0 = 777`, `mem 59 = 999`) covering `initFRTablesGenProg`, all `lookup*` and
`nibbleSizeGenProg` queries, together with native `ExecWithin 64` (`¬Code.ReadsWidth`, `y ≠ x`)
execution certificates via `RealizesBounded.toRealizes`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.FourRussiansProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private theorem runNativeBounded {k : ℕ} {δ α : Type} [WordEncoding α]
    {prog : δ → Memory.Prog α} (input : δ ↪ (Fin k → ℕ))
    {safe : ℕ → δ → Memory.State → Prop}
    (hreal : RealizesBounded .exact prog input WordEncoding.encode safe (fun _ _ => 0)) :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin k → Fin r)
      (res : Fin (WordEncoding.width α) → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (s : Memory.State),
        (∀ i, Fits w (input d i)) → Memory.WellFormed w s → safe w d s →
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog d)) →
        ∃ x y : Data r,
          x = mkTestData frontier s.frontier (input d) s.mem ∧
          x.regs ∘ src = input d ∧ memoryState frontier x = s ∧
          ExecWithin w c x y (C * (memoryCost (prog d) s + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState s (prog d) ∧
          ∀ i, y.regs (res i) =
            WordEncoding.encode ((Memory.spec w).clientResult s (prog d)) i := by
  obtain ⟨r, C, frontier, src, res, c, hwidth, hbank, hsrcBank, hrun⟩ :=
    exists_emitted_not_readsWidth hreal.toRealizes
  refine ⟨r, C, frontier, src, res, c, hwidth, fun w d s hfit hwf hsafe hhistory => ?_⟩
  let x := mkTestData frontier s.frontier (input d) s.mem
  have hstate : memoryState frontier x = s := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestData]
    rw [dite_eq_right (Nat.not_lt_of_ge hbank), ite_eq_left rfl])
  have hsrc : x.regs ∘ src = input d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestData]
    rw [dite_eq_left (show (src i).val < k from hsrcBank i ▸ i.isLt)]
    exact congrArg (input d) (Fin.ext (hsrcBank i))
  have hx : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestData]
    split_ifs with hinput hfrontier
    · exact hfit ⟨reg.val, hinput⟩
    · exact hwf.frontier_fits
    · exact Nat.two_pow_pos w, hwf.mem_fits⟩
  obtain ⟨y, hex, hm, hout⟩ := hrun w d x hx hsrc (hstate ▸ hsafe) (hstate ▸ hhistory)
  rw [hstate] at hex hm hout
  exact ⟨x, y, rfl, hsrc, hstate, by simpa only [add_zero] using hex, hm, hout⟩

private theorem mem_eq_of_state_eq {r : ℕ} {f : Fin r} {s₁ s₂ : Memory.State} {x y : Data r}
    (hx : memoryState f x = s₁) (hy : memoryState f y = s₂) (heq : y = x) : s₁.mem = s₂.mem :=
  congrArg Memory.State.mem (hx.symm.trans ((congrArg (memoryState f) heq).symm.trans hy))

@[expose] def testFRP : FRTablesParams :=
  ⟨10, 0, 3, 9, 4, 16, 4, 64⟩

@[expose] def testState0 : Memory.State :=
  ⟨fun a => if a = 0 then 777 else if a = 59 then 999 else 0, 60⟩

private theorem testState0_wf : Memory.WellFormed 64 testState0 :=
  ⟨by decide, fun a => by
    dsimp only [testState0]
    split_ifs
    · decide
    · decide
    · decide⟩

private theorem testFRP_valid : testFRP.Valid 60 := by
  refine ⟨by decide, by decide, rfl, rfl, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · left
    decide
  · left
    decide
  · left
    decide

theorem test_fr_trace :
    let sFR := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    FRTablesRep testFRP sFR.mem ∧
    sFR.frontier = 60 ∧ sFR.mem 0 = 777 ∧ sFR.mem 59 = 999 ∧
    (Memory.spec 64).clientResult sFR (lookupPopcountProg (testFRP, 11)) = 3 ∧
    (Memory.spec 64).clientResult sFR (lookupSelect1Prog (testFRP, (11, 2))) = 3 ∧
    (Memory.spec 64).clientResult sFR (lookupFirstZeroSliceProg (testFRP, (11, 4))) = 2 ∧
    (Memory.spec 64).clientResult sFR (lookupFindKickProg (testFRP, (3, (2, 0)))) = 0 ∧
    (Memory.spec 64).clientResult sFR (lookupFindKickProg (testFRP, (3, (2, 1)))) = 4 ∧
    (Memory.spec 64).clientResult sFR (nibbleSizeGenProg (testFRP, 0)) = 0 ∧
    (Memory.spec 64).clientResult sFR (nibbleSizeGenProg (testFRP, 0x123)) = 3 := by
  have hinit := framedTriple_initFRTablesGen testFRP testState0 testState0_wf testFRP_valid
  set sFR := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  have hvFR : testFRP.Valid sFR.frontier := hinit.post.frontier_eq.symm ▸ testFRP_valid
  have hrep := hinit.post.rep
  have hp := framedTriple_lookupPopcount hvFR hrep (by decide : 11 < testFRP.powB)
  have hs := framedTriple_lookupSelect1 hvFR hrep (by decide : 11 < testFRP.powB) (k := 2)
    (by decide)
  have hf := framedTriple_lookupFirstZeroSlice hvFR hrep (by decide : 4 ≤ testFRP.b) (x := 11)
  have hk0 := framedTriple_lookupFindKick hvFR hrep (word := 3) (bS := 2) (thr := 0)
    (by decide : 3 < testFRP.powBHalf) (by decide) (by decide)
  have hk1 := framedTriple_lookupFindKick hvFR hrep (word := 3) (bS := 2) (thr := 1)
    (by decide : 3 < testFRP.powBHalf) (by decide) (by decide)
  have hn0 := framedTriple_nibbleSizeGen hvFR hrep (v := 0) (by decide : 0 < 2 ^ (4 * testFRP.b))
  have hn3 := framedTriple_nibbleSizeGen hvFR hrep (v := 0x123)
    (by decide : 0x123 < 2 ^ (4 * testFRP.b))
  have hpop : popcountEntry 4 11 = 3 := by decide
  have hsel : select1Entry 4 11 2 = 3 := by decide
  have hfz : firstZeroSliceEntry 4 4 11 = 2 := by decide
  have hfk0 : findKickPure 4 3 2 0 = 0 := by decide
  have hfk1 : findKickPure 4 3 2 1 = 4 := by decide
  have hns : nibbleSize 0x123 = 3 := by decide
  refine ⟨hrep, hinit.post.frontier_eq, ?_, ?_, hp.post.2.trans hpop, hs.post.2.trans hsel,
    hf.post.2.trans hfz, hk0.post.2.trans hfk0, hk1.post.2.trans hfk1,
    hn0.post.2, hn3.post.2.trans hns⟩
  · exact (hinit.modifies.mem_eq_of_not_mem (a := 0) (by decide) (by
      simp [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
        FRTablesParams.kickRegion, packedWords, testFRP])).trans rfl
  · exact (hinit.modifies.mem_eq_of_not_mem (a := 59) (by decide) (by
      simp [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
        FRTablesParams.kickRegion, packedWords, testFRP])).trans rfl

theorem native_initFRTables :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin 8 → Fin r) (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        x.regs ∘ src = frTablesParamsWords testFRP ∧
        memoryState frontier x = testState0 ∧
        ExecWithin 64 c x y (C * (memoryCost (initFRTablesGenProg testFRP) testState0 + 1)) ∧
        y ≠ x ∧
        (memoryState frontier y).mem 0 = 777 ∧ (memoryState frontier y).mem 59 = 999 := by
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeBounded frTablesParamsWords realizesBounded_initFRTablesGen
  have hinit := framedTriple_initFRTablesGen testFRP testState0 testState0_wf testFRP_valid
  obtain ⟨x, y, _, hsrc, hxs, hex, hys, _⟩ := hrun 64 testFRP testState0
    (fun i => by fin_cases i <;> decide) testState0_wf ⟨rfl, testFRP_valid⟩ hinit.validHistory
  have hne : y ≠ x := fun heq => by
    have hmeq := mem_eq_of_state_eq hxs hys heq
    have hrd := congrArg (fun m => readPacked (testFRP.base + testFRP.offPop) testFRP.b
      testFRP.w m 11) hmeq
    have h3 : readPacked (testFRP.base + testFRP.offPop) testFRP.b testFRP.w
        ((Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)).mem 11 = 3 :=
      (test_fr_trace.1.pop_eq 11 (by decide)).trans (by decide)
    have h0 : readPacked (testFRP.base + testFRP.offPop) testFRP.b testFRP.w
        testState0.mem 11 = 0 := by decide
    omega
  exact ⟨r, C, frontier, src, c, hnw, x, y, hsrc, hxs, hex, hne,
    by
      rw [hys]
      exact test_fr_trace.2.2.1,
    by
      rw [hys]
      exact test_fr_trace.2.2.2.1⟩

theorem native_lookupFirstZeroSlice :
    let sFR := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin 10 → Fin r) (res : Fin 1 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        x.regs ∘ src = appendWords frTablesParamsWords WordEncoding.encode (testFRP, (11, 4)) ∧
        memoryState frontier x = sFR ∧
        ExecWithin 64 c x y
          (C * (memoryCost (lookupFirstZeroSliceProg (testFRP, (11, 4))) sFR + 1)) ∧
        y ≠ x ∧ y.regs (res 0) = 2 ∧
        (memoryState frontier y).mem 0 = 777 ∧ (memoryState frontier y).mem 59 = 999 := by
  have htr := test_fr_trace
  set sFR := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  have hinit := framedTriple_initFRTablesGen testFRP testState0 testState0_wf testFRP_valid
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeBounded (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      realizesBounded_lookupFirstZeroSlice
  have hq := framedTriple_lookupFirstZeroSlice (hinit.post.frontier_eq.symm ▸ testFRP_valid)
    htr.1 (by decide : 4 ≤ testFRP.b) (x := 11)
  have hq_st : (Memory.spec 64).clientState sFR (lookupFirstZeroSliceProg (testFRP, (11, 4))) =
      sFR := hq.post.1
  obtain ⟨x, y, hx, hsrc, hxs, hex, hys, hout⟩ := hrun 64 (testFRP, (11, 4)) sFR
    (fun i => by fin_cases i <;> decide) hinit.post.wellFormed
    ⟨rfl, hinit.post.frontier_eq.symm ▸ testFRP_valid, by decide⟩ hq.validHistory
  have hout0 : y.regs (res 0) = 2 := (hout 0).trans (by
    change (Memory.spec 64).clientResult sFR (lookupFirstZeroSliceProg (testFRP, (11, 4))) = 2
    exact htr.2.2.2.2.2.2.1)
  have hne : y ≠ x := ne_of_reg_ne_init hx hout0 (by decide) (by
      rw [htr.2.1]
      decide)
    fun j => by fin_cases j <;> decide
  exact ⟨r, C, frontier, src, res, c, hnw, x, y, hsrc, hxs, hex, hne, hout0,
    by
      rw [hys, hq_st]
      exact htr.2.2.1,
    by
      rw [hys, hq_st]
      exact htr.2.2.2.1⟩

theorem native_nibbleSizeGen :
    let sFR := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin 9 → Fin r) (res : Fin 1 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        x.regs ∘ src = appendWords frTablesParamsWords WordEncoding.encode (testFRP, 0x12) ∧
        memoryState frontier x = sFR ∧
        ExecWithin 64 c x y (C * (memoryCost (nibbleSizeGenProg (testFRP, 0x12)) sFR + 1)) ∧
        y ≠ x ∧ y.regs (res 0) = 2 ∧
        (memoryState frontier y).mem 0 = 777 ∧ (memoryState frontier y).mem 59 = 999 := by
  have htr := test_fr_trace
  set sFR := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  have hinit := framedTriple_initFRTablesGen testFRP testState0 testState0_wf testFRP_valid
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeBounded (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ)))
      realizesBounded_nibbleSizeGen
  have hq := framedTriple_nibbleSizeGen (hinit.post.frontier_eq.symm ▸ testFRP_valid)
    htr.1 (v := 0x12) (by decide : 0x12 < 2 ^ (4 * testFRP.b))
  have hq_st : (Memory.spec 64).clientState sFR (nibbleSizeGenProg (testFRP, 0x12)) = sFR :=
    hq.post.1
  obtain ⟨x, y, hx, hsrc, hxs, hex, hys, hout⟩ := hrun 64 (testFRP, 0x12) sFR
    (fun i => by fin_cases i <;> decide) hinit.post.wellFormed
    ⟨rfl, hinit.post.frontier_eq.symm ▸ testFRP_valid⟩ hq.validHistory
  have hout0 : y.regs (res 0) = 2 := (hout 0).trans (by
    change (Memory.spec 64).clientResult sFR (nibbleSizeGenProg (testFRP, 0x12)) = 2
    exact hq.post.2.trans (by decide))
  have hne : y ≠ x := ne_of_reg_ne_init hx hout0 (by decide) (by
      rw [htr.2.1]
      decide)
    fun j => by fin_cases j <;> decide
  exact ⟨r, C, frontier, src, res, c, hnw, x, y, hsrc, hxs, hex, hne, hout0,
    by
      rw [hys, hq_st]
      exact htr.2.2.1,
    by
      rw [hys, hq_st]
      exact htr.2.2.2.1⟩

end CslibFrontierTests.DataStructure.WordRAM.FourRussiansProg

end
