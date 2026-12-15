/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeClockAux
import all CslibFrontier.Computability.WordRAM.Trace.NativeClockAux

/-!
# Native chronological join of two exact clock output tapes
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux

open Circuits Circuits.Boolean

/-- The ordinal of the requested source wire in the concatenation of the input buses. -/
def joinedOrdinal (a b t i : ℕ) : ℕ :=
  let row := i / (a + b)
  let bit := i % (a + b)
  if bit < a then row * a + bit else t * a + row * b + (bit - a)

/-- Preserve the exact per-row left and right source indices of the original join. -/
theorem joinedOrdinal_eq (a b t : ℕ) (i : Fin (t * (a + b))) :
    (rowPins a b t i).val = joinedOrdinal a b t i.val := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hw : 0 < a + b := by have := c.isLt; omega
  have hDiv : (finProdFinEquiv (r, c)).val / (a + b) = r.val := by
    simp only [finProdFinEquiv_apply_val]
    rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
  have hMod : (finProdFinEquiv (r, c)).val % (a + b) = c.val := by
    rw [finProdFinEquiv_apply_val, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt c.isLt
  dsimp only [joinedOrdinal]
  rw [hDiv, hMod, rowPins, Equiv.symm_apply_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · simp only [Fin.addCases_left, Fin.val_castAdd, finProdFinEquiv_apply_val, i.isLt, ite_true]
    ac_rfl
  · have hi : ¬ a + i.val < a := Nat.not_lt_of_ge (Nat.le_add_right _ _)
    simp only [Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv_apply_val, hi, ite_false,
      Nat.add_sub_cancel_left]
    ac_rfl

/-- The clock's joined output wire is the exact reference at the computed tape ordinal. -/
theorem joinedWire_eq {n a b t : ℕ} (l : Circuit signature n (t * a))
    (r : Circuit signature n (t * b)) (i : Fin (t * (a + b))) :
    ((join l r).outputs i).toNat =
      ((l.append r).outputs ⟨joinedOrdinal a b t i.val, (joinedOrdinal_eq a b t i) ▸
        (rowPins a b t i).isLt⟩).toNat := by
  rw [join, project_wire]
  congr 2
  exact Fin.ext (joinedOrdinal_eq a b t i)

private abbrev pinJ : Fin 10 := 0
private abbrev widthJ : Fin 10 := 1
private abbrev widthL : Fin 10 := 2
private abbrev widthR : Fin 10 := 3
private abbrev offsetR : Fin 10 := 4
private abbrev sourceJ : Fin 10 := 5
private abbrev rowJ : Fin 10 := 6
private abbrev columnJ : Fin 10 := 7
private abbrev pointerJ : Fin 10 := 8

/-- Word containing the exact joined wire reference. -/
abbrev joinedOutput : Fin 10 := 9

private def joinArith (op : BinOp) (d a b : Fin 10) : Code .exact 10 := .op (.exactBin op d a b)

/-- Query the exact chronological join without writing either source tape. -/
def joinedCode : Code .exact 10 :=
  .seq (joinArith .div rowJ pinJ widthJ) <|
  .seq (joinArith .mod columnJ pinJ widthJ) <|
  .seq (.branch (.lt columnJ widthL)
    (.seq (joinArith .mul pointerJ rowJ widthL) (joinArith .add pointerJ pointerJ columnJ))
    (.seq (joinArith .sub columnJ columnJ widthL) <|
      .seq (joinArith .mul pointerJ rowJ widthR) <|
      .seq (joinArith .add pointerJ offsetR pointerJ)
        (joinArith .add pointerJ pointerJ columnJ))) <|
  .seq (joinArith .add pointerJ sourceJ pointerJ) (.op (.load joinedOutput pointerJ))

/-- Start from the compact output block of the shared-input append. -/
def joinedInitial (a b t src i : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![i, a + b, a, b, t * a, src, 0, 0, 0, 0], mem⟩

/-- The native join takes at most ten steps per queried wire. -/
theorem joinedCode_exec {n a b t : ℕ} (W src : ℕ) (l : Circuit signature n (t * a))
    (r : Circuit signature n (t * b)) (i : Fin (t * (a + b))) (mem : ℕ → ℕ)
    (hSrc : ∀ j : Fin (t * a + t * b), mem (src + j.val) = ((l.append r).outputs j).toNat)
    (hFit : Fits W (src + (t * a + t * b))) :
    ∃ y, ExecWithin W joinedCode (joinedInitial a b t src i.val mem) y 10 ∧
      y.mem = mem ∧ y.regs joinedOutput = ((join l r).outputs i).toNat := by
  let x := joinedInitial a b t src i.val mem
  let q := i.val / (a + b)
  let k := i.val % (a + b)
  have hw : 0 < a + b := by
    by_contra! h
    have hh : i.val < t * (a + b) := i.isLt
    have hZero : t * (a + b) = 0 := Nat.mul_eq_zero.mpr (Or.inr (Nat.eq_zero_of_le_zero h))
    exact (Nat.not_lt_zero i.val) (Nat.lt_of_lt_of_le hh (Nat.le_of_eq hZero))
  have hq : q < t := (Nat.div_lt_iff_lt_mul hw).mpr i.isLt
  have ht : t ≤ t * (a + b) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left t (show 1 ≤ a + b from hw)
  rw [Nat.mul_add] at ht
  have hQFit : Fits W q := hFit.of_le (by omega)
  have hk : k < a + b := Nat.mod_lt _ hw
  have hLA : (q + 1) * a ≤ t * a := Nat.mul_le_mul_right _ hq
  have hRB : (q + 1) * b ≤ t * b := Nat.mul_le_mul_right _ hq
  rw [Nat.add_mul, Nat.one_mul] at hLA hRB
  have hFields : x.regs pinJ = i.val ∧ x.regs widthJ = a + b ∧ x.regs widthL = a ∧
      x.regs widthR = b ∧ x.regs offsetR = t * a ∧ x.regs sourceJ = src ∧ x.mem = mem :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hi, hW, hL, hR, hOffset, hBase, hMem⟩ := hFields
  have hd : i.val / (a + b) = q := rfl
  have hm : i.val % (a + b) = k := rfl
  suffices h : WP.Exact W joinedCode x fun y steps =>
      steps ≤ 10 ∧ y.mem = mem ∧ y.regs joinedOutput = mem (src + joinedOrdinal a b t i.val) by
    obtain ⟨y, steps, hRun, hSteps, hyMem, hy⟩ := h
    refine ⟨y, ⟨steps, hSteps, hRun⟩, hyMem, hy.trans ?_⟩
    rw [joinedWire_eq]
    exact hSrc ⟨joinedOrdinal a b t i.val,
      (joinedOrdinal_eq a b t i) ▸ (rowPins a b t i).isLt⟩
  wram_exec (disch := first | assumption | omega | (apply hFit.of_le; omega) | fits)
    [joinedCode, joinArith, hi, hW, hL, hR, hOffset, hBase, hMem, hd, hm]
  all_goals
    wram_simp (disch := omega) [hMem, joinedOrdinal, hd, hm]
    split_ifs; rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PublicClock.NativeAux
