/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Reader.Tuple
public import CslibFrontier.Computability.TreeEval.Reader.Cert.Weight
public import CslibFrontier.Computability.TreeEval.Reader.Cert.Regs
public import CslibFrontier.Computability.TreeEval.Reader.Cert.Offset
import CslibFrontier.Tactic.Space

/-!
# The step of the Tree Evaluation read machine within its space budget

The halting test, the address and the step of `Cslib.TreeEval.Reader.machine`, on tuples, are
computable within the space budget `Cslib.TreeEval.Reader.stepBudget`: the length of the
encoded tuple, the value length, the height, and the registers with every entry as long as the
prime and the round of the top frame together. On the states the machine reaches, the budget is
`O((h + ℓ) log ℓ)`.

## Main definitions

* `Cslib.TreeEval.Reader.stepBudget`: the space budget of a step.

## Main results

* `Cslib.TreeEval.Reader.stepT_inSpace`: the step within the budget.

## References

* [J. Cook and I. Mertz, *Tree Evaluation is in Space O(log n · log log n)*][CookMertz2024]
* [O. Goldreich, *On the Cook–Mertz Tree Evaluation procedure*][Goldreich2024TreeEval],
  Algorithm 1, which the machine runs.
-/

@[expose] public section

namespace Cslib.TreeEval

namespace Reader

open Turing MultiTapeTM ComputableInSpaceWithOutput Iter

/-- The total length of the registers and of the sums of a tuple. -/
def regLen (x : Tuple) : ℕ :=
  (x.regs.get 0).length + (x.regs.get 1).length + (x.regs.get 2).length + x.ctl.acc.length

/-- The encoding of the inputs of a step. -/
abbrev encStepInT : Tuple × Bool ↪ List Bool := encProd encTuple encBool

/-- **The space budget of a step**, on the tuple and the bit read. -/
def stepBudget (y : Tuple × Bool) : ℕ :=
  (encStepInT y).length + y.1.ell + y.1.height + 1 +
    (regLen y.1 + y.1.ell + 1) *
      ((encNat y.1.p).length + (encNat (y.1.stack.headD dfr).round).length +
        (encNat y.1.ell).length + 4)

theorem len_le_stepBudget : (fun y => (encStepInT y).length) ≼ stepBudget :=
  .of_le fun y => by simp only [stepBudget]; omega

theorem ell_le_stepBudget : (fun y : Tuple × Bool => y.1.ell) ≼ stepBudget :=
  .of_le fun y => by simp only [stepBudget]; omega

theorem height_le_stepBudget : (fun y : Tuple × Bool => y.1.height) ≼ stepBudget :=
  .of_le fun y => by simp only [stepBudget]; omega

/-- The product of the length of the registers and of a length bounded by the prime, the round
of the top frame and the value length is within the budget. -/
private theorem mul_le_stepBudget {u v : Tuple × Bool → ℕ}
    (hu : ∀ y, u y ≤ regLen y.1 + y.1.ell + 1)
    (hv : ∀ y, v y ≤ 2 * ((encNat y.1.p).length + (encNat (y.1.stack.headD dfr).round).length +
      (encNat y.1.ell).length + 4)) :
    (fun y => u y * v y) ≼ stepBudget := by
  refine ⟨2, fun y => ?_⟩
  have := Nat.mul_le_mul (hu y) (hv y)
  simp only [stepBudget]
  nlinarith

private theorem length_get_le_regLen (x : Tuple) (r : Fin 3) :
    (x.regs.get r).length ≤ regLen x := by
  fin_cases r <;> simp [Regs.get, regLen] <;> omega

/-! ### Projections -/

section Proj

private theorem projT_inSpace {β : Type} {encB : β ↪ List Bool} {f : Tuple × Bool → β}
    (h : ComputableInSpaceWithOutput f encStepInT encB fun y => (encStepInT y).length) :
    ComputableInSpaceWithOutput f encStepInT encB stepBudget :=
  h.weaken len_le_stepBudget

private theorem hTup : ComputableInSpaceWithOutput (fun y : Tuple × Bool => y.1) encStepInT encTuple
    stepBudget := projT_inSpace (fst _ _)

theorem ell_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => y.1.ell) encStepInT encNat
    stepBudget := encTuple_ell_budget hTup

theorem height_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => y.1.height) encStepInT encNat
      stepBudget := encTuple_height_budget hTup

private theorem hP : ComputableInSpaceWithOutput (fun y : Tuple × Bool => y.1.p) encStepInT encNat
    stepBudget := encTuple_p_budget hTup

private theorem hRegs : ComputableInSpaceWithOutput
    (fun y : Tuple × Bool => y.1.regs) encStepInT encRegs
    stepBudget := encTuple_regs_budget hTup

theorem stack_inSpace : ComputableInSpaceWithOutput (fun y : Tuple × Bool => y.1.stack) encStepInT
    (encList encFrame) stepBudget := encTuple_stack_budget hTup

private theorem hMode : ComputableInSpaceWithOutput
    (fun y : Tuple × Bool => y.1.mode) encStepInT encMode
    stepBudget := encTuple_mode_budget hTup

private theorem hCtl : ComputableInSpaceWithOutput
    (fun y : Tuple × Bool => y.1.ctl) encStepInT encCtlTuple
    stepBudget := encTuple_ctl_budget hTup

theorem tag_inSpace : ComputableInSpaceWithOutput (fun y : Tuple × Bool => y.1.ctl.tag) encStepInT
    (encFinEnum (Fin 7)) stepBudget := encCtlTuple_tag_budget hCtl

theorem n₁_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => y.1.ctl.n₁) encStepInT encNat
    stepBudget := encCtlTuple_n₁_budget hCtl

private theorem hAcc : ComputableInSpaceWithOutput (fun y : Tuple × Bool => y.1.ctl.acc) encStepInT
    (encList encNat) stepBudget := encCtlTuple_acc_budget hCtl

/-- The top frame. -/
private theorem hTop : ComputableInSpaceWithOutput
    (fun y : Tuple × Bool => y.1.stack.headD dfr) encStepInT
    encFrame stepBudget :=
  budget_headD dfr stack_inSpace

/-- The rest of the stack. -/
theorem rest_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => y.1.stack.tail) encStepInT
    (encList encFrame) stepBudget :=
  budget_tail stack_inSpace

/-- A function of the finite fields of the top frame. -/
private theorem hTopFinite {β : Type} {encB : β ↪ List Bool} (g : Fin 4 × Bool × Fin 3 → β) :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => g (Frame.equiv (y.1.stack.headD dfr)).2)
      encStepInT encB stepBudget :=
  budget_comp_linear (f := fun y : Tuple × Bool => y.1.stack.headD dfr) (frameFinite_inSpace g)
    hTop

private theorem hRound : ComputableInSpaceWithOutput
    (fun y : Tuple × Bool => (y.1.stack.headD dfr).round)
    encStepInT encNat stepBudget :=
  budget_comp_linear round_inSpace hTop

/-- A function of the mode. -/
private theorem hModeFinite {β : Type} {encB : β ↪ List Bool} (g : Mode → β) :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => g y.1.mode) encStepInT encB stepBudget :=
  budget_finite g hMode

end Proj

/-! ### Constructing frames -/

private theorem mkFrame_inSpace {β : Type} {encIn : β ↪ List Bool} {Bs : β → ℕ}
    {j : β → ℕ} {g : β → Fin 4 × Bool × Fin 3}
    (hj : ComputableInSpaceWithOutput j encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn (encFinEnum (Fin 4 × Bool × Fin 3)) Bs) :
    ComputableInSpaceWithOutput (fun x => Frame.equiv.symm (j x, g x)) encIn encFrame Bs :=
  (budget_prod hj hg).of_enc_eq fun x => by rw [encFrame_apply, Equiv.apply_symm_apply]

/-! ### The branches of the step -/

section Branches

/-- The encoding of the results of a step. -/
abbrev encStepOut : Tuple × List Bool ↪ List Bool := encProd encTuple encBits

private theorem hConstNat (n : ℕ) :
    ComputableInSpaceWithOutput (fun _ : Tuple × Bool => n) encStepInT encNat stepBudget :=
  budget_const n

theorem succ_inSpace {n : Tuple × Bool → ℕ}
    (hn : ComputableInSpaceWithOutput n encStepInT encNat stepBudget) :
    ComputableInSpaceWithOutput (fun y => n y + 1) encStepInT encNat stepBudget :=
  budget_natSucc hn

/-- The header: reading the value length. -/
private theorem branch0_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => if y.2 then
        (y.1.withCtl ⟨0, y.1.ctl.n₁ + 1, 0, []⟩, ([] : List Bool))
      else (⟨y.1.ctl.n₁, y.1.height, y.1.p, y.1.regs, y.1.stack, y.1.mode, ⟨1, 0, 0, []⟩⟩, []))
      encStepInT encStepOut stepBudget := by
  have := len_le_stepBudget
  space

/-- The header: reading the height. -/
private theorem branch1_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => if y.2 then
        (y.1.withCtl ⟨1, y.1.ctl.n₁ + 1, 0, []⟩, ([] : List Bool))
      else
        (⟨y.1.ell, y.1.ctl.n₁, y.1.p, y.1.regs, y.1.stack, y.1.mode,
          ⟨2, 2 * y.1.ell + 2, 2, []⟩⟩, []))
      encStepInT encStepOut stepBudget := by
  have := len_le_stepBudget
  space

private theorem hReplicate :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => List.replicate y.1.ell 0) encStepInT
      (encList encNat) stepBudget := by
  refine budget_comp replicate (budget_prod ell_inSpace (hConstNat 0)) (.const_mul 64 ?_)
  exact mul_le_stepBudget (fun y => by dsimp only; omega) fun y => by
    simp only [length_encProd]; have : (encNat 0).length = 0 := rfl; omega

/-- The search for the prime. -/
private theorem branch2_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool =>
      if y.1.ctl.n₂ < y.1.ctl.n₁ then
        if y.1.ctl.n₁ % y.1.ctl.n₂ = 0 then
          (y.1.withCtl ⟨2, y.1.ctl.n₁ + 1, 2, []⟩, ([] : List Bool))
        else (y.1.withCtl ⟨2, y.1.ctl.n₁, y.1.ctl.n₂ + 1, []⟩, [])
      else
        (⟨y.1.ell, y.1.height, y.1.ctl.n₁,
          ⟨List.replicate y.1.ell 0, List.replicate y.1.ell 0, List.replicate y.1.ell 0⟩,
          [], .call false 2, runCtl⟩, []))
      encStepInT encStepOut stepBudget := by
  have := len_le_stepBudget
  have := hReplicate
  space

private theorem hSgnVal {p : Tuple × Bool → ℕ} {neg : Tuple × Bool → Bool}
    (hp : ComputableInSpaceWithOutput p encStepInT encNat stepBudget)
    (hneg : ComputableInSpaceWithOutput neg encStepInT encBool stepBudget) :
    ComputableInSpaceWithOutput (fun y => sgnVal (p y) (neg y)) encStepInT encNat stepBudget :=
  (budget_ite hneg (budget_natPred hp) (hConstNat 1))
    |>.of_enc_eq fun y => by simp only [sgnVal]

/-- Reading a leaf. -/
private theorem branch4_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool =>
      if y.1.mode.isCall then
        if y.1.ctl.n₁ < y.1.ell then
          (y.1.with (y.1.regs.set y.1.mode.target (modifyAt (y.1.regs.get y.1.mode.target)
            y.1.ctl.n₁ (addMod y.1.p (if y.2 then sgnVal y.1.p y.1.mode.neg else 0))))
            y.1.stack y.1.mode ⟨4, y.1.ctl.n₁ + 1, 0, []⟩, ([] : List Bool))
        else (y.1.with y.1.regs y.1.stack .ret runCtl, [])
      else (y.1, []))
      encStepInT encStepOut stepBudget := by
  have := len_le_stepBudget
  have := @get_inSpace
  have := @set_inSpace
  have := @modifyAt_inSpace
  space [sgnVal]

private theorem hFrTarget : ComputableInSpaceWithOutput
    (fun y : Tuple × Bool => (y.1.stack.headD dfr).target)
    encStepInT encReg stepBudget :=
  hTopFinite (fun g => g.2.2)

private theorem hFrNeg :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => (y.1.stack.headD dfr).neg)
    encStepInT encBool stepBudget :=
  hTopFinite (fun g => g.2.1)

private theorem hRegPlus (k : Fin 3) :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => (y.1.stack.headD dfr).target + k)
      encStepInT encReg stepBudget :=
  hTopFinite (fun g => g.2.2 + k)

/-- The top frame with a new phase. -/
private theorem hFrPhase (ph : Fin 4) :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => { y.1.stack.headD dfr with phase := ph })
      encStepInT encFrame stepBudget :=
  (mkFrame_inSpace hRound (hTopFinite (encB := encFinEnum (Fin 4 × Bool × Fin 3))
    fun g => (ph, g.2.1, g.2.2))).of_enc_eq fun _ => rfl

/-- The pass over the table of the gate of the top frame. -/
private theorem branch5_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool =>
      if y.1.stack.isEmpty then (y.1, ([] : List Bool))
      else if y.1.ctl.n₁ < tableLength y.1.ell then
        if y.2 then
          (y.1.withCtl ⟨5, y.1.ctl.n₁ + 1, 0, modifyAt y.1.ctl.acc (y.1.ctl.n₁ % y.1.ell)
            (addMod y.1.p (weight y.1.p y.1.ell (y.1.ctl.n₁ / y.1.ell)
              (y.1.regs.get ((y.1.stack.headD dfr).target + 1))
              (y.1.regs.get ((y.1.stack.headD dfr).target + 2))))⟩, [])
        else (y.1.withCtl ⟨5, y.1.ctl.n₁ + 1, 0, y.1.ctl.acc⟩, [])
      else (y.1.with (subtractSums y.1.p (sgnVal y.1.p (y.1.stack.headD dfr).neg)
          (y.1.stack.headD dfr).target y.1.ctl.acc y.1.regs)
        ({ y.1.stack.headD dfr with phase := 2 } :: y.1.stack.tail)
        (.call true ((y.1.stack.headD dfr).target + 1)) runCtl, []))
      encStepInT encStepOut stepBudget := by
  have := len_le_stepBudget
  have := budget_comp tableLength_inSpace ell_inSpace
    (.const_mul 4096 (ell_le_stepBudget.add (.const 1 _)))
  have harg : ComputableInSpaceWithOutput (fun y : Tuple × Bool =>
      ((y.1.p, y.1.ell, y.1.ctl.n₁ / y.1.ell),
        y.1.regs.get ((y.1.stack.headD dfr).target + 1),
        y.1.regs.get ((y.1.stack.headD dfr).target + 2)))
      encStepInT (encProd (encProd encNat (encProd encNat encNat))
        (encProd (encList encNat) (encList encNat))) stepBudget := by
    have := @get_inSpace
    have := hRegPlus 1
    have := hRegPlus 2
    space
  have := budget_comp weight_inSpace harg
    (.const_mul 64 (((length_le harg).add ell_le_stepBudget).add (.const 1 _)))
  have := @modifyAt_inSpace
  have hB : (fun y : Tuple × Bool => (y.1.regs.get (y.1.stack.headD dfr).target).length *
      ((encNat y.1.p).length + 1)) ≼ stepBudget :=
    mul_le_stepBudget (fun y => by
      have := length_get_le_regLen y.1 (y.1.stack.headD dfr).target
      omega) fun y => by omega
  have := subtractSums_inSpace hP (hSgnVal hP hFrNeg) hFrTarget hAcc hRegs hB
  have := hFrPhase 2
  have := hTopFinite (encB := encMode) fun g => .call true (g.2.2 + 1)
  dsimp only at *
  space [Tuple.withCtl, Tuple.with, runCtl]

private theorem length_get_scale (R : Regs) (p : ℕ) (r r' : Fin 3) (a : ℕ) :
    ((R.scale p r a).get r').length = (R.get r').length := by
  fin_cases r <;> fin_cases r' <;> simp [Regs.scale, Regs.set, Regs.get]

private theorem length_unitInv_le (p j : ℕ) : (encNat (unitInv p j)).length ≤
    (encNat p).length + 2 := by
  have h₁ := length_encNat_mono (powMod_le (p := p) (a := j + 1)
    (k := p - 2) le_rfl)
  have h₂ := length_encNat_add_le_add p 1
  have : (encNat 1).length = 1 := rfl
  rw [unitInv]; omega

/-- A register scaled by a residue no longer than the prime and the round of the top frame. -/
private theorem scaleT_inSpace {R : Tuple × Bool → Regs} {r : Tuple × Bool → Fin 3}
    {a : Tuple × Bool → ℕ}
    (hR : ComputableInSpaceWithOutput R encStepInT encRegs stepBudget)
    (hr : ComputableInSpaceWithOutput r encStepInT encReg stepBudget)
    (ha : ComputableInSpaceWithOutput a encStepInT encNat stepBudget)
    (hlen : ∀ y r', ((R y).get r').length = (y.1.regs.get r').length)
    (hasz : ∀ y, (encNat (a y)).length ≤
      (encNat y.1.p).length + (encNat (y.1.stack.headD dfr).round).length + 3) :
    ComputableInSpaceWithOutput (fun y => (R y).scale y.1.p (r y) (a y)) encStepInT encRegs
      stepBudget :=
  scale_inSpace hP ha hR hr len_le_stepBudget
    (mul_le_stepBudget
      (fun y => by rw [hlen]; have := length_get_le_regLen y.1 (r y); omega)
      fun y => by have := hasz y; omega)

private theorem hFrame0 : ComputableInSpaceWithOutput (fun y : Tuple × Bool =>
    (⟨0, 0, y.1.mode.neg, y.1.mode.target⟩ : Frame)) encStepInT encFrame stepBudget :=
  (mkFrame_inSpace (hConstNat 0) (hModeFinite (encB := encFinEnum (Fin 4 × Bool × Fin 3))
    fun m => (0, m.neg, m.target))).of_enc_eq fun _ => rfl

private theorem hFrameNext : ComputableInSpaceWithOutput (fun y : Tuple × Bool =>
    (⟨(y.1.stack.headD dfr).round + 1, 0, (y.1.stack.headD dfr).neg,
      (y.1.stack.headD dfr).target⟩ : Frame)) encStepInT encFrame stepBudget :=
  (mkFrame_inSpace (succ_inSpace hRound)
    (hTopFinite (encB := encFinEnum (Fin 4 × Bool × Fin 3))
    fun g => (0, g.2.1, g.2.2))).of_enc_eq fun _ => rfl

/-- The steps of the iterative procedure. -/
private theorem branch3_inSpace :
    ComputableInSpaceWithOutput (fun y : Tuple × Bool => runStepT y.1) encStepInT encStepOut
      stepBudget := by
  have := len_le_stepBudget
  have := hReplicate
  have := hRound
  have := hFrame0
  have := hFrameNext
  have := hFrPhase 1
  have := hFrPhase 3
  have := hModeFinite (encB := encBool) Mode.isCall
  have := hModeFinite (encB := encMode) fun m => .call false (m.target + 1)
  have := hTopFinite (encB := encBool) fun g => decide (g.1 = 0)
  have := hTopFinite (encB := encBool) fun g => decide (g.1 = 1)
  have := hTopFinite (encB := encBool) fun g => decide (g.1 = 2)
  have := hTopFinite (encB := encMode) fun g => .call false (g.2.2 + 2)
  have := hTopFinite (encB := encMode) fun g => .call true (g.2.2 + 2)
  have := hTopFinite (encB := encMode) fun g => .call false (g.2.2 + 1)
  have := scaleT_inSpace hRegs (hModeFinite (encB := encReg) fun m => m.target + 1)
    (hConstNat (unitVal 0)) (fun _ _ => rfl) fun y => by
      have : (encNat (unitVal 0)).length = 1 := rfl
      omega
  have := scaleT_inSpace hRegs (hRegPlus 2) (succ_inSpace hRound) (fun _ _ => rfl) fun y => by
    have := length_encNat_add_le_add (y.1.stack.headD dfr).round 1
    have : (encNat 1).length = 1 := rfl
    omega
  have hinv := budget_comp_linear unitInv_inSpace (budget_prod hP hRound)
  have := scaleT_inSpace hRegs (hRegPlus 1) hinv (fun _ _ => rfl) fun y => by
    have := length_unitInv_le y.1.p (y.1.stack.headD dfr).round; dsimp only; omega
  have hR3 := scaleT_inSpace hRegs (hRegPlus 2) hinv (fun _ _ => rfl) fun y => by
    have := length_unitInv_le y.1.p (y.1.stack.headD dfr).round; dsimp only; omega
  have := scaleT_inSpace hR3 (hRegPlus 1) (succ_inSpace (succ_inSpace hRound))
    (fun y r' => length_get_scale _ _ _ _ _) fun y => by
      have := length_encNat_add_le_add (y.1.stack.headD dfr).round 2
      have : (encNat 2).length = 2 := rfl
      rw [show (y.1.stack.headD dfr).round + 1 + 1 = (y.1.stack.headD dfr).round + 2 by omega]
      omega
  have := budget_comp mapEqOne_inSpace (get_inSpace hRegs (budget_const 2))
    (.const_mul 64 ((length_le (get_inSpace hRegs (budget_const 2))).add (.const 1 _)))
  dsimp only at *
  space [runStepT, Tuple.withCtl, Tuple.with, runCtl]

end Branches

attribute [local fun_prop] branch0_inSpace branch1_inSpace branch2_inSpace
  branch3_inSpace branch4_inSpace branch5_inSpace in
/-- **The step within its space budget.** -/
theorem stepT_inSpace : ComputableInSpaceWithOutput stepT encStepInT encStepOut stepBudget := by
  have := len_le_stepBudget
  space [stepT]

end Reader

end Cslib.TreeEval
