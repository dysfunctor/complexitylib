/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.ThresholdLayer.LayerExec
public import CslibFrontier.Computability.Catalytic.TransparentProgram.StackMachine
import Mathlib.Tactic.IntervalCases

/-!
# Explicit `O(d)`-bit iterative stack machine for symmetric layers (`SymLayerFrame`)

This module defines the `O(d)`-bit iterative stack machine (`SymLayerFrame`, `symLayerIterStep`,
`encodeSymFrame`, `encodeSymStack`) executing the 4-call symmetric-layer schedule in
`matPowIterSteps d = 4 ^ (d + 1) - 3` transitions with stack height `≤ d + 1` and a base-19
stack register `< 19 ^ (d + 1) ≤ 32 ^ (d + 1)`.

## Main definitions

* `Cslib.Catalytic.SymLayerFrame`, `Cslib.Catalytic.symLayerIterStepCore`,
  `Cslib.Catalytic.symLayerIterStep`: stack frames and single-step transition of the iterative
  symmetric-layer machine.
* `Cslib.Catalytic.encodeSymFrame`, `Cslib.Catalytic.encodeSymStack`: injective base-19 encoding
  of the recursion stack into a single natural number.

## Main results

* `Cslib.Catalytic.symLayerIterStep_run_level`, `Cslib.Catalytic.symLayerIterStep_spec`,
  `Cslib.Catalytic.symLayerIterStep_stack_le`: exact step-for-step correspondence with `layerExec`,
  top-level specification for moduli `N > C.maxFanIn`, and `d + 1` stack-height bound.
* `Cslib.Catalytic.encodeSymStack_injective`, `Cslib.Catalytic.encodeSymStack_lt_pow`,
  `Cslib.Catalytic.encodeSymStack_lt_pow_32`: injectivity and `O(d)`-bit register bounds.
-/

public section

namespace Cslib.Catalytic

/-- One stack frame of the iterative symmetric-layer machine (`18` distinct values, fitting in
5 bits per level). -/
structure SymLayerFrame where
  /-- Layer direction: `true` adds `+val`, `false` subtracts `-val`. -/
  dir : Bool
  /-- Next phase (`0..8`) of the 4-child-call layer schedule. -/
  phase : Fin 9
  deriving DecidableEq

/-- Non-base transition of `symLayerIterStep` at level `k' + 1 ≤ C.maxDepth`. -/
@[expose] def symLayerIterStepCore {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (k' : ℕ) (hk' : k' + 1 ≤ C.maxDepth) (f : SymLayerFrame) (rest : List SymLayerFrame)
    (st : LayerBankState C.maxDepth C.numGates N) :
    List SymLayerFrame × LayerBankState C.maxDepth C.numGates N :=
  let L : Fin (C.maxDepth + 1) := ⟨k' + 1, by omega⟩
  let Lprev : Fin (C.maxDepth + 1) := ⟨k', by omega⟩
  match f.phase with
  | ⟨0, _⟩ =>
    ({ f with phase := ⟨1, by decide⟩ } :: rest,
      addChildSums C L Lprev false (bumpTbl C L true (applyLeaves C x L f.dir st)))
  | ⟨1, _⟩ =>
    (⟨true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨2, by decide⟩ } :: rest, st)
  | ⟨2, _⟩ =>
    ({ f with phase := ⟨3, by decide⟩ } :: rest,
      addChildSums C L Lprev false (accumLookup C L f.dir (addChildSums C L Lprev true st)))
  | ⟨3, _⟩ =>
    (⟨false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨4, by decide⟩ } :: rest, st)
  | ⟨4, _⟩ =>
    ({ f with phase := ⟨5, by decide⟩ } :: rest,
      addChildSums C L Lprev false (bumpTbl C L false (addChildSums C L Lprev true st)))
  | ⟨5, _⟩ =>
    (⟨true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨6, by decide⟩ } :: rest, st)
  | ⟨6, _⟩ =>
    ({ f with phase := ⟨7, by decide⟩ } :: rest,
      addChildSums C L Lprev false (accumLookup C L (!f.dir) (addChildSums C L Lprev true st)))
  | ⟨7, _⟩ =>
    (⟨false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨8, by decide⟩ } :: rest, st)
  | ⟨8, _⟩ =>
    (rest, addChildSums C L Lprev true st)

/-- One transition of the iterative symmetric-layer stack machine on `(stack, banks)`.
The top frame `f :: rest` operates at level `C.maxDepth - rest.length`. -/
@[expose] def symLayerIterStep {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    List SymLayerFrame × LayerBankState C.maxDepth C.numGates N →
      List SymLayerFrame × LayerBankState C.maxDepth C.numGates N
  | ([], st) => ([], st)
  | (f :: rest, st) =>
    match hk : C.maxDepth - rest.length with
    | 0 => (rest, applyLeaves C x ⟨0, Nat.zero_lt_succ _⟩ f.dir st)
    | k' + 1 => symLayerIterStepCore C x k' (by omega) f rest st

private theorem symLayerIterStep_eq_zero {N : ℕ} (C : SymLayerCircuit)
    (x : Fin C.numInputs → Bool) (f : SymLayerFrame) (rest : List SymLayerFrame)
    (st : LayerBankState C.maxDepth C.numGates N) (hk : C.maxDepth - rest.length = 0) :
    symLayerIterStep C x (f :: rest, st) =
      (rest, applyLeaves C x ⟨0, Nat.zero_lt_succ _⟩ f.dir st) := by
  unfold symLayerIterStep
  dsimp only
  split
  · rfl
  · omega

private theorem symLayerIterStep_eq_succ {N : ℕ} (C : SymLayerCircuit)
    (x : Fin C.numInputs → Bool) (k' : ℕ) (f : SymLayerFrame) (rest : List SymLayerFrame)
    (st : LayerBankState C.maxDepth C.numGates N) (hk : C.maxDepth - rest.length = k' + 1) :
    symLayerIterStep C x (f :: rest, st) =
      symLayerIterStepCore C x k' (by omega) f rest st := by
  unfold symLayerIterStep
  dsimp only
  split
  · omega
  · rename_i k'' heq
    have hkeq : k'' = k' := by omega
    subst hkeq
    rfl

/-- Exact step-for-step correspondence between `symLayerIterStep` and recursive `layerExec` at
every level `k ≤ C.maxDepth` (holds unconditionally for every `N : ℕ`). -/
theorem symLayerIterStep_run_level {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    ∀ (k : ℕ) (hk_le : k ≤ C.maxDepth) (rest : List SymLayerFrame),
      rest.length ≤ C.maxDepth → C.maxDepth - rest.length = k →
      ∀ (dir : Bool) (st : LayerBankState C.maxDepth C.numGates N),
      (symLayerIterStep C x)^[matPowIterSteps k] (⟨dir, ⟨0, by decide⟩⟩ :: rest, st) =
        (rest, layerExec C x k hk_le dir st)
  | 0, _, rest, _, hk, dir, st => by
    rw [matPowIterSteps_zero, Function.iterate_one, symLayerIterStep_eq_zero C x _ rest st hk]
    rfl
  | k + 1, hk_le, rest, hle, hk, dir, st => by
    have hlen1 : rest.length + 1 ≤ C.maxDepth := by omega
    have hsub1 : C.maxDepth - (rest.length + 1) = k := by omega
    have hquarter : ∀ (p0 p1 p2 : Fin 9) (cdir : Bool)
        (s s1 : LayerBankState C.maxDepth C.numGates N),
        symLayerIterStep C x (⟨dir, p0⟩ :: rest, s) = (⟨dir, p1⟩ :: rest, s1) →
        symLayerIterStep C x (⟨dir, p1⟩ :: rest, s1) =
          (⟨cdir, ⟨0, by decide⟩⟩ :: ⟨dir, p2⟩ :: rest, s1) →
        (symLayerIterStep C x)^[matPowIterSteps k + 1 + 1] (⟨dir, p0⟩ :: rest, s) =
          (⟨dir, p2⟩ :: rest, layerExec C x k (by omega) cdir s1) := by
      intro p0 p1 p2 cdir s s1 h0 h1
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, h0, h1]
      exact symLayerIterStep_run_level C x k (by omega) (⟨dir, p2⟩ :: rest) hlen1 hsub1 cdir s1
    have hsplit : matPowIterSteps (k + 1) =
        1 + (matPowIterSteps k + 1 + 1) + (matPowIterSteps k + 1 + 1) +
        (matPowIterSteps k + 1 + 1) + (matPowIterSteps k + 1 + 1) := by
      rw [matPowIterSteps_succ]
      omega
    rw [hsplit,
      Function.iterate_add_apply,
      hquarter ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ true st _
        (symLayerIterStep_eq_succ C x k _ rest _ hk)
        (symLayerIterStep_eq_succ C x k _ rest _ hk),
      Function.iterate_add_apply,
      hquarter ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ false _ _
        (symLayerIterStep_eq_succ C x k _ rest _ hk)
        (symLayerIterStep_eq_succ C x k _ rest _ hk),
      Function.iterate_add_apply,
      hquarter ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ true _ _
        (symLayerIterStep_eq_succ C x k _ rest _ hk)
        (symLayerIterStep_eq_succ C x k _ rest _ hk),
      Function.iterate_add_apply,
      hquarter ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ false _ _
        (symLayerIterStep_eq_succ C x k _ rest _ hk)
        (symLayerIterStep_eq_succ C x k _ rest _ hk),
      Function.iterate_one,
      symLayerIterStep_eq_succ C x k _ rest _ hk]
    rfl

/-- **Top-level specification of the iterative stack machine**: for any modulus `N` with
`C.maxFanIn < N`, in `4 ^ (C.maxDepth + 1) - 3` transitions, starting from `[⟨dir, 0⟩]`,
`symLayerIterStep` empties the stack, adds
`signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)` into every top-level output cell
`st.out ⟨C.maxDepth, _⟩ g`, and restores all lower banks, accumulators, and lookup tables. -/
theorem symLayerIterStep_spec {N : ℕ} (C : SymLayerCircuit) (hN : C.maxFanIn < N)
    (x : Fin C.numInputs → Bool) (dir : Bool) (st : LayerBankState C.maxDepth C.numGates N) :
    (symLayerIterStep C x)^[matPowIterSteps C.maxDepth] ([⟨dir, ⟨0, by decide⟩⟩], st) =
      ([], st.addOut ⟨C.maxDepth, Nat.lt_succ_self _⟩ fun g =>
        signedOne dir * BitString.bitVal (ZMod N) (C.evalGate x g)) := by
  have h := symLayerIterStep_run_level C x C.maxDepth le_rfl [] (Nat.zero_le _)
    (Nat.sub_zero _) dir st
  rw [h, layerExec_eq C hN x C.maxDepth le_rfl dir st]
  congr 2
  funext g
  simp [C.gateDepth_le g]

/-- Stack height never exceeds `C.maxDepth + 1` along any prefix of the iterative run. -/
theorem symLayerIterStep_stack_le {N : ℕ} (C : SymLayerCircuit) (x : Fin C.numInputs → Bool) :
    ∀ (t : ℕ) (stk : List SymLayerFrame), stk.length ≤ C.maxDepth + 1 →
      ∀ st : LayerBankState C.maxDepth C.numGates N,
        ((symLayerIterStep C x)^[t] (stk, st)).1.length ≤ C.maxDepth + 1
  | 0, _, hstk, _ => hstk
  | t + 1, [], _, st => by
    rw [Function.iterate_succ_apply]
    exact symLayerIterStep_stack_le C x t [] (Nat.zero_le _) st
  | t + 1, f :: rest, hstk, st => by
    rw [Function.iterate_succ_apply]
    refine symLayerIterStep_stack_le C x t _ ?_ _
    split
    · dsimp only
      simp only [List.length_cons] at hstk
      omega
    · rcases f with ⟨dir, ⟨ph, hph⟩⟩
      dsimp only [symLayerIterStepCore]
      interval_cases ph <;> dsimp only <;> simp only [List.length_cons] at hstk ⊢ <;> omega

/-- Integer code (`0..17`) of a `SymLayerFrame` (`dir` + `phase`). -/
@[expose] def encodeSymFrame (f : SymLayerFrame) : ℕ :=
  (if f.dir then 9 else 0) + f.phase.val

/-- Base-19 encoding of a `SymLayerFrame` stack into a single natural number (`0` for `[]`),
instantiating `encodeStackBase`. -/
abbrev encodeSymStack : List SymLayerFrame → ℕ :=
  encodeStackBase 19 encodeSymFrame

theorem encodeSymFrame_lt (f : SymLayerFrame) : encodeSymFrame f < 18 := by
  have := f.phase.isLt
  unfold encodeSymFrame
  cases f.dir <;> simp <;> omega

theorem encodeSymFrame_injective : Function.Injective encodeSymFrame := by
  rintro ⟨d₁, ⟨p₁, hp₁⟩⟩ ⟨d₂, ⟨p₂, hp₂⟩⟩ h
  unfold encodeSymFrame at h
  cases d₁ <;> cases d₂ <;>
    simp only [↓reduceIte, Bool.false_eq_true, zero_add] at h
  · have hp : p₁ = p₂ := by omega
    subst hp
    rfl
  · omega
  · omega
  · have hp : p₁ = p₂ := by omega
    subst hp
    rfl

theorem encodeSymStack_injective : Function.Injective encodeSymStack :=
  encodeStackBase_injective (fun f => by have := encodeSymFrame_lt f; omega)
    encodeSymFrame_injective

/-- Tight stack register bound: `encodeSymStack stk < 19 ^ stk.length`. -/
theorem encodeSymStack_lt_pow (stk : List SymLayerFrame) :
    encodeSymStack stk < 19 ^ stk.length :=
  encodeStackBase_lt_pow (fun f => by have := encodeSymFrame_lt f; omega) stk

/-- 5-bit-per-level stack register bound: `encodeSymStack stk < 32 ^ stk.length`. -/
theorem encodeSymStack_lt_pow_32 (stk : List SymLayerFrame) :
    encodeSymStack stk < 32 ^ stk.length :=
  (encodeSymStack_lt_pow stk).trans_le (Nat.pow_le_pow_left (by decide) stk.length)

end Cslib.Catalytic
