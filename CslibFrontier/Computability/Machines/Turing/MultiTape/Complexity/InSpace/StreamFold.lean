/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import Mathlib.Tactic.Linarith

/-!
# Streaming bit-list folds within a fixed workspace budget

`Turing.MultiTapeTM.ComputableInSpaceWithOutput.foldl_bits` streams a raw bit list `l : List Bool`
through a
linear-space transition `step : σ → Bool → σ` without copying `l` onto a work tape, provided every
prefix fold stays within a constant multiple of the initial state's encoded length.
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.foldl_bits_context` lifts this to stored registers
`r : ρ`
next to a read-only context `a : α` whose bit word `proj a` is computed in logarithmic space,
charging only `(encR r).length + (encA a).length.log2`.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.foldl_bits`: stream a raw bit word through a
  linear-space
  bounded-state transition.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.foldl_bits_context`: stream a logspace-projected
  bit word
  from a read-only context through a linear-space bounded-state transition starting from stored
  registers.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- Stream a raw bit word through a linear-space state transition whose prefix states stay within a
constant multiple of the initial state size, charging only the initial state's encoded length. -/
theorem foldl_bits {σ : Type} {encS : σ ↪ List Bool} {step : σ → Bool → σ}
    (hstep :
      ComputableInSpaceWithOutput (fun p : σ × Bool => step p.1 p.2) (encProd encS encBool) encS
      fun p => (encProd encS encBool p).length)
    (hbound : ∃ c, ∀ (s₀ : σ) (l : List Bool) (i : ℕ), i ≤ l.length →
      (encS ((l.take i).foldl step s₀)).length ≤ c * ((encS s₀).length + 1)) :
    ComputableInSpaceWithOutput (fun p : σ × List Bool => p.2.foldl step p.1)
      (encProd encS encBits) encS fun p => (encS p.1).length := by
  obtain ⟨ts, cs, hstepM, -⟩ := hstep
  obtain ⟨cb, hcb⟩ := hbound
  let B (p : σ × List Bool) := cb * ((encS p.1).length + 1)
  let Q (p : σ × List Bool) := cs * (2 * B p + 3)
  let R (p : σ × List Bool) (i : ℕ) :=
    ts ((p.2.take i).foldl step p.1, p.2.getD i false) + 2 * B p + 1
  obtain ⟨cf, hfoldM⟩ := hstepM.foldl_bits_pair_stream_sum (R := R) (Q := Q) (B := B)
    (fun p i hi => by
      have h1 := hcb p.1 p.2 i hi.le
      have h2 := hcb p.1 p.2 (i + 1) hi
      dsimp only [R, B] at h1 h2 ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      omega)
    (fun p i hi => by
      have h1 := hcb p.1 p.2 i hi.le
      dsimp only [Q, B] at h1 ⊢
      refine Nat.mul_le_mul_left cs ?_
      simp only [length_encProd, encBool_apply, List.length_singleton]
      omega)
    (fun p i hi => hcb p.1 p.2 i hi)
  refine ⟨_, max (cf * (cs * (2 * cb + 3) + cb + 1)) cb,
    hfoldM.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
  · refine (Nat.mul_le_mul_left cf ?_).trans
      ((Nat.mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
    dsimp only [Q, B]
    have hL : 1 ≤ (encS p.1).length + 1 := Nat.succ_pos _
    generalize (encS p.1).length + 1 = L at hL ⊢
    nlinarith
  · have hfin := hcb p.1 p.2 p.2.length le_rfl
    rw [List.take_length] at hfin
    exact hfin.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

/-- Stream a logspace-projected bit word through a linear-space state transition whose states stay
within a constant multiple of the initial state size, charging only the registers and the logarithm
of the read-only input length. -/
theorem foldl_bits_context {α ρ σ : Type} {encA : α ↪ List Bool} {encR : ρ ↪ List Bool}
    {encS : σ ↪ List Bool} {init : ρ → σ} {proj : α → List Bool} {step : σ → Bool → σ}
    (hinit : ComputableInSpaceWithOutput init encR encS fun r => (encR r).length)
    (hproj : ComputableInLogSpace proj encA encBits)
    (hstep :
      ComputableInSpaceWithOutput (fun p : σ × Bool => step p.1 p.2) (encProd encS encBool) encS
      fun p => (encProd encS encBool p).length)
    (hbound : ∃ c, ∀ (s₀ : σ) (l : List Bool) (i : ℕ), i ≤ l.length →
      (encS ((l.take i).foldl step s₀)).length ≤ c * ((encS s₀).length + 1)) :
    ComputableInSpaceWithOutput (fun p : ρ × α => (proj p.2).foldl step (init p.1))
      (encProd encR encA) encS
      fun p => (encR p.1).length + (encA p.2).length.log2 := by
  have hfoldA : ComputableInSpaceWithOutput (fun q : σ × α => (proj q.2).foldl step q.1)
      (encProd encS encA) encS fun q => (encS q.1).length + (encA q.2).length.log2 :=
    (foldl_bits hstep hbound).comp_logSpace_context (f := fun q : σ × α => (q.1, proj q.2))
      (S := fun a => (encA a).length.log2)
      (ComputableInLogSpace.pair (.fst encS encA) (hproj.comp' (.snd encS encA)))
      (.of_le fun _ => Nat.le_add_right _ _)
      fun _ => le_rfl
  have hinitP : ComputableInSpaceWithOutput (fun p : ρ × α => init p.1) (encProd encR encA) encS
      fun p => (encR p.1).length + (encA p.2).length.log2 :=
    budget_comp_linear hinit (budget_registers (.refl _))
  exact budget_let (S := fun a => (encA a).length.log2)
    hinitP hfoldA (.refl _) (.of_le fun _ => Nat.le_add_left _ _)

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
