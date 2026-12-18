/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# The union of two nondeterministic query machines

`Turing.NondeterministicQueryMachine.union M N` spends its first choice on selecting one of `M`
and `N`, and then runs the selected machine, keeping the state of the other one unchanged. It
accepts exactly when `M` or `N` accepts
(`Turing.NondeterministicQueryMachine.union_accepts_iff`). Its state is the pair of states and the
selection, so its parts are computable in linear space when those of `M` and `N` are
(`Turing.NondeterministicQueryMachine.union_next_inSpace` and its siblings).

## Main definitions

* `Turing.NondeterministicQueryMachine.UnionState`: both states and the selection.
* `Turing.NondeterministicQueryMachine.union`: the union of two machines.

## Main results

* `Turing.NondeterministicQueryMachine.union_accepts_iff`: the union accepts exactly when one of
  the machines accepts.
* `Turing.NondeterministicQueryMachine.union_query_inSpace`,
  `Turing.NondeterministicQueryMachine.union_next_inSpace`,
  `Turing.NondeterministicQueryMachine.union_halted_inSpace`,
  `Turing.NondeterministicQueryMachine.union_accept_inSpace`: its parts in linear space.
-/

@[expose] public section

namespace Turing.NondeterministicQueryMachine

open MultiTapeTM ComputableInSpaceWithOutput

/-- The state of the union of two machines: the states of both, and which one runs (`none` before
the first choice, `some false` for the first machine and `some true` for the second). -/
structure UnionState (σ τ : Type) where
  /-- The state of the first machine. -/
  left : σ
  /-- The state of the second machine. -/
  right : τ
  /-- The selected machine, once chosen. -/
  side : Option Bool

/-- States of the union, as their fields. -/
enc_structure eUnion (σ : Type) (τ : Type) (eS : σ ↪ List Bool) (eT : τ ↪ List Bool) :
    UnionState σ τ where
  left : eS, right : eT, side : (encSilentOption encBool)

variable {σ τ : Type} (M : NondeterministicQueryMachine σ) (N : NondeterministicQueryMachine τ)

/-- **The union of two machines**: the first choice selects one of them, which then runs. -/
def union : NondeterministicQueryMachine (UnionState σ τ) where
  init := ⟨M.init, N.init, none⟩
  query s := if s.side.getD false then N.query s.right else M.query s.left
  next p :=
    let ⟨s, ⟨read, choice⟩⟩ := p
    if s.side.isSome then
      if s.side.getD false then ⟨s.left, N.next (s.right, read, choice), s.side⟩
      else ⟨M.next (s.left, read, choice), s.right, s.side⟩
    else ⟨s.left, s.right, some choice⟩
  halted s := s.side.isSome && if s.side.getD false then N.halted s.right else M.halted s.left
  accept s := if s.side.getD false then N.accept s.right else M.accept s.left

variable {M N} (x : List Bool)

theorem replay_union_left (cs : List Bool) (s : σ) (t : τ) :
    (union M N).replay x cs ⟨s, t, some false⟩ = ⟨M.replay x cs s, t, some false⟩ := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [replay_cons, replay_cons, ← ih]
    congr 1
    cases h : M.halted s
    · simp [step, union, h, read]
    · simp [step, union, h]

theorem replay_union_right (cs : List Bool) (s : σ) (t : τ) :
    (union M N).replay x cs ⟨s, t, some true⟩ = ⟨s, N.replay x cs t, some true⟩ := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
    rw [replay_cons, replay_cons, ← ih]
    congr 1
    cases h : N.halted t
    · simp [step, union, h, read]
    · simp [step, union, h]

theorem step_union_none (s : σ) (t : τ) (c : Bool) :
    (union M N).step x ⟨s, t, none⟩ c = ⟨s, t, some c⟩ := by
  simp [step, union]

/-- **The union accepts exactly when one of the machines accepts.** -/
theorem union_accepts_iff (s : σ) (t : τ) :
    ((union M N).withInit ⟨s, t, none⟩).Accepts x ↔
      (M.withInit s).Accepts x ∨ (N.withInit t).Accepts x := by
  simp only [Accepts, run_withInit]
  dsimp only [withInit]
  constructor
  · rintro ⟨_ | ⟨c, cs⟩, hh, ha⟩
    · simp [union] at hh
    · rw [replay_cons, step_union_none] at hh ha
      cases c
      · rw [replay_union_left] at hh ha
        simp only [union, Option.isSome_some, Option.getD_some, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte] at hh ha
        exact .inl ⟨cs, hh, ha⟩
      · rw [replay_union_right] at hh ha
        simp only [union, Option.isSome_some, Option.getD_some, Bool.true_and,
          ↓reduceIte] at hh ha
        exact .inr ⟨cs, hh, ha⟩
  · rintro (⟨cs, hh, ha⟩ | ⟨cs, hh, ha⟩)
    · refine ⟨false :: cs, ?_, ?_⟩
      · rw [replay_cons, step_union_none, replay_union_left]
        simpa [union] using hh
      · rw [replay_cons, step_union_none, replay_union_left]
        simpa [union] using ha
    · refine ⟨true :: cs, ?_, ?_⟩
      · rw [replay_cons, step_union_none, replay_union_right]
        simpa [union] using hh
      · rw [replay_cons, step_union_none, replay_union_right]
        simpa [union] using ha

/-! ### The parts, in linear space -/

section Certificates

variable {encS : σ ↪ List Bool} {encT : τ ↪ List Bool}

theorem union_query_inSpace
    (hM : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hN : ComputableInSpaceWithOutput N.query encT encNat fun s => (encT s).length) :
    ComputableInSpaceWithOutput (union M N).query (eUnion σ τ encS encT) encNat
      fun s => (eUnion σ τ encS encT s).length := by
  space [union]

theorem union_halted_inSpace
    (hM : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length)
    (hN : ComputableInSpaceWithOutput N.halted encT encBool fun s => (encT s).length) :
    ComputableInSpaceWithOutput (union M N).halted (eUnion σ τ encS encT) encBool
      fun s => (eUnion σ τ encS encT s).length := by
  space [union]

theorem union_accept_inSpace
    (hM : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (hN : ComputableInSpaceWithOutput N.accept encT encBool fun s => (encT s).length) :
    ComputableInSpaceWithOutput (union M N).accept (eUnion σ τ encS encT) encBool
      fun s => (eUnion σ τ encS encT s).length := by
  space [union]

theorem union_next_inSpace
    (hM :
      ComputableInSpaceWithOutput M.next
      (encProd encS (encProd (encSilentOption encBool) encBool)) encS
      fun p => (encProd encS (encProd (encSilentOption encBool) encBool) p).length)
    (hN :
      ComputableInSpaceWithOutput N.next
      (encProd encT (encProd (encSilentOption encBool) encBool)) encT
      fun p => (encProd encT (encProd (encSilentOption encBool) encBool) p).length) :
    ComputableInSpaceWithOutput (union M N).next
      (encProd (eUnion σ τ encS encT) (encProd (encSilentOption encBool) encBool))
        (eUnion σ τ encS encT)
      fun p => (encProd (eUnion σ τ encS encT) (encProd (encSilentOption encBool) encBool)
        p).length := by
  space [union]

end Certificates

/-- The size of a state of the union, in the sizes of the states of the machines. -/
theorem length_eUnion_le {encS : σ ↪ List Bool} {encT : τ ↪ List Bool} (s : UnionState σ τ) :
    (eUnion σ τ encS encT s).length ≤ 2 * (encS s.left).length + 2 * (encT s.right).length + 8 := by
  obtain ⟨l, r, _ | b⟩ := s <;> enc_len [eUnion_apply]

end Turing.NondeterministicQueryMachine
