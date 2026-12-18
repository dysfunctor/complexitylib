/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.CallRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Procedures without scripts

A procedure with a script ends for any answers to its requests. A search, for instance of the tree
of a configuration, ends for the right answers only. It is a *raw* procedure: frames and the answer
on a frame, with a relation describing its runs for given answers.

## Main definitions

* `Turing.MultiTapeTM.RawProc`: raw procedures.
* `Turing.MultiTapeTM.RawProc.RunsTo`: the runs of a raw procedure.

## Main results

* `Turing.MultiTapeTM.RawProc.RunsTo.congr`: runs depend on the answers that occur.
* `Turing.MultiTapeTM.RawProc.RunsTo.calls`: the runs of a body that follows a raw procedure.
-/

public section

namespace Turing.MultiTapeTM

open CallStack ComputableInSpaceWithOutput

/-- The framed parameters and frame, followed by the optional returned value. -/
abbrev encProcViewInput {Par Z β : Type} (ep : Par ↪ List Bool) (ez : Z ↪ List Bool)
    (eb : β ↪ List Bool) : Par × Z × Option β ↪ List Bool :=
  encProd ep (encProd ez (encSilentOption eb))

/-- The call tag and framed successor state and request, or the result tag and value. -/
abbrev encProcViewOutput {Z Q R : Type} (ez : Z ↪ List Bool) (eq : Q ↪ List Bool)
    (er : R ↪ List Bool) : (Z × Q) ⊕ R ↪ List Bool :=
  encSum (encProd ez eq) er

/-- A procedure with parameters `Par`, requests `Q`, answers `β` and results `R`, without a
script. -/
structure RawProc {Par Q β R : Type} (encP : Par ↪ List Bool) (encQ : Q ↪ List Bool)
    (encB : β ↪ List Bool) (encR : R ↪ List Bool) where
  /-- The frames. -/
  Z : Type
  /-- The encoding of the frames. -/
  enc : Z ↪ List Bool
  /-- The first frame. -/
  start : Par → Z
  /-- The answer on a frame and a returned value. -/
  view : Par × (Z × Option β) → (Z × Q) ⊕ R
  /-- The frames that may be saved at a request. -/
  Saves : Par → Z → Q → Prop
  start_space : ComputableInSpaceWithOutput start encP enc fun p => (encP p).length
  view_space : ComputableInSpaceWithOutput view (encProcViewInput encP enc encB)
    (encProcViewOutput enc encQ encR) fun p => (encProcViewInput encP enc encB p).length

variable {Par Q β R σ : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encR : R ↪ List Bool}

namespace RawProc

/-- The answer of a procedure that may not have started. -/
@[expose] def again (k : RawProc encP encQ encB encR) (x : Par) (z : Option k.Z) (o : Option β) :
    (k.Z × Q) ⊕ R :=
  z.elim (k.view (x, (k.start x, none))) fun z => k.view (x, (z, o))

theorem again_eq (k : RawProc encP encQ encB encR) (x : Par) (z : Option k.Z) (o : Option β) :
    again k x z o = k.view (x, z.elim (k.start x, none) fun z => (z, o)) := by
  cases z <;> rfl

theorem again_space (k : RawProc encP encQ encB encR) :
    ComputableInSpaceWithOutput (fun p : (Par × Option β) × Option k.Z => again k p.1.1 p.2 p.1.2)
      (encProd (encProd encP (encSilentOption encB)) (encSilentOption k.enc))
      (encProcViewOutput k.enc encQ encR)
      fun p =>
        (encProd (encProd encP (encSilentOption encB)) (encSilentOption k.enc) p).length := by
  have hx := fst encP (encSilentOption encB)
  have h₁ := budget_comp_linear k.view_space (budget_prod hx
    (budget_prod (budget_comp_linear k.start_space hx) (budget_const none)))
  have hp := fst (encProd encP (encSilentOption encB)) k.enc
  have h₂ := budget_comp_linear k.view_space (budget_prod hp.fst'
    (budget_prod (snd (encProd encP (encSilentOption encB)) k.enc) hp.snd'))
  exact optionElimSnd h₁ h₂

variable (k : RawProc encP encQ encB encR)

/-- The runs of a raw procedure from a frame, a returned value and a state, if `oracle` answers the
requests. -/
inductive RunsTo (x : Par) (oracle : Q → σ → β × σ) : k.Z × Option β → σ → R × σ → Prop
  /-- A result. -/
  | ret {c : k.Z × Option β} {s : σ} {r : R} : k.view (x, c) = .inr r → RunsTo x oracle c s (r, s)
  /-- A request. -/
  | ask {c : k.Z × Option β} {s : σ} {z : k.Z} {q : Q} {t : R × σ} : k.view (x, c) = .inl (z, q) →
    k.Saves x z q → RunsTo x oracle (z, some (oracle q s).1) (oracle q s).2 t →
    RunsTo x oracle c s t

variable {k} {x : Par} {oracle oracle' : Q → σ → β × σ} {c : k.Z × Option β} {s : σ} {t t' : R × σ}

/-- Runs are deterministic. -/
theorem RunsTo.unique (h : k.RunsTo x oracle c s t) (h' : k.RunsTo x oracle c s t') : t = t' := by
  induction h with
  | ret hv =>
    cases h' with
    | ret hv' => rw [hv] at hv'; rw [Sum.inr.inj hv']
    | ask hv' => rw [hv] at hv'; simp at hv'
  | ask hv _ _ ih =>
    cases h' with
    | ret hv' => rw [hv] at hv'; simp at hv'
    | ask hv' _ h =>
      rw [hv] at hv'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj hv')
      exact ih h

/-- Runs depend on the answers that occur only, at states that satisfy an invariant. -/
theorem RunsTo.congr {Inv : σ → Prop} (h : k.RunsTo x oracle c s t)
    (ho : ∀ z q s, k.Saves x z q → Inv s → oracle q s = oracle' q s ∧ Inv (oracle q s).2)
    (hs : Inv s) : k.RunsTo x oracle' c s t ∧ Inv t.2 := by
  induction h with
  | ret hv => exact ⟨.ret hv, hs⟩
  | ask hv hS _ ih =>
    obtain ⟨h₁, h₂⟩ := ho _ _ _ hS hs
    obtain ⟨h₃, h₄⟩ := ih h₂
    exact ⟨.ask hv hS (h₁ ▸ h₃), h₄⟩

variable {α φ : Type} {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
  {encF : φ ↪ List Bool} {encS : σ ↪ List Bool} {a : α} {W n : ℕ} {l : List φ}

/-- **A body that answers like a raw procedure has its runs.** The first control `c₀` is answered
like the frame `c`. Above the waiting frames `l` the body answers on the frames `frame z` like the
procedure, without a change of the state, and requests are answered by the runs of their frames.
The final answer and the child runs satisfy the same answer predicate. -/
theorem RunsTo.calls {k : RawProc encP encQ encB encB} {frame : k.Z → φ} {child : Q → φ}
    {Inv : σ → Prop} {c : k.Z × Option β} {t : β × σ} (h : k.RunsTo x oracle c s t)
    {c₀ : φ × Option β} (h₀ : ∀ s, Inv s → body (((c₀, l), s), a) =
      ((k.view (x, c)).map (fun q => (frame q.1, child q.2)) id, s))
    (hbody : ∀ (c : k.Z × Option β) s, Inv s → body ((((frame c.1, c.2), l), s), a) =
      ((k.view (x, c)).map (fun q => (frame q.1, child q.2)) id, s))
    (hlen₀ : (encF c₀.1).length ≤ W) (hlen : ∀ z q, k.Saves x z q → (encF (frame z)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (AnswerOk : β → Prop)
    (hchild : ∀ z q s, k.Saves x z q → Inv s → Inv (oracle q s).2 ∧
      ∃ n₁, (encF (frame z)).length + 1 + n₁ ≤ n ∧
        Calls body encF encS a W (frame z :: l) ((child q, none), s) n₁ (oracle q s) AnswerOk)
    (hs : Inv s) (hanswer : AnswerOk t.1) :
    Calls body encF encS a W l (c₀, s) n t AnswerOk := by
  induction h generalizing c₀ with
  | ret hr => exact .ret (by rw [h₀ _ hs, hr]; rfl) hlen₀ (hS _ hs) hanswer
  | ask hv hok _ ih =>
    obtain ⟨hs', n₁, hn₁, hrun⟩ := hchild _ _ _ hok hs
    exact .call (by rw [h₀ _ hs, hv]; rfl) hlen₀ (hS _ hs) hrun
      (ih (hbody (_, some _)) (hlen _ _ hok) hs' hanswer) hn₁ le_rfl

end RawProc

end Turing.MultiTapeTM
