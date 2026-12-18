/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Cases
import CslibFrontier.Tactic.EncLen

/-!
# Case analysis within linear work space

Case analysis on a tagged sum or option preserves space linear in the encoded input.
The implementations reuse the native case combinators, forgetting their time bounds.
The `…_of_branches` and `linear_option…` forms let `CslibFrontier.Tactic.Space` discharge
linear-space `Sum` and `Option` eliminations directly by branch analysis.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

variable {π α β ε : Type} {encP : π ↪ List Bool} {encA : α ↪ List Bool}
  {encB : β ↪ List Bool} {encE : ε ↪ List Bool}

/-- Linear-space branches give linear-space case analysis on the second component. -/
theorem sumElimSnd {f : π × α → ε} {g : π × β → ε}
    (hf : ComputableInSpaceWithOutput f (encProd encP encA) encE
      fun p => (encProd encP encA p).length)
    (hg : ComputableInSpaceWithOutput g (encProd encP encB) encE
      fun p => (encProd encP encB p).length) :
    ComputableInSpaceWithOutput
      (fun p : π × (α ⊕ β) => p.2.elim (fun a => f (p.1, a)) (fun b => g (p.1, b)))
      (encProd encP (encSum encA encB)) encE
      (fun p => (encProd encP (encSum encA encB) p).length) := by
  obtain ⟨_, hf⟩ := hf.exists_inO
  obtain ⟨_, hg⟩ := hg.exists_inO
  refine (of_inO (ComputableInOWithOutput.sumElimSnd hf hg)).weaken ⟨2, ?_⟩
  rintro ⟨p, a | b⟩ <;> enc_len [Sum.elim_inl, Sum.elim_inr]

/-- Inspecting an option and running its selected linear-space branch uses linear space. -/
theorem optionElimSnd {f : π → ε} {g : π × α → ε}
    (hf : ComputableInSpaceWithOutput f encP encE fun p => (encP p).length)
    (hg : ComputableInSpaceWithOutput g (encProd encP encA) encE
      fun p => (encProd encP encA p).length) :
    ComputableInSpaceWithOutput
      (fun p : π × Option α => p.2.elim (f p.1) (fun a => g (p.1, a)))
      (encProd encP (encSilentOption encA)) encE
      (fun p => (encProd encP (encSilentOption encA) p).length) := by
  obtain ⟨_, hf⟩ := hf.exists_inO
  obtain ⟨_, hg⟩ := hg.exists_inO
  refine (of_inO (ComputableInOWithOutput.optionElimSnd hf hg)).weaken ⟨2, ?_⟩
  rintro ⟨p, _ | a⟩ <;> enc_len [Option.elim_none, Option.elim_some]

/-- Linear-space case analysis on an option without an auxiliary parameter. -/
theorem optionElim (fallback : ε) {g : α → ε}
    (hg : ComputableInSpaceWithOutput g encA encE fun a => (encA a).length) :
    ComputableInSpaceWithOutput (fun s : Option α => s.elim fallback g) (encSilentOption encA) encE
      (fun s => (encSilentOption encA s).length) := by
  have hcase := optionElimSnd (budget_const (encIn := encUnit) (encB := encE) fallback)
    (budget_comp_linear hg (snd encUnit encA))
  have hid :
    ComputableInSpaceWithOutput (fun s : Option α => s) (encSilentOption encA)
    (encSilentOption encA)
      (fun s => (encSilentOption encA s).length) :=
    of_inO ComputableInDegree.id'.inO_one
  exact (budget_comp_linear hcase
    (budget_prod (budget_const ()) hid)).of_enc_eq fun s => by
      cases s <;> rfl

/-- Case analysis on the first component preserves a shared second parameter. -/
theorem sumElimFst {f : α × π → ε} {g : β × π → ε}
    (hf : ComputableInSpaceWithOutput f (encProd encA encP) encE
      fun p => (encProd encA encP p).length)
    (hg : ComputableInSpaceWithOutput g (encProd encB encP) encE
      fun p => (encProd encB encP p).length) :
    ComputableInSpaceWithOutput
      (fun p : (α ⊕ β) × π => p.1.elim (fun a => f (a, p.2)) (fun b => g (b, p.2)))
      (encProd (encSum encA encB) encP) encE
      (fun p => (encProd (encSum encA encB) encP p).length) := by
  have hf' := budget_comp_linear hf (budget_prod (snd encP encA) (fst encP encA))
  have hg' := budget_comp_linear hg (budget_prod (snd encP encB) (fst encP encB))
  exact budget_comp_linear (sumElimSnd hf' hg')
    (budget_prod (snd (encSum encA encB) encP) (fst (encSum encA encB) encP))

/-- Linear-space case analysis without an auxiliary parameter. -/
theorem sumElim {f : α → ε} {g : β → ε}
    (hf : ComputableInSpaceWithOutput f encA encE fun a => (encA a).length)
    (hg : ComputableInSpaceWithOutput g encB encE fun b => (encB b).length) :
    ComputableInSpaceWithOutput (Sum.elim f g) (encSum encA encB) encE
      (fun s => (encSum encA encB s).length) := by
  have hf' := budget_comp_linear hf (snd encUnit encA)
  have hg' := budget_comp_linear hg (snd encUnit encB)
  have hcase := sumElimSnd hf' hg'
  have hid : ComputableInSpaceWithOutput (fun s : α ⊕ β => s) (encSum encA encB)
      (encSum encA encB) (fun s => (encSum encA encB s).length) :=
    of_inO ComputableInDegree.id'.inO_one
  exact (budget_comp_linear hcase
    (budget_prod (budget_const ()) hid)).of_enc_eq fun s => by
      cases s <;> rfl

/-- Linear-space sum elimination directly on a function `f : α ⊕ β → ε`. -/
theorem sumElim_of_branches {f : α ⊕ β → ε}
    (hl : ComputableInSpaceWithOutput (fun a => f (.inl a)) encA encE fun a => (encA a).length)
    (hr : ComputableInSpaceWithOutput (fun b => f (.inr b)) encB encE fun b => (encB b).length) :
    ComputableInSpaceWithOutput f (encSum encA encB) encE fun s => (encSum encA encB s).length :=
  (sumElim hl hr).of_enc_eq fun | .inl _ => rfl | .inr _ => rfl

/-- Linear-space sum elimination on the first component of a pair. -/
theorem sumElimFst_of_branches {f : (α ⊕ β) × π → ε}
    (hl : ComputableInSpaceWithOutput (fun p : α × π => f (.inl p.1, p.2)) (encProd encA encP) encE
      fun p => (encProd encA encP p).length)
    (hr : ComputableInSpaceWithOutput (fun p : β × π => f (.inr p.1, p.2)) (encProd encB encP) encE
      fun p => (encProd encB encP p).length) :
    ComputableInSpaceWithOutput f (encProd (encSum encA encB) encP) encE
      fun p => (encProd (encSum encA encB) encP p).length :=
  (sumElimFst hl hr).of_enc_eq fun | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl

/-- Linear-space sum elimination on the second component of a pair. -/
theorem sumElimSnd_of_branches {f : π × (α ⊕ β) → ε}
    (hl : ComputableInSpaceWithOutput (fun p : π × α => f (p.1, .inl p.2)) (encProd encP encA) encE
      fun p => (encProd encP encA p).length)
    (hr : ComputableInSpaceWithOutput (fun p : π × β => f (p.1, .inr p.2)) (encProd encP encB) encE
      fun p => (encProd encP encB p).length) :
    ComputableInSpaceWithOutput f (encProd encP (encSum encA encB)) encE
      fun p => (encProd encP (encSum encA encB) p).length :=
  (sumElimSnd hl hr).of_enc_eq fun | ⟨_, .inl _⟩ => rfl | ⟨_, .inr _⟩ => rfl

/-- Linear-space option elimination on the second component of a pair. -/
theorem optionElimSnd_of_branches {f : π × Option α → ε}
    (hn : ComputableInSpaceWithOutput (fun p : π => f (p, none)) encP encE fun p => (encP p).length)
    (hs : ComputableInSpaceWithOutput (fun p : π × α => f (p.1, some p.2)) (encProd encP encA) encE
      fun p => (encProd encP encA p).length) :
    ComputableInSpaceWithOutput f (encProd encP (encSilentOption encA)) encE
      fun p => (encProd encP (encSilentOption encA) p).length :=
  (optionElimSnd hn hs).of_enc_eq fun | ⟨_, none⟩ => rfl | ⟨_, some _⟩ => rfl

/-- Linear-space case analysis on a computed option, keeping the full input available in both
branches. -/
theorem linear_optionElim {γ : Type} {encG : γ ↪ List Bool}
    {o : γ → Option α} {f : γ → ε} {g : γ → α → ε}
    (ho : ComputableInSpaceWithOutput o encG (encSilentOption encA) fun x => (encG x).length)
    (hf : ComputableInSpaceWithOutput f encG encE fun x => (encG x).length)
    (hg : ComputableInSpaceWithOutput (fun p : γ × α => g p.1 p.2) (encProd encG encA) encE
      fun p => (encProd encG encA p).length) :
    ComputableInSpaceWithOutput (fun x => (o x).elim (f x) (g x)) encG encE fun x =>
      (encG x).length :=
  (budget_comp_linear (optionElimSnd hf hg)
    (budget_prod (of_inO ComputableInDegree.id'.inO_one) ho)).of_enc_eq fun x => by
    cases o x <;> rfl

/-- Pattern-matching (`Option.casesOn`) form of `linear_optionElim`. -/
theorem linear_optionCasesOn {γ : Type} {encG : γ ↪ List Bool}
    {o : γ → Option α} {f : γ → ε} {g : γ → α → ε}
    (ho : ComputableInSpaceWithOutput o encG (encSilentOption encA) fun x => (encG x).length)
    (hf : ComputableInSpaceWithOutput f encG encE fun x => (encG x).length)
    (hg : ComputableInSpaceWithOutput (fun p : γ × α => g p.1 p.2) (encProd encG encA) encE
      fun p => (encProd encG encA p).length) :
    ComputableInSpaceWithOutput (fun x => Option.casesOn (o x) (f x) (g x)) encG encE
      fun x => (encG x).length :=
  (linear_optionElim ho hf hg).of_enc_eq fun x => by cases o x <;> rfl

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
