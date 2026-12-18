/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Combinators for strict oracle-PPT certificates

Derived combinators on `Cslib.Probability.IsOraclePPTOn` built over `Oracle.Composition`:
pointwise program equality, result-discarding sequencing and mapping, and `Option`/`Sum` branch
dispatch without `Inhabited` or dummy-value requirements.

## Main results

* `Cslib.Probability.IsOraclePPTOn.of_eq`: pointwise equality of programs preserves `IsOraclePPTOn`.
* `Cslib.Probability.IsOraclePPTOn.seq`, `.map_discard`: result-discarding sequencing and
  postprocessing.
* `Cslib.Probability.IsOraclePPTOn.optionElim`, `.sumElimSnd`, `.sumElim`: `Option` and `Sum`
  branch dispatch retaining the captured input without dummy defaults.
* `Cslib.Probability.IsOraclePPTOn.transport_snd`, `.of_sum_snd`, `.of_option_snd`: input-pair
  equivalence transport and `Sum`/`Option` second-component branch splitting.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Pointwise program equality preserves uniform strict oracle PPT. -/
theorem IsOraclePPTOn.of_eq {Op α β : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {f g : α → FunctionOracleComp Op β}
    (hf : IsOraclePPTOn input output f) (h : ∀ a, f a = g a) :
    IsOraclePPTOn input output g :=
  hf.congr fun a _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) (h a)

/-- Sequence two uniform strict oracle PPT programs, discarding the first result. -/
theorem IsOraclePPTOn.seq {Op α β γ : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {mid : β ↪ List Bool} {output : γ ↪ List Bool}
    {first : α → FunctionOracleComp Op β} {second : α → FunctionOracleComp Op γ}
    (hfirst : IsOraclePPTOn input mid first) (hsecond : IsOraclePPTOn input output second) :
    IsOraclePPTOn input output (fun a => first a >>= fun _ => second a) :=
  hfirst.bind_with (second := fun a _ => second a)
    (hsecond.preprocess (ComputableInPolyTime.fst input mid))

/-- Discard the result of a strict oracle PPT program and return a polynomial-time function of
the input. -/
theorem IsOraclePPTOn.map_discard {Op α β γ : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {mid : β ↪ List Bool} {output : γ ↪ List Bool}
    {program : α → FunctionOracleComp Op β} {f : α → γ}
    (hprogram : IsOraclePPTOn input mid program)
    (hf : ComputableInPolyTime f input output) :
    IsOraclePPTOn input output (fun a => (fun _ => f a) <$> program a) :=
  hprogram.map_with (f := fun a _ => f a) (hf.comp (ComputableInPolyTime.fst input mid))

/-- Dispatch a uniform strict oracle PPT program on a polynomial-time `Option` value, supplying
the unwrapped payload to the `some` branch without requiring `Inhabited`. -/
@[fun_prop]
theorem IsOraclePPTOn.optionElim {Op α β γ : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {payload : β ↪ List Bool} {output : γ ↪ List Bool}
    {opt : α → Option β} {onNone : α → FunctionOracleComp Op γ}
    {onSome : α → β → FunctionOracleComp Op γ}
    (hopt : ComputableInPolyTime opt input (encSilentOption payload))
    (hNone : IsOraclePPTOn input output onNone)
    (hSome : IsOraclePPTOn (encProd input payload) output (fun p => onSome p.1 p.2)) :
    IsOraclePPTOn input output (fun a => (opt a).elim (onNone a) (onSome a)) := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b⟩⟩
  · exact hNone.of_eq fun a => by cases opt a with | none => rfl | some x => exact isEmptyElim x
  · exact (IsOraclePPTOn.cond hopt.optionIsSome
      (hSome.preprocess (ComputableInPolyTime.id'.prod
        ((ComputableInPolyTime.optionGetD payload).comp
          (hopt.prod (ComputableInPolyTime.const b)))))
      hNone).of_eq fun a => by dsimp only [Function.comp_apply]; cases opt a <;> rfl

/-- Dispatch a uniform strict oracle PPT program on the `Sum` second component of its input pair,
without requiring `Inhabited` on either summand. -/
theorem IsOraclePPTOn.sumElimSnd {Op α β γ δ : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {onLeft : α × β → FunctionOracleComp Op δ} {onRight : α × γ → FunctionOracleComp Op δ}
    (hL : IsOraclePPTOn (encProd ea eb) ed onLeft)
    (hR : IsOraclePPTOn (encProd ea ec) ed onRight) :
    IsOraclePPTOn (encProd ea (encSum eb ec)) ed
      (fun z => z.2.elim (fun b => onLeft (z.1, b)) fun c => onRight (z.1, c)) := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨db⟩⟩ <;> rcases isEmpty_or_nonempty γ with hγ | ⟨⟨dc⟩⟩
  · exact hL.congr_enc (fun ⟨_, v⟩ => v.elim isEmptyElim isEmptyElim)
      (fun ⟨_, v⟩ => v.elim isEmptyElim isEmptyElim)
      (fun ⟨_, v⟩ => v.elim isEmptyElim isEmptyElim)
  · exact (hR.preprocess ((ComputableInPolyTime.fst ea _).prod
      ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const dc)
        ComputableInPolyTime.id').comp (ComputableInPolyTime.snd ea _)))).of_eq
      fun ⟨_, v⟩ => by cases v with | inl b => exact isEmptyElim b | inr _ => rfl
  · exact (hL.preprocess ((ComputableInPolyTime.fst ea _).prod
      ((ComputableInPolyTime.sumElim ComputableInPolyTime.id'
        (ComputableInPolyTime.const db)).comp (ComputableInPolyTime.snd ea _)))).of_eq
      fun ⟨_, v⟩ => by cases v with | inl _ => rfl | inr c => exact isEmptyElim c
  · exact (IsOraclePPTOn.cond
      ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const true)
        (ComputableInPolyTime.const false)).comp (ComputableInPolyTime.snd ea (encSum eb ec)))
      (hL.preprocess ((ComputableInPolyTime.fst ea _).prod
        ((ComputableInPolyTime.sumElim ComputableInPolyTime.id'
          (ComputableInPolyTime.const db)).comp (ComputableInPolyTime.snd ea _))))
      (hR.preprocess ((ComputableInPolyTime.fst ea _).prod
        ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const dc)
          ComputableInPolyTime.id').comp (ComputableInPolyTime.snd ea _))))).of_eq
      fun ⟨_, v⟩ => by cases v <;> rfl

/-- Dispatch a uniform strict oracle PPT program on a polynomial-time `Sum` value, supplying the
unwrapped payload to the selected branch without requiring `Inhabited` on either summand. -/
theorem IsOraclePPTOn.sumElim {Op α β γ δ : Type} [DecidableEq Op]
    {input : α ↪ List Bool} {encL : β ↪ List Bool} {encR : γ ↪ List Bool} {output : δ ↪ List Bool}
    {s : α → β ⊕ γ} {onLeft : α × β → FunctionOracleComp Op δ}
    {onRight : α × γ → FunctionOracleComp Op δ}
    (hs : ComputableInPolyTime s input (encSum encL encR))
    (hL : IsOraclePPTOn (encProd input encL) output onLeft)
    (hR : IsOraclePPTOn (encProd input encR) output onRight) :
    IsOraclePPTOn input output
      (fun a => (s a).elim (fun b => onLeft (a, b)) fun c => onRight (a, c)) :=
  (IsOraclePPTOn.sumElimSnd hL hR).preprocess (ComputableInPolyTime.id'.prod hs)

/-- Transport the second component of an `IsOraclePPTOn` input along a polynomial-time
equivalence, allowing a handler matching a custom inductive to be certified directly on its sum
encoding. -/
theorem IsOraclePPTOn.transport_snd {Op α β β' γ : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {eb' : β' ↪ List Bool} {eg : γ ↪ List Bool}
    (e : β ≃ β') (he : ComputableInPolyTime e eb eb')
    {f : α × β → FunctionOracleComp Op γ}
    (hf : IsOraclePPTOn (encProd ea eb') eg fun p => f (p.1, e.symm p.2)) :
    IsOraclePPTOn (encProd ea eb) eg f :=
  (hf.preprocess ((ComputableInPolyTime.fst ea eb).prod
    (he.comp (ComputableInPolyTime.snd ea eb)))).of_eq fun ⟨_, _⟩ => by
      dsimp only [Function.comp_def]; rw [e.symm_apply_apply]

/-- Split a `Sum` second input of an `IsOraclePPTOn` goal directly on `Sum.inl` and `Sum.inr`
without restating branch bodies. -/
theorem IsOraclePPTOn.of_sum_snd {Op α β γ δ : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {f : α × (β ⊕ γ) → FunctionOracleComp Op δ}
    (hl : IsOraclePPTOn (encProd ea eb) ed fun p => f (p.1, .inl p.2))
    (hr : IsOraclePPTOn (encProd ea ec) ed fun p => f (p.1, .inr p.2)) :
    IsOraclePPTOn (encProd ea (encSum eb ec)) ed f :=
  (IsOraclePPTOn.sumElimSnd hl hr).of_eq fun ⟨_, s⟩ => by cases s <;> rfl

/-- Split an `Option` second input of an `IsOraclePPTOn` goal directly on `none` and `some`
without restating branch bodies. -/
theorem IsOraclePPTOn.of_option_snd {Op α β δ : Type} [DecidableEq Op]
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ed : δ ↪ List Bool}
    {f : α × Option β → FunctionOracleComp Op δ}
    (hn : IsOraclePPTOn ea ed fun a => f (a, none))
    (hs : IsOraclePPTOn (encProd ea eb) ed fun p => f (p.1, some p.2)) :
    IsOraclePPTOn (encProd ea (encSilentOption eb)) ed f :=
  (IsOraclePPTOn.optionElim (opt := fun p : α × Option β => p.2)
    (onNone := fun p => f (p.1, none))
    (onSome := fun p b => f (p.1, some b))
    (ComputableInPolyTime.snd ea (encSilentOption eb))
    (hn.preprocess (ComputableInPolyTime.fst ea (encSilentOption eb)))
    ((hs.preprocess (((ComputableInPolyTime.fst ea (encSilentOption eb)).comp
      (ComputableInPolyTime.fst _ eb)).prod (ComputableInPolyTime.snd _ eb))).of_eq
      fun _ => rfl)).of_eq fun ⟨_, o⟩ => by cases o <;> rfl

end Cslib.Probability
