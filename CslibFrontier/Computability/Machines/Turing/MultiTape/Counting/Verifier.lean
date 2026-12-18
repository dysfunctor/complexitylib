/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import Cslib.Computability.Encoding.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ClockedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds

/-!
# Native parsimonious guess-and-verify machines

Specialize the native machines of `Counting.ClockedVerifier` to polynomial witness lengths
and polynomial-time Boolean verifiers. The verifier budget uses the exact length of a
framed instance and witness. Enlarging the machine clock to a polynomial in the input
length preserves every output occurrence. The contracts concern encoded instances.

## Main results

* `Turing.MultiTapeCTM.exists_guess_machine`: one occurrence per polynomial-length witness.
* `Turing.MultiTapeCTM.exists_framedGuess_machine`: retain the instance in the verifier encoding.
* `Turing.MultiTapeCTM.exists_verifier_machine`: one Boolean result occurrence per witness.

## References

The guess-and-verify construction is standard in counting complexity [Valiant1979]. Native
tidy machines and their calculus are by Christian Reitwiessner and Samuel Schlesinger. The
captured-input construction follows `Computability.Probabilistic.PPT.Capture`, with source
credit recorded there; the present singleton lift retains exact occurrence multiplicity.
-/

public section

namespace Turing.MultiTapeCTM

open Cslib Cslib.Encoding MultiTapeTM Polynomial

variable {α : Type}

private theorem polynomial_clock {β γ : Type} {f : β → γ} {input : β ↪ List Bool}
    {output : γ ↪ List Bool} (hf : ComputableInPolyTime f input output) :
    ∃ P : Polynomial ℕ, ComputableInO f input output
      (fun x => P.eval (input x).length) (fun x => P.eval (input x).length) := by
  obtain ⟨c, d, h⟩ := computableInPolyTime_exists_timeAndSpace hf
  refine ⟨C c * (X + 1) ^ d, 1, h.mono (fun x => ?_) (fun x => ?_)⟩ <;> simp

private theorem prepare_clock (enc : α ↪ List Bool) (p : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ComputableInO (fun a => p.eval (enc a).length) enc encUnary
      (fun a => P.eval (enc a).length) (fun a => P.eval (enc a).length) :=
  polynomial_clock ((ComputableInPolyTime.unary_eval p).comp
    (ComputableInPolyTime.encoding_length enc))

private theorem pad_clock {k : ℕ} {State : Type} {machine : MultiTapeCTM k Bool State}
    {input : List Bool} {cfg : Cfg k Bool State input} {t t' : ℕ} {out : List (List Bool)}
    (h : machine.HaltsWithin t cfg ∧ ((machine.runList t cfg).map Cfg.output).Perm out)
    (hle : t ≤ t') :
    machine.HaltsWithin t' cfg ∧ ((machine.runList t' cfg).map Cfg.output).Perm out := by
  refine ⟨h.1.mono hle, ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [runList_add_of_halted machine t r cfg (fun _ => h.1.halted_of_mem_runList)]
  exact h.2

/-- Compute the witness length in unary and run the actual binary scanner. The finite machine
is fixed before the instance is supplied, and emits each witness once, including the empty word. -/
theorem exists_guess_machine (enc : α ↪ List Bool) (p : Polynomial ℕ) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
      (clock : Polynomial ℕ), machine.Nonblocking ∧ ∀ a,
        machine.HaltsWithin (clock.eval (enc a).length) (machine.initialConfig (enc a)).tapes ∧
        ((machine.runList (clock.eval (enc a).length)
          (machine.initialConfig (enc a)).tapes).map Cfg.output).Perm
          (BitString.enumList (p.eval (enc a).length)) := by
  obtain ⟨P, hP⟩ := prepare_clock enc p
  obtain ⟨c, k, Q, hQ, machine, -, hn, run⟩ := exists_guess_machine_bigO enc _ _ _ hP
  let prep := C c * (P + 1)
  refine ⟨k, Q, hQ, machine, prep + (prep + 4 + (p + 1)), hn, fun a => ?_⟩
  simpa only [prep, eval_add, eval_mul, eval_C, eval_one, eval_ofNat] using run a

/-- A tidy frame writer surrounds the complete guessing computation, so the scanner still reads
only the unary witness length. Every output is exactly the verifier's framed pair encoding. -/
theorem exists_framedGuess_machine (enc : α ↪ List Bool) (p : Polynomial ℕ) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
      (clock : Polynomial ℕ), machine.Nonblocking ∧ ∀ a,
        machine.HaltsWithin (clock.eval (enc a).length) (machine.initialConfig (enc a)).tapes ∧
        ((machine.runList (clock.eval (enc a).length)
          (machine.initialConfig (enc a)).tapes).map Cfg.output).Perm
          ((BitString.enumList (p.eval (enc a).length)).map
            (fun word => encProd enc encBits (a, word))) := by
  obtain ⟨P, hP⟩ := prepare_clock enc p
  obtain ⟨c, k, Q, hQ, machine, clock, -, hn, bound, run⟩ :=
    exists_framedGuess_machine_bigO enc _ _ _ hP
  refine ⟨k, Q, hQ, machine, C c * (P + X + p + 1), hn, fun a => pad_clock (run a) ?_⟩
  simpa only [eval_mul, eval_C, eval_add, eval_X, eval_one] using bound a

/-- Run the native verifier once for each witness. Equal Boolean outcomes retain separate List
occurrences; all branches halt at one polynomial clock in the original encoded input length. -/
theorem exists_verifier_machine (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (verifier : α × List Bool → Bool)
    (hverify : ComputableInPolyTime verifier (encProd enc encBits) encBool) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
      (clock : Polynomial ℕ), machine.Nonblocking ∧ ∀ a,
        machine.HaltsWithin (clock.eval (enc a).length) (machine.initialConfig (enc a)).tapes ∧
        ((machine.runList (clock.eval (enc a).length)
          (machine.initialConfig (enc a)).tapes).map Cfg.output).Perm
          ((BitString.enumList (p.eval (enc a).length)).map
            (fun word => encBool (verifier (a, word)))) := by
  obtain ⟨P, hP⟩ := prepare_clock enc p
  let valid (a : α × List Bool) := a.2.length = p.eval (enc a.1).length
  let input := (Function.Embedding.subtype valid).trans (encProd enc encBits)
  have hv : ComputableInPolyTime ((encBool ∘ verifier) ∘ Subtype.val) input encBits :=
    (hverify.comp (ComputableInPolyTime.of_eq (f := Subtype.val) fun _ => rfl)).of_enc_eq
      fun _ => rfl
  obtain ⟨V, hV⟩ := polynomial_clock hv
  let budget := V.comp (2 * X + 1 + p)
  have hbudget (a : Subtype valid) :
      V.eval (input a).length ≤ budget.eval (enc a.val.1).length := by
    simp [budget, input, eval_comp, show a.val.2.length = _ from a.property]
  obtain ⟨c, k, Q, hQ, machine, clock, -, hn, bound, run⟩ :=
    exists_verifier_machine_onLength_bigO enc _ _ _ hP (encBool ∘ verifier) _ _ hV
      (fun a => budget.eval (enc a).length) hbudget
  refine ⟨k, Q, hQ, machine, C c * (P + X + p + budget + 1), hn, fun a => pad_clock (run a) ?_⟩
  simpa only [eval_mul, eval_C, eval_add, eval_X, eval_one] using bound a

end Turing.MultiTapeCTM
