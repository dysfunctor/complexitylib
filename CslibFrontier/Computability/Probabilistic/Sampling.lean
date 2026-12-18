/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.PPT.Composition
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sampling
import Mathlib.Tactic.TypeStar

/-!
# Certified fair-bit and word sampling

The finite-uniform Boolean program has a one-instruction machine realization. This primitive is
independent of the input and is registered with `fun_prop`. Uniform words are sampled by one fixed
scanner with a linear clock. A runtime sample length must itself be computed in unary, so the
certificate includes the cost of writing the sampled word. Finite uniformity alone does not imply
strict fair-coin PPT.

## Main results

* `Cslib.Probability.isPPTOn_uniform_bool`: one fair bit is uniformly PPT.
* `Cslib.Probability.isPPTOn_sampleList`: uniform words from a unary count.
* `Cslib.Probability.IsPPTOn.of_seeded`: running a polynomial-time function on an input and an
  efficiently computed number of sampled fair bits is uniformly PPT.
* `Turing.MultiTapeTM.ComputableInPolyTime.sampleList`: sample an efficiently computed length.

## References

Adapted from Cslib/Computability/Probabilistic/Sampling.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the existing encodings and common machine.
-/

public section

namespace Cslib.Probability

private def coinMachine : Turing.MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

/-- Sampling one fair bit is strict PPT for every fixed input encoding. -/
@[fun_prop]
theorem isPPTOn_uniform_bool {α : Type*} (input : α ↪ List Bool) :
    IsPPTOn input Turing.MultiTapeTM.encBool (fun _ => ProbComp.uniform Bool) := by
  refine IsPPTOn.of_halting_clock coinMachine (t := fun _ => 1)
    (polynomiallyBounded_iff_le.mpr ⟨1, 0, fun _ => by simp⟩) (fun a => ?_)
    (fun a final hfinal => ?_)
  · change (ProbComp.eval (ProbComp.uniform Bool)).map (fun bit => [bit]) = _
    simp [Turing.MultiTapePTM.runClosed, Turing.MultiTapePTM.run, Turing.MultiTapePTM.runFrom,
      Turing.MultiTapePTM.runConfigFrom, Turing.MultiTapeMachine.runConfigFrom, coinMachine,
      Turing.MultiTapeMachine.initialConfig, Turing.Cfg.init, Turing.MultiTapeMachine.Config.step,
      Turing.Action.apply]
  · simp only [Turing.MultiTapePTM.runClosedConfigFrom, Turing.MultiTapePTM.runConfigFrom,
      Turing.MultiTapeMachine.runConfigFrom, coinMachine, Turing.MultiTapeMachine.initialConfig,
      Turing.Cfg.init, bind_map_left, ProbComp.eval_bind, ProbComp.eval_pure] at hfinal
    rw [PMF.mem_support_bind_iff] at hfinal
    obtain ⟨bit, -, hbit⟩ := hfinal
    rw [PMF.mem_support_pure_iff] at hbit
    exact congrArg (fun cfg => cfg.tapes.state) hbit

/-- Uniform words have one finite fair-coin implementation for all unary input lengths. -/
theorem isPPTOn_sampleList :
    IsPPTOn Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits BitString.sampleList := by
  refine IsPPTOn.of_halting_clock Turing.MultiTapePTM.uniformListMachine (t := fun n => n + 1)
    (polynomiallyBounded_iff_le.mpr ⟨1, 1, fun _ => by simp⟩) (fun n => ?_) (fun n => ?_)
  · simpa only [BitString.eval_sampleList, Turing.MultiTapeTM.coe_encBits,
      Turing.MultiTapeTM.encUnary_apply, List.length_replicate, PMF.map_id] using
      (Turing.MultiTapePTM.eval_uniformListMachine (Turing.MultiTapeTM.encUnary n)).symm
  · exact Turing.MultiTapePTM.uniformListMachine_halted (Turing.MultiTapeTM.encUnary n)

/-- Running a deterministic polynomial-time function on the input paired with an efficiently
computed unary count of independent fair bits is a uniform strict PPT program. -/
theorem IsPPTOn.of_seeded {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {count : α → ℕ} {f : α × List Bool → β}
    (hcount : Turing.MultiTapeTM.ComputableInPolyTime count input Turing.MultiTapeTM.encUnary)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f
      (Cslib.Encoding.encProd input Turing.MultiTapeTM.encBits) output) :
    IsPPTOn input output (fun a => (fun w => f (a, w)) <$> BitString.sampleList (count a)) :=
  (isPPTOn_sampleList.preprocess hcount).map_with hf

end Cslib.Probability

/-- Sample an efficiently computed number of independent fair bits, charging the count in unary. -/
@[fun_prop]
theorem Turing.MultiTapeTM.ComputableInPolyTime.sampleList {α : Type}
    {input : α ↪ List Bool} {count : α → ℕ}
    (hcount : ComputableInPolyTime count input encUnary) :
    Cslib.Probability.IsPPTOn input encBits (fun a => Cslib.BitString.sampleList (count a)) :=
  Cslib.Probability.isPPTOn_sampleList.preprocess hcount
