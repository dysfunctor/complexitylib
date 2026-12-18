/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.FPAUS.Amplification
public import CslibFrontier.Computability.Complexity.Classes.FPAUS.Counting
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Almost uniform samplers give FPRAS for one-bit self-reducible families

The sampling-to-counting estimator of `Cslib.Complexity.SelfReducible.estimate` is a strict
probabilistic polynomial-time program whenever the sampler is, so for a one-bit self-reducible
witness family a fully polynomial almost uniform sampler yields a fully polynomial randomized
approximation scheme for the number of witnesses
[Jerrum, Valiant and Vazirani][JerrumValiantVazirani1986],
[Sinclair, Lecture 4, Section 4.2.1][Sinclair2025].

Each reduction step fixes one witness bit. Jerrum, Valiant and Vazirani allow a block of bits
at each step in their general self-reduction.

The estimator runs `len x` levels. Each level calls the sampler `2 N` times on the current
instance, which is no longer than `x`, with accuracy `M` in unary, where `M` and `N` are
polynomial in `len x`, `p` and `t`. Its state is the current instance with a numerator and
denominator in binary, each at most `N ^ i` after `i` levels, so every reachable state has
encoded length polynomial in that of `(x, p, t)`
(`Cslib.Probability.IsPPTOn.iterateWith_spec`).

## Main results

* `Cslib.Complexity.SelfReducible.isPPTOn_estimate`: the estimator is strict PPT.
* `Cslib.Complexity.SelfReducible.isFPRAS_of_isFPAUS`: **an FPAUS gives an FPRAS**.
* `Cslib.Complexity.SelfReducible.mem_FPRAS_of_mem_FPAUS`: the class form.

## References

* [M. R. Jerrum, L. G. Valiant, V. V. Vazirani, *Random generation of combinatorial structures from
  a uniform distribution*][JerrumValiantVazirani1986]
* [A. Sinclair, *CS294 Partition Functions*, Lecture 4, Section 4.2.1][Sinclair2025]
-/

public section

namespace Cslib.Complexity.SelfReducible

open Cslib.Probability Turing.MultiTapeTM

/-- The estimator input `(inst, prec, trials)`, with `prec` and `trials` in unary. -/
private structure EstInput (α : Type) where
  /-- Self-reducible instance `x`. -/
  inst : α
  /-- Unary precision parameter `p`. -/
  prec : ℕ
  /-- Unary failure parameter `t`. -/
  trials : ℕ

variable {α : Type}

/-- Encoding of `EstInput α` matching `encProd enc (encProd encUnary encUnary)`. -/
private enc_structure encInput (enc : α ↪ List Bool) : EstInput α where
  inst : enc, prec : encUnary, trials : encUnary

variable {enc : α ↪ List Bool} {W : α → Finset (List Bool)}
  (R : SelfReducible enc W)

/-! ### Deterministic parts -/

private theorem computableInPolyTime_tolerance :
    ComputableInPolyTime (fun a : EstInput α => tolerance (R.len a.inst) a.prec)
      (encInput enc) encUnary := by
  have _ := R.len_polytime
  polytime [tolerance]

private theorem computableInPolyTime_sampleCount :
    ComputableInPolyTime (fun a : EstInput α => sampleCount (R.len a.inst) a.prec a.trials)
      (encInput enc) encUnary := by
  have _ := R.len_polytime
  polytime [sampleCount, tolerance]

private theorem computableInPolyTime_startsWith (b : Bool) :
    ComputableInPolyTime (startsWith b) (encSilentOption encBits) encBool := by
  cases b <;> polytime [startsWith]

private theorem sampleCount_pos (ℓ p t : ℕ) : 0 < sampleCount ℓ p t := by
  unfold sampleCount tolerance
  positivity

/-! ### Probabilistic polynomial time -/

variable {S : α → ℕ → ProbComp (Option (List Bool))}

/-- The sampler call of one level, on the captured input and the current state. -/
private theorem isPPTOn_sample
    (hS : IsPPTOn (encProd enc encUnary) (encSilentOption encBits) (Function.uncurry S))
    (b : Bool) :
    IsPPTOn (encProd (encInput enc) (encState enc)) encBool
      (fun r : EstInput α × State α =>
        startsWith b <$> S r.2.inst (tolerance (R.len r.1.inst) r.1.prec)) := by
  have _ := R.computableInPolyTime_tolerance
  exact (hS.preprocess (by polytime : ComputableInPolyTime
      (fun r : EstInput α × State α => (r.2.inst, tolerance (R.len r.1.inst) r.1.prec))
      (encProd (encInput enc) (encState enc)) (encProd enc encUnary))).map
    (computableInPolyTime_startsWith b)

/-- One level of the estimator is strict PPT on the captured input and the current state. -/
private theorem isPPTOn_step
    (hS : IsPPTOn (encProd enc encUnary) (encSilentOption encBits) (Function.uncurry S)) :
    IsPPTOn (encProd (encInput enc) (encState enc)) (encState enc)
      (fun r : EstInput α × State α =>
        R.step S (R.len r.1.inst) r.1.prec r.1.trials r.2) := by
  have hsc := R.computableInPolyTime_sampleCount
  have hN : ComputableInPolyTime
      (fun r : EstInput α × State α => sampleCount (R.len r.1.inst) r.1.prec r.1.trials)
      (encProd (encInput enc) (encState enc)) encUnary := by realize_ppt
  exact IsPPTOn.bind_with (IsPPTOn.countTrue (R.isPPTOn_sample hS false) hN)
    (IsPPTOn.map_with ((IsPPTOn.countTrue (R.isPPTOn_sample hS true) hN).preprocess (.fst _ _))
      (by realize_ppt [next]))

private theorem isPPTOn_estimate_struct
    (hS : IsPPTOn (encProd enc encUnary) (encSilentOption encBits) (Function.uncurry S)) :
    IsPPTOn (encInput enc) (encProd encNat encNat)
      (fun a : EstInput α => R.estimate S a.inst a.prec a.trials) := by
  set N : EstInput α → ℕ := fun a => sampleCount (R.len a.inst) a.prec a.trials with hN_def
  have _ := R.len_polytime
  have _ := R.computableInPolyTime_sampleCount
  have hpowc : ComputableInPolyTime (fun a : EstInput α => N a ^ R.len a.inst) (encInput enc)
      encNat := by polytime [N]
  have hloop := IsPPTOn.iterateWith_spec (input := encInput enc)
    (stateEncoding := encState enc)
    (step := fun a => R.step S (R.len a.inst) a.prec a.trials)
    (by polytime : ComputableInPolyTime (fun a : EstInput α => R.len a.inst)
      (encInput enc) encUnary)
    (by polytime : ComputableInPolyTime (fun a : EstInput α => (⟨a.inst, 1, 1⟩ : State α))
      (encInput enc) (encState enc))
    (R.isPPTOn_step hS)
    (fun a i s => R.len s.inst + i = R.len a.inst ∧ (enc s.inst).length ≤ (enc a.inst).length ∧
      s.num ≤ N a ^ i ∧ s.den ≤ N a ^ i)
    (fun _ => ⟨by simp, le_rfl, by simp, by simp⟩)
    (fun a i s _ ⟨hlen, henc, hnum, hden⟩ _ hs' => by
      obtain ⟨c₀, c₁, hc₀, hc₁, rfl⟩ := R.mem_support_step hs'
      have hpos : 0 < R.len s.inst := by omega
      simp only [next, pow_succ, R.len_child s.inst hpos]
      exact ⟨by omega, (R.length_child_le s.inst hpos _).trans henc, Nat.mul_le_mul hnum le_rfl,
        Nat.mul_le_mul hden (max_le (max_le hc₀ hc₁) (sampleCount_pos _ _ _))⟩)
    (by growth_poly : PolyBounded (fun a => (encInput enc a).length)
      (fun a => 3 * (encInput enc a).length + 4 * (encNat (N a ^ R.len a.inst)).length + 2))
    (fun a i s hi ⟨_, henc, hnum, hden⟩ => by
      have hmono : N a ^ i ≤ N a ^ R.len a.inst :=
        Nat.pow_le_pow_right (sampleCount_pos _ _ _) hi
      have h1 := length_encNat_mono (hnum.trans hmono)
      have h2 := length_encNat_mono (hden.trans hmono)
      enc_len [encInput_apply, encState_apply])
  refine hloop.1.map ?_
  have _ := R.nil_mem_polytime
  rw [show (fun s : State α => (if [] ∈ W s.inst then s.num else 0, s.den)) =
    fun s => (if decide ([] ∈ W s.inst) = true then s.num else 0, s.den) by simp]
  polytime

/-- **The sampling-to-counting estimator is strict PPT** on the instance and the unary parameters
`p` and `t`, with the estimate written in binary. The state invariant: after `i` levels the
current instance is no longer than `x`, and the numerator and denominator are at most `N ^ i`. -/
theorem isPPTOn_estimate
    (hS : IsPPTOn (encProd enc encUnary) (encSilentOption encBits) (Function.uncurry S)) :
    IsPPTOn (encProd enc (encProd encUnary encUnary)) (encProd encNat encNat)
      (Function.uncurry fun x => Function.uncurry (R.estimate S x)) :=
  (R.isPPTOn_estimate_struct hS).preprocess
    (by polytime : ComputableInPolyTime
      (fun a : α × ℕ × ℕ => (⟨a.1, a.2.1, a.2.2⟩ : EstInput α))
      (encProd enc (encProd encUnary encUnary)) (encInput enc))

/-- **An almost uniform sampler gives an approximate counter**: for a one-bit self-reducible
witness family, a fully polynomial almost uniform sampler `S` yields a fully polynomial randomized
approximation scheme for the number of witnesses. The estimator uses bounded retries to handle
explicit generator failures as in [JerrumValiantVazirani1986, Theorem 6.4]. -/
theorem isFPRAS_of_isFPAUS (hS : IsFPAUS enc W S) :
    IsFPRAS enc (fun x => (W x).card) (R.estimate (retrySampler S)) :=
  ⟨R.isPPTOn_estimate hS.isPPTOn_retrySampler,
    fun x _ t hp => R.approxWithin_estimate hS.closeTo_retrySampler x hp t⟩

include R in
/-- **The class form**: a one-bit self-reducible witness family with a fully polynomial almost
uniform sampler has a fully polynomial randomized approximation scheme for its witness counts. -/
theorem mem_FPRAS_of_mem_FPAUS (hW : W ∈ FPAUS enc) : (fun x => (W x).card) ∈ FPRAS enc :=
  let ⟨S, hS⟩ := hW
  ⟨R.estimate (retrySampler S), R.isFPRAS_of_isFPAUS hS⟩

end Cslib.Complexity.SelfReducible
