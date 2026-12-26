/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic

/-!
# Chosen-message security for public-key encryption with fallible key generation

Extends the single-challenge chosen-message experiment `Cslib.Crypto.Encryption.gameOn` and security
notion `Cslib.Crypto.Encryption.INDCPAOn` to fallible key generators
`keyGen : ℕ → ProbComp (Option (List Bool × List Bool))`. When key generation returns `none`, both
challenge worlds `optGameOn` output `false` without invoking the adversary, contributing zero
distinguishing advantage. Whenever the admissibility predicate `valid n []` rejects all challenge
pairs on the empty public key `[]`, `optGameOn` and `INDCPAOptOn` agree exactly with `gameOn` and
`INDCPAOn` over the empty-key totalizer `orEmptyKeyGen keyGen`.

## Main definitions

* `Cslib.Crypto.Encryption.optGameOn`: single-challenge chosen-message experiment for a fallible key
  generator, returning `false` on `none`.
* `Cslib.Crypto.Encryption.INDCPAOptOn`: single-challenge IND-CPA security for encryption with a
  fallible key generator against uniform strict-PPT adversaries.
* `Cslib.Crypto.Encryption.orEmptyKeyGen`: empty-key totalizer mapping `none` to `([], [])`.

## Main results

* `Cslib.Crypto.Encryption.eval_optGameOn_eq_eval_gameOn_orEmptyKeyGen`: distributional equality
  between `optGameOn` and `gameOn` over `orEmptyKeyGen` whenever `valid n []` rejects all challenge
  pairs.
* `Cslib.Crypto.Encryption.indcpaOptOn_iff_indcpaOn_orEmptyKeyGen`: equivalence between
  `INDCPAOptOn` and `INDCPAOn` over `orEmptyKeyGen` whenever `valid n []` rejects all challenge
  pairs at every parameter `n`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 11.2 (Attack Game 11.1, p. 436).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-- Single-challenge chosen-message experiment with admissibility predicate `valid` for a fallible
key generator `keyGen : ℕ → ProbComp (Option (List Bool × List Bool))`: returns `false` when key
generation fails (`none`), and runs the chosen-message experiment on the emitted key pair
otherwise. -/
@[expose] def optGameOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (Option (List Bool × List Bool)))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  match ← keyGen n with
  | none => return false
  | some keys => gameOn valid (fun _ => pure keys) encrypt adversary bit n

/-- Single-challenge IND-CPA security for encryption with a fallible key generator
`keyGen : ℕ → ProbComp (Option (List Bool × List Bool))` against every uniform strict PPT adversary
over message encoding `encMsg`. -/
@[expose] def INDCPAOptOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (Option (List Bool × List Bool)))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (optGameOn valid keyGen encrypt adversary false n))
    (fun adversary n => ProbComp.eval (optGameOn valid keyGen encrypt adversary true n))
    (AdversaryOf.IsPPT encMsg)

/-- Wrap a fallible key generator `keyGen : ℕ → ProbComp (Option (List Bool × List Bool))` as a
total key generator mapping `none` to `([], [])` (for delegating to `gameOn` when `valid` rejects
empty public keys `[]`). -/
@[expose] def orEmptyKeyGen (keyGen : ℕ → ProbComp (Option (List Bool × List Bool))) (n : ℕ) :
    ProbComp (List Bool × List Bool) :=
  (·.getD ([], [])) <$> keyGen n

/-- Whenever `valid n []` rejects every challenge pair, `optGameOn` has the exact same output
distribution as `gameOn` over `orEmptyKeyGen keyGen`. -/
theorem eval_optGameOn_eq_eval_gameOn_orEmptyKeyGen {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (Option (List Bool × List Bool))}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {adversary : AdversaryOf Msg} {bit : Bool} {n : ℕ}
    (hnil : ∀ m₀ m₁, valid n [] m₀ m₁ = false) :
    ProbComp.eval (optGameOn valid keyGen encrypt adversary bit n) =
      ProbComp.eval (gameOn valid (orEmptyKeyGen keyGen) encrypt adversary bit n) := by
  simp only [optGameOn, gameOn, orEmptyKeyGen, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun keys? => ?_)
  cases keys? with
  | none =>
    simp only [Function.comp_apply, Option.getD_none, hnil, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.bind_const]
  | some keys =>
    simp only [Function.comp_apply, Option.getD_some, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]

/-- Whenever `valid n []` rejects every challenge pair at every parameter `n`, `INDCPAOptOn` is
equivalent to `INDCPAOn` over `orEmptyKeyGen keyGen`. -/
theorem indcpaOptOn_iff_indcpaOn_orEmptyKeyGen {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (Option (List Bool × List Bool))}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hnil : ∀ n m₀ m₁, valid n [] m₀ m₁ = false) :
    INDCPAOptOn valid encMsg keyGen encrypt ↔
      INDCPAOn valid encMsg (orEmptyKeyGen keyGen) encrypt := by
  have heq : ∀ bit,
      (fun adversary n => ProbComp.eval (optGameOn valid keyGen encrypt adversary bit n)) =
        (fun adversary n =>
          ProbComp.eval (gameOn valid (orEmptyKeyGen keyGen) encrypt adversary bit n)) :=
    fun _ => funext fun _ => funext fun n =>
      eval_optGameOn_eq_eval_gameOn_orEmptyKeyGen (hnil n)
  simp only [INDCPAOptOn, INDCPAOn, heq]

end Cslib.Crypto.Encryption
