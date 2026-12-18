/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Output
public import CslibFrontier.Crypto.Computational.Quantum.Advice
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Prefix
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PolyTime

/-!
# Quantum indistinguishability on classical words

## Main definitions

`NonuniformQPTIndistinguishable` quantifies over strict uniform QPT controllers with
polynomial-length classical advice. The advice is fixed before the challenge is sampled.

## Main results

`exists_word_test` extends a controller on encoded inputs to a strict QPT test on every word.
The polynomial wire prefix works even on words outside the encoding's image.
`not_nonuniformQPTIndistinguishable_pure` separates two distinct constant challenges.
`NonuniformQPTIndistinguishable.toComputationallyIndistinguishable` recovers security
against uniform classical strict-PPT distinguishers.
-/

public noncomputable section

namespace Cslib.Crypto

open Protocols.UC Protocols.UC.Quantum Turing.MultiTapeTM Cslib.Probability Cslib.Quantum

/-- One closed, uniform quantum polynomial-time test receives the unary
security parameter and one word encoding a pair of classical strings.
The first string is polynomial-length advice fixed independently of the
draw. The second is the challenge. Both worlds use the same test and advice.

The clock is polynomial in the total input length. For polynomial-time
security in the parameter alone, the sample lengths must also be polynomial
in that parameter. No advice state or external challenge oracle is supplied. -/
@[expose] def NonuniformQPTIndistinguishable (p q : ℕ → PMF (List Bool)) : Prop :=
  ∀ D : ℕ → List Bool → PMF Bool, IsQPT encBool D →
    Game.WithClassicalAdvice p q D

-- The challenge bit changes while the strict QPT test and advice prefix remain fixed.
private example :
    NonuniformQPTIndistinguishable (fun _ => PMF.pure [false]) (fun _ => PMF.pure [true]) ↔
      ∀ D : ℕ → List Bool → PMF Bool, IsQPT encBool D →
        ∀ a : ℕ → List Bool, PolynomiallyBounded (fun n => (a n).length) →
          Negligible (fun n => Game.advantage
            (D n (encProd encBits encBits (a n, [false])))
            (D n (encProd encBits encBits (a n, [true])))) := by
  simp only [NonuniformQPTIndistinguishable, Game.WithClassicalAdvice, Game.Indistinguishable,
    PMF.pure_bind]

/-- Distinct constant challenges can be distinguished with advantage one. The test compares its
input with the single framed word for `y` and uses no device requests. -/
theorem not_nonuniformQPTIndistinguishable_pure {x y : List Bool} (hne : x ≠ y) :
    ¬ NonuniformQPTIndistinguishable (fun _ => PMF.pure x) (fun _ => PMF.pure y) := by
  let frame := fun w => encProd encBits encBits ([true], w)
  have hframe : frame x ≠ frame y := fun h => hne (congrArg Prod.snd
    ((encProd encBits encBits).injective h))
  let D := fun (_ : ℕ) (w : List Bool) => PMF.pure (w == frame y)
  have hD : IsQPT encBool D := by
    refine ⟨fun _ w => pure (w == frame y), fun _ _ => 0, ?_, ?_⟩
    · apply IsOraclePPTOn.isOraclePPT
      exact (ComputableInPolyTime.beq (ComputableInPolyTime.snd encUnary encBits)
        (ComputableInPolyTime.const (frame y))).isOraclePPTOn
    · intro k w m hm
      rw [ProbOracleComp.runWith_pure, PMF.pure_map]
  intro h
  have hn := h D hD (fun _ => [true]) (PolynomiallyBounded.const 1)
  simp only [PMF.pure_bind, D] at hn
  change Negligible (fun _ => Game.advantage (PMF.pure (frame x == frame y))
    (PMF.pure (frame y == frame y))) at hn
  apply not_negligible_const (c := 1) one_ne_zero
  simpa [beq_eq_false_iff_ne.mpr hframe, Game.succProbability] using hn

/-! ## Extending encoded tests to all input words

The same finite machine runs on arbitrary input bits. No decision procedure
for valid advice or sample encodings is required. The polynomial address
bound ensures that the law stabilizes even on malformed inputs.
-/

/-- Extend a Boolean oracle program on encoded inputs to a program on
all words. Preserve the joint law of the output and the external state. -/
private theorem exists_word_program {X Op : Type} [DecidableEq Op] {code : X ↪ List Bool}
    {test : ℕ × X → FunctionOracleComp Op Bool}
    (h : IsOraclePPTOn (encProd encUnary code) encBool test) :
    ∃ p : ℕ → List Bool → FunctionOracleComp Op Bool,
      IsOraclePPT encBool p ∧
      ∀ k x (S : Type) (oracle : Op × List Bool → StateT S PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (p k (code x)) s =
          ProbOracleComp.runWith oracle (test (k, x)) s := by
  have hOp := h.finite_operations
  obtain ⟨tapes, control, hf, machine, c, d, hmachine⟩ := h.exists_halting_polyClock
  let run (w : List Bool) := machine.runOracle (c * (w.length + 1) ^ d) w
  let decode := Decoder.bool.decode
  refine ⟨fun k w => decode <$> run (encProd encUnary encBits (k, w)),
    (IsOraclePPTOn.of_machine (input := encProd encUnary encBits) machine c d).map
      Decoder.bool.computableInPolyTime, ?_⟩
  intro k x S oracle s
  change ProbOracleComp.runWith oracle (decode <$> run (encProd encUnary code (k, x))) s = _
  have heq : (ProbOracleComp.runWith oracle (test (k, x)) s).map (Prod.map encBool id) =
      ProbOracleComp.runWith oracle (run (encProd encUnary code (k, x))) s :=
    (hmachine (k, x) S oracle s).1
  rw [ProbOracleComp.runWith_map, ← heq, PMF.map_comp]
  have hid : Prod.map decode (id : S → S) ∘ Prod.map encBool id = id := by
    funext ⟨v, st⟩
    exact Prod.ext (Decoder.bool.decode_enc v) rfl
  rw [hid, PMF.map_id]

/-- Realize a typed, closed Boolean computation as a single ordinary QPT
word test. The result agrees on all encoded inputs even when the bound on
the native register has no efficient description. -/
theorem exists_word_test {X : Type} {code : X ↪ List Bool}
    {test : ℕ × X → FunctionOracleComp (DeviceOperation ⊕ Empty) Bool}
    (h : IsOraclePPTOn (encProd encUnary code) encBool test) :
    ∃ D : ℕ → List Bool → PMF Bool, IsQPT encBool D ∧
      ∀ k x, ∃ b : ℕ, ∀ m, b ≤ m →
        (ProbOracleComp.runWith (deviceOracle m Unit) (test (k, x))
          (basis fun _ => false)).map Prod.fst = D k (code x) := by
  obtain ⟨p, hp, heq⟩ := exists_word_program h
  obtain ⟨bound, hbound⟩ := IsOraclePPT.exists_addressesBelow hp
  let size (k : ℕ) (w : List Bool) := bound.eval (k + w.length)
  let law (k : ℕ) (w : List Bool) :=
    (ProbOracleComp.runWith (deviceOracle (size k w) Unit) (p k w)
      (basis fun _ => false)).map Prod.fst
  have eq (k w m) (hm : size k w ≤ m) :
      (ProbOracleComp.runWith (deviceOracle m Unit) (p k w)
        (basis fun _ => false)).map Prod.fst = law k w :=
    map_fst_runWith_deviceOracle_basis_of_le hm _ (hbound k w)
  refine ⟨law, ⟨p, size, hp, eq⟩, fun k x => ⟨size k (code x), fun m hm => ?_⟩⟩
  rw [← heq k x _ (deviceOracle m Unit)]
  exact eq k (code x) m hm

/-- Uniform strict-PPT word distinguishers form a subclass. The closed controller
uses empty advice and runs the classical program without touching its device. -/
theorem NonuniformQPTIndistinguishable.toComputationallyIndistinguishable
    {p q : ℕ → PMF (List Bool)} (h : NonuniformQPTIndistinguishable p q) :
    ComputationallyIndistinguishable p q := by
  intro D hD
  have prep : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => (x.1, x.2.2))
      (encProd encUnary (encProd encBits encBits)) (encProd encUnary encBits) := by
    polytime
  obtain ⟨T, hT, agree⟩ := exists_word_test
    ((hD.on.isOraclePPTOn (Operation := DeviceOperation ⊕ Empty)).preprocess prep)
  have eq (k : ℕ) (w : List Bool) : T k (encProd encBits encBits ([], w)) = (D k w).eval := by
    obtain ⟨m, hm⟩ := agree k ([], w)
    rw [← hm m le_rfl, ProbOracleComp.runWith_sample, PMF.map_comp]
    exact PMF.map_id _
  have hn := h T hT (fun _ => []) (PolynomiallyBounded.const 0)
  simp only [eq] at hn
  exact hn

end Cslib.Crypto
