/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Complexity.Reduction.EncTuring
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification
import CslibFrontier.Computability.Complexity.Classes.Oracle.SubexpLowness
import CslibFrontier.Computability.Complexity.Problems.Permanent.FunctionOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit

/-!
# Verifying the integer-matrix permanent with guessed arithmetic circuits

This module extends the restricted-model Laplace-expansion verification of
`CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Verification` from 0/1 matrices
(`Cslib.Complexity.ZeroOnePermanent`) to general integer matrices
(`Cslib.Complexity.IntPermanent`) under `Cslib.Complexity.encIntTable` and the length-delimited
signed bit-graph oracle
`Cslib.Complexity.bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))`
[Arora and Barak, Lemma 16.25][AroraBarak07].

Rather than duplicating modular recovery and circuit evaluation, the bridge first proves
unconditionally that the delimited integer-permanent bit graph lies in
`PWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits`: Goldreich's Proposition 6.22
metric reduction `Cslib.Complexity.metricReducible_intPermanent_zeroOnePermanent` together with
`ZeroOnePermanent.mem_SharpP`, `SharpP.exists_le_two_pow`, and
`MetricReducible.computableInPolyTimeWithOracle` puts `IntPermanent` in polynomial time relative
to `bitGraph encBoolTable ZeroOnePermanent`, and postcomposing `delimCode encIntBin` with total
decoding and `binary_testBit_binary` places its bit graph in the same oracle class. Composing
with `Permanent.Verification` via `PWithOracle_subset_of_mem_PWithOracle`,
`compl_mem_PWithOracle`, and `PWithOracle_subset_NSUBEXP` yields all polynomial and subexponential
verification theorems.

## Restricted-model scope

Relative to [Arora and Barak, Lemma 16.25][AroraBarak07] (#16470, #891):
* `IntPIT` (`encIntArithCircuit 1`) and `HasPolyBitSizeIntCircuits` /
  `HasSubexpBitSizeIntCircuits` restrict to single-output division-free integer arithmetic circuits
  with binary constant bit-size bounds (`permFamily ℤ`), leaving `AlgP/poly` with division and
  unrestricted `VP ℤ` (without constant bit-length bounds) open.
* The oracle interface is bit-graph access to `delimCode encIntBin ∘ IntPermanent` (`bitGraph` and
  `EncTuringReducible`), rather than a word-returning `PWithFunctionOracle`.
* `IntPIT ∈ NP` weakens `ZEROP ∈ P`, while `NP ∩ coNP` strengthens `NP`.

## Main results

* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NP` and
  `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_coNP`: under `IntPIT ∈ NP` and polynomial
  bit-size integer circuits for `permFamily ℤ`, the delimited integer-permanent bit graph lies in
  `NP ∩ coNP`.
* `Cslib.Circuits.Arithmetic.PWithOracle_bitGraph_intPermanent_subset`: under the same hypotheses,
  `P` with the delimited integer-permanent bit-graph oracle lies in `NP ∩ coNP`.
* `Cslib.Circuits.Arithmetic.mem_NP_inter_coNP_of_encTuringReducible_intPermanent`: any language
  with a polynomial-time functional Turing reduction (`EncTuringReducible`) to `IntPermanent`
  lies in `NP ∩ coNP` under the same hypotheses.
* `Cslib.Circuits.Arithmetic.bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`,
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP`,
  `bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`, and
  `compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits`:
  subexponential verification regimes.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft of
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM Cslib.Complexity

/-- Unconditionally reduce the delimited integer-matrix permanent bit graph to the 0/1-permanent
bit graph via `metricReducible_intPermanent_zeroOnePermanent`. -/
private theorem bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈
      PWithOracle (bitGraph encBoolTable ZeroOnePermanent) encBits := by
  let D' : Decoder (encProd encIntTable encNat) :=
    (Decoder.list (Decoder.list Decoder.intBin)).pair Decoder.nat
  have hdec : ComputableInPolyTime D'.decode encBits (encProd encIntTable encNat) :=
    D'.computableInPolyTime
  have hdelim :
      ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent)
        (fun w => delimCode encIntBin (IntPermanent (D'.decode w).1)) encBits encNat :=
    (intPermanent_computableInPolyTimeWithOracle_zeroOnePermanent.map
      (computableInPolyTime_delimCode encIntBin)).preprocess
      ((ComputableInPolyTime.fst encIntTable encNat).comp hdec)
  let check : List Bool → ℕ → Bool := fun w d =>
    decide (encProd encIntTable encNat (D'.decode w) = w) && d.testBit (D'.decode w).2
  have hdec1 :
      ComputableInPolyTime (fun q : List Bool × ℕ => D'.decode q.1)
        (encProd encBits encNat) (encProd encIntTable encNat) :=
    hdec.comp (ComputableInPolyTime.fst encBits encNat)
  have hcheck :
      ComputableInPolyTime (fun q : List Bool × ℕ => check q.1 q.2)
        (encProd encBits encNat) encBool :=
    (hdec1.encoding_comp.decide_eq' (ComputableInPolyTime.fst encBits encNat)).bool_and'
      (ComputableInPolyTime.binary_testBit_binary
        (ComputableInPolyTime.snd encBits encNat)
        ((ComputableInPolyTime.snd encIntTable encNat).comp hdec1))
  refine ⟨fun w => check w (delimCode encIntBin (IntPermanent (D'.decode w).1)),
    hdelim.map_with hcheck, fun w => ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [D'.decode_enc]
    exact ⟨rfl, hx⟩
  · rintro ⟨hw, hbit⟩
    exact ⟨D'.decode w, hbit, hw⟩

/-- **Integer-matrix permanent verification, `NP` side.** If `IntPIT ∈ NP` and the generic
permanent has division-free integer circuits of polynomial bit size, then the length-delimited
signed bit graph of `IntPermanent` lies in `NP`. -/
theorem bitGraph_intPermanent_mem_NP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NP encBits :=
  (PWithOracle_bitGraph_zeroOnePermanent_subset hPIT hperm encBits
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent).1

/-- **Integer-matrix permanent verification, `coNP` side.** Under the same hypotheses, the
length-delimited signed bit graph of `IntPermanent` lies in `coNP`. -/
theorem bitGraph_intPermanent_mem_coNP (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ coNP encBits :=
  (PWithOracle_bitGraph_zeroOnePermanent_subset hPIT hperm encBits
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent).2

/-- **Oracle collapse for the integer-matrix permanent (restricted-model polynomial regime).**
Under `IntPIT ∈ NP` and polynomial bit-size division-free integer circuits for `permFamily ℤ`,
every language in `P` with access to the length-delimited bit graph of `IntPermanent` lies in
`NP ∩ coNP` [Arora and Barak, Lemma 16.25][AroraBarak07] (division-free circuits with constant
bit-size bounds, `IntPIT ∈ NP` weakening `ZEROP ∈ P`, `NP ∩ coNP` strengthening `NP`, and
delimited bit-graph oracle access rather than a word-returning `PWithFunctionOracle`). -/
theorem PWithOracle_bitGraph_intPermanent_subset (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A))) enc ⊆
      NP enc ∩ coNP enc :=
  (PWithOracle_subset_of_mem_PWithOracle
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent enc).trans
    (PWithOracle_bitGraph_zeroOnePermanent_subset hPIT hperm enc)

/-- **Functional Turing reduction to `IntPermanent`.** Any language with a polynomial-time
functional Turing reduction (`EncTuringReducible`) to `IntPermanent` lies in `NP ∩ coNP` under
`IntPIT ∈ NP` and polynomial bit-size division-free integer circuits for the permanent. -/
theorem mem_NP_inter_coNP_of_encTuringReducible_intPermanent
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits)
    {α : Type} {enc : α ↪ List Bool} {L : Set α} [DecidablePred (· ∈ L)]
    (hL : EncTuringReducible enc encIntTable encBool encIntBin
      (fun a => decide (a ∈ L)) IntPermanent) :
    L ∈ NP enc ∩ coNP enc := by
  obtain ⟨f, hf, hfeq⟩ :=
    hL.exists_computableInPolyTimeWithOracle (answersBits_bitGraph encIntTable _)
  refine PWithOracle_bitGraph_intPermanent_subset hPIT hperm enc ⟨f, hf, fun a => ?_⟩
  rw [congrFun hfeq a, decide_eq_true_eq]

/-- **Integer-matrix permanent verification, subexponential `IntPIT` regime (positive side).** -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent

/-- **Integer-matrix permanent verification, subexponential `IntPIT` regime (complement side).** -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP
    (hPIT : IntPIT ∈ NSUBEXP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasPolyBitSizeIntCircuits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_IntPIT_mem_NSUBEXP hPIT hperm)
    (compl_mem_PWithOracle bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent)

/-- **Integer-matrix permanent verification, subexponential-circuit regime (positive side).** -/
theorem bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)) ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
    bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent

/-- **Integer-matrix permanent verification, subexponential-circuit regime (complement side).** -/
theorem compl_bitGraph_intPermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits
    (hPIT : IntPIT ∈ NP (encIntArithCircuit 1))
    (hperm : (permFamily ℤ).HasSubexpBitSizeIntCircuits) :
    (bitGraph encIntTable (fun A => delimCode encIntBin (IntPermanent A)))ᶜ ∈ NSUBEXP encBits :=
  PWithOracle_subset_NSUBEXP
    (bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
    (compl_bitGraph_zeroOnePermanent_mem_NSUBEXP_of_hasSubexpBitSizeIntCircuits hPIT hperm)
    (compl_mem_PWithOracle bitGraph_intPermanent_mem_PWithOracle_zeroOnePermanent)

end Cslib.Circuits.Arithmetic
