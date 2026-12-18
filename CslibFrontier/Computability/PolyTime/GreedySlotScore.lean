/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
public import CslibFrontier.Computability.PolyTime.GreedySlotScore.SlotStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Greedy slot-score arithmetic and streaming candidate selection

In §4.4, Lemma 4.5 of [OpenAI2026ETH] (printed pp. 30–32), schedules `a_v, d_f ∈ [r]^Q` are chosen
one slot at a time over `K = r ^ Q` candidates per slot. Executing `bestVariableLabel` and
`bestFactorLabel` on a native machine clears denominators to bounded integers and streams
`0 .. r ^ Q - 1` in polynomial workspace.

This umbrella module re-exports `GreedySlotScore.ClearedScore` (radix-`r` candidate codec and
cleared-integer potential arithmetic) and `GreedySlotScore.SlotStep` (schedule encodings,
polynomial-time score evaluation, and streaming `IndexFold.run` candidate selection), and proves
the live-state bit-length bound, uniform `NativeCertificate`, `ComputableInOWithOutput`, and
`ComputableInPolySpace` theorems for `streamBestSlotLabel`.

Encoded `ComputableInPolyTime`, `NativeCertificate`, `ComputableInOWithOutput`, and
`ComputableInPolySpace`
results in `Cslib.BalancedSchedules` govern the concrete list/integer algorithms (`decodeLabelWord`,
`clearedJointScore`, `updateSlotSchedules`, `readSlotSchedule`, `streamBestSlotLabel`,
`streamBestSlotCertificate`), while `labelWordEquiv`, `wordToSchedule`, `scheduleToWord`,
`candidateScheduleList`, `edgesOfFin`, `partialScheduleListOfFin`, and `candidateSlotScore` are
unencoded typed specification bridges. Total fallback conventions: `wordToSchedule` clamps digits
`≥ r` and missing positions to `0`; `streamBestSlotLabel` returns `List.replicate Q 0` when
`r ^ Q = 0`; `clearedPartialCollision`, `updateSlotSchedules`, and `readSlotSchedule` use total
`List.getD` / `List.set` defaults on out-of-bounds indices; `scoreDenom` replaces zero
normalizers `numEdges * C` or `Q * n` by `1`, and is `0` when `r = 0`; and
`clearedIncidencePotential` and `clearedGroupPotential` use truncated subtraction in `ℕ`. They and
`clearedJointScore` are exact cleared numerators for `1 ≤ r` and `K = r ^ Q` on the typed bridge
lists `edgesOfFin` and `partialScheduleListOfFin`, where no subtraction truncates.

## Main definitions

* `StreamSlotIn`, `encSlotSelectAcc`, `encStreamSlotIn`: streaming input record and encodings.
* `streamBestSlotCertificate`: uniform `NativeCertificate` for `streamBestSlotLabel`.

## Main results

* `length_encSlotSelectState_run_le`: all-prefix live-state bit bound across `j ≤ r ^ Q`.
* `computableInPolyTime_updateSlotSchedules`, `computableInPolyTime_readSlotSchedule`:
  polynomial-time slot table operations.
* `streamBestSlotCertificate_factorTimePolySpace`, `streamBestSlotCertificate_bounds`,
  `computableInO_streamBestSlotLabel`, `computableInPolySpace_streamBestSlotLabel`:
  `O((r ^ Q + 1) * poly(|input|))` native time and polynomial workspace.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §4.4, Lemma 4.5, pp. 30–32.
-/

public section

namespace Cslib.BalancedSchedules

open Finset Cslib.GenericRAM Turing.MultiTapeTM

/-! ### All-prefix bit-length bounds, `NativeCertificate`, and `ComputableInPolySpace` -/

/-- Runtime input record for `streamBestSlotLabel`. -/
structure StreamSlotIn where
  /-- Scoring parameters `(numVars, wordLen, alphabetSize, degreeCap, edges)`. -/
  params : ScoreParams
  /-- Target slot `(isFactor, slotIdx)` to optimize. -/
  slot : Bool × ℕ
  /-- Current partial variable and factor schedules. -/
  scheds : PartialSchedules
  deriving DecidableEq

/-- Encoding of `SlotSelectAcc`: framed `encScoreParams`, framed `(encBool, encUnary)` slot,
framed `encPartialSchedules`, then silent-option `(word, score)`. -/
enc_structure encSlotSelectAcc : SlotSelectAcc where
  params : encScoreParams,
  slot : (encProd encBool encUnary),
  scheds : encPartialSchedules,
  best : (encSilentOption (encProd (encList encNat) encNat))

/-- Encoding of `StreamSlotIn`: framed `encScoreParams`, framed `(encBool, encUnary)` slot,
then `encPartialSchedules`. -/
enc_structure encStreamSlotIn : StreamSlotIn where
  params : encScoreParams,
  slot : (encProd encBool encUnary),
  scheds : encPartialSchedules

/-- All-prefix live-state bit-length bound for the inner `IndexFold.run selectSlotStep` loop across
every visited prefix `j ≤ r ^ Q` (never multiplying workspace by `r ^ Q`). -/
theorem length_encSlotSelectState_run_le (n Q r C : ℕ) (edges : List (ℕ × ℕ))
    (scheds : PartialSchedules) (slot : Bool × ℕ) {j : ℕ} (hj : j ≤ r ^ Q) :
    (encProd encNat encSlotSelectAcc
      (IndexFold.run selectSlotStep j ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds, none⟩)).length ≤
      2 * (encStreamSlotIn ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds⟩).length +
        8 * Q * (encNat r).length + 4 * Q + 2 * (encNat r).length + (encNat C).length +
        2 * (encNat edges.length).length + 2 * (encNat n).length + 2 * (encNat Q).length + 28 := by
  let init : SlotSelectAcc := ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds, none⟩
  have hp := run_selectSlotStep_params ⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩ slot scheds j
  have hj_len : (encNat j).length ≤ Q * (encNat r).length + 1 :=
    (length_encNat_mono hj).trans (length_encNat_pow_le r Q)
  have hbest : (encSilentOption (encProd (encList encNat) encNat)
      (IndexFold.run selectSlotStep j init).2.best).length ≤
      6 * Q * (encNat r).length + 4 * Q + 2 * (encNat r).length + (encNat C).length +
        2 * (encNat edges.length).length + 2 * (encNat n).length + 2 * (encNat Q).length + 20 := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [IndexFold.run_zero, init, encSilentOption_none, List.length_nil]; omega
    · obtain ⟨jStar, hjStar_lt, hopt, _, _, _⟩ :=
        run_selectSlotStep_spec n Q r C edges scheds slot hjpos
      rw [hopt, encSilentOption_some, List.length_cons, length_encProd]
      dsimp only [candidateSlotScore]
      have hw := length_encList_word_le (length_decodeLabelWord r Q jStar)
        (fun _ hx => mem_decodeLabelWord_lt_max (lt_of_lt_of_le hjStar_lt hj) hx)
      have hsc := length_encNat_clearedJointScore_le n Q r C edges
        (updateSlotSchedules slot (some (decodeLabelWord r Q jStar)) scheds).varSched
        (updateSlotSchedules slot (some (decodeLabelWord r Q jStar)) scheds).facSched
      linarith
  rw [IndexFold.length_run]
  simp only [encSlotSelectAcc_apply, encSlotSelectAccFields, encStreamSlotIn_apply,
    encStreamSlotInFields, length_encProd, hp.1, hp.2.1, hp.2.2]
  linarith

/-- `updateSlotSchedules` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_updateSlotSchedules :
    ComputableInPolyTime
      (fun (((slot, val), scheds) : ((Bool × ℕ) × Option (List ℕ)) × PartialSchedules) =>
        updateSlotSchedules slot val scheds)
      (encProd (encProd (encProd encBool encUnary) encPartialWord) encPartialSchedules)
      encPartialSchedules := by
  polytime [updateSlotSchedules]

/-- `readSlotSchedule` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_readSlotSchedule :
    ComputableInPolyTime (fun p : (Bool × ℕ) × PartialSchedules => readSlotSchedule p.1 p.2)
      (encProd (encProd encBool encUnary) encPartialSchedules) encPartialWord := by
  polytime [readSlotSchedule]

private theorem computableInPolyTime_updateBest {α : Type} {encIn : α ↪ List Bool}
    {bestOpt : α → Option (List ℕ × ℕ)} {candW : α → List ℕ} {candSc : α → ℕ}
    (hbestOpt : ComputableInPolyTime bestOpt encIn
      (encSilentOption (encProd (encList encNat) encNat)))
    (hw : ComputableInPolyTime candW encIn (encList encNat))
    (hsc : ComputableInPolyTime candSc encIn encNat) :
    ComputableInPolyTime
      (fun s => (bestOpt s).elim (some (candW s, candSc s)) fun best =>
        if decide (candSc s < best.2) then some (candW s, candSc s) else some best)
      encIn (encSilentOption (encProd (encList encNat) encNat)) := by fun_prop

private theorem computableInPolyTime_selectSlotStep :
    ComputableInPolyTime selectSlotStep (encProd encNat encSlotSelectAcc) encSlotSelectAcc :=
  let hs2 := ComputableInPolyTime.snd encNat encSlotSelectAcc
  let hsp := encSlotSelectAcc_params_polyTime hs2
  let hslot := encSlotSelectAcc_slot_polyTime hs2
  let hscheds := encSlotSelectAcc_scheds_polyTime hs2
  let hw := computableInPolyTime_decodeLabelWord'
    (encLabelBounds_alphabetSize_polyTime (encScoreParams_toLabelBounds_polyTime hsp))
    (encScoreDims_wordLen_polyTime (encScoreParams_toScoreDims_polyTime hsp)) (.fst _ _)
  let hcs := computableInPolyTime_updateSlotSchedules.comp
    ((hslot.prod ((ComputableInPolyTime.optionSome (encList encNat)).comp hw)).prod hscheds)
  encSlotSelectAcc_mk_polyTime hsp hslot hscheds
    (computableInPolyTime_updateBest (encSlotSelectAcc_best_polyTime hs2) hw
      (computableInPolyTime_clearedJointScore.comp (hsp.prod hcs)))

private def streamSlotCount (a : StreamSlotIn) : ℕ := a.params.alphabetSize ^ a.params.wordLen
private def streamSlotInit (a : StreamSlotIn) : SlotSelectAcc := ⟨a.params, a.slot, a.scheds, none⟩
private def extractBestSlotWord (st : ℕ × SlotSelectAcc) : List ℕ :=
  st.2.best.elim (List.replicate st.2.params.wordLen 0) Prod.fst

private theorem computableInPolyTime_streamSlotCount :
    ComputableInPolyTime streamSlotCount encStreamSlotIn encNat := by
  polytime [streamSlotCount]

private theorem computableInPolyTime_streamSlotInit :
    ComputableInPolyTime streamSlotInit encStreamSlotIn encSlotSelectAcc := by
  polytime [streamSlotInit]

private theorem computableInPolyTime_extractBestSlotWord :
    ComputableInPolyTime extractBestSlotWord
      (encProd encNat encSlotSelectAcc) (encList encNat) := by
  polytime [extractBestSlotWord]

/-- Uniform native machine certificate for single-slot candidate streaming `streamBestSlotLabel`. -/
noncomputable def streamBestSlotCertificate :
    NativeCertificate
      (fun a : StreamSlotIn =>
        streamBestSlotLabel a.params.numVars a.params.wordLen a.params.alphabetSize
          a.params.degreeCap a.params.edges a.scheds a.slot)
      encStreamSlotIn (encList encNat) :=
  ((NativeCertificate.ofPolyTime computableInPolyTime_extractBestSlotWord).comp
    (IndexFold.certificate
      (NativeCertificate.ofPolyTime computableInPolyTime_streamSlotCount)
      (NativeCertificate.ofPolyTime computableInPolyTime_streamSlotInit)
      (NativeCertificate.ofPolyTime computableInPolyTime_selectSlotStep))).congr
    fun ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds⟩ => by
      have hp := (run_selectSlotStep_params ⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩ slot scheds (r ^ Q)).1
      simp only [Function.comp_apply, extractBestSlotWord, streamSlotCount, streamSlotInit,
        streamBestSlotLabel, hp]

/-- `streamBestSlotCertificate` runs in `(r ^ Q + 1) * poly(|input|)` native time and polynomial
workspace. -/
theorem streamBestSlotCertificate_factorTimePolySpace :
    streamBestSlotCertificate.FactorTimePolySpace
      (fun a : StreamSlotIn => a.params.alphabetSize ^ a.params.wordLen + 1) := by
  let bFull (a : StreamSlotIn) :=
    8 * (encStreamSlotIn a).length * (encStreamSlotIn a).length +
      15 * (encStreamSlotIn a).length + 28
  refine (((IndexFold.certificate_factorTimePolySpace
    (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_streamSlotCount)
    (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_streamSlotInit)
    (.ofPolyTime computableInPolyTime_selectSlotStep)
    (K := fun _ => 1) (B := bFull) (fun _ => le_rfl)
    (PolyBounded.of_forall_le 51 2 fun a => by dsimp only [bFull]; nlinarith)
    (fun _ _ _ => le_rfl) fun ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds⟩ j hj => ?_).mono_const 1
    fun _ => by dsimp only [streamSlotCount]; omega).comp_ofPolyTime
    (fun _ => Nat.succ_pos _) computableInPolyTime_extractBestSlotWord).congr _
  let L := (encStreamSlotIn ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds⟩).length
  have hed := length_le_length_encList (encProd encNat encNat) edges
  have hL : n ≤ L ∧ Q ≤ L ∧ (encNat r).length ≤ L ∧ (encNat C).length ≤ L ∧ edges.length ≤ L := by
    simp only [L, encStreamSlotIn_apply, encStreamSlotInFields, encScoreParams_apply,
      encScoreParamsFields, encScoreDims_apply, encScoreDimsFields, encLabelBounds_apply,
      encLabelBoundsFields, length_encProd, encUnary_apply, List.length_replicate]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have := (length_encNat_le_self n).trans hL.1
  have := (length_encNat_le_self Q).trans hL.2.1
  have := (length_encNat_le_self edges.length).trans hL.2.2.2.2
  have := hL.2.2.2.1
  have := Nat.mul_le_mul_left 8 (Nat.mul_le_mul hL.2.1 hL.2.2.1)
  have hst := length_encSlotSelectState_run_le n Q r C edges scheds slot hj
  rw [length_encProd] at hst; dsimp only [streamSlotInit, bFull]; nlinarith

/-- Trajectory-maximum time and polynomial-workspace bounds for `streamBestSlotCertificate`. -/
theorem streamBestSlotCertificate_bounds :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧ Monotone poly ∧
      ∀ a : StreamSlotIn,
        streamBestSlotCertificate.time a ≤
            (a.params.alphabetSize ^ a.params.wordLen + 1) * poly (encStreamSlotIn a).length ∧
          streamBestSlotCertificate.space a ≤ poly (encStreamSlotIn a).length :=
  streamBestSlotCertificate_factorTimePolySpace.exists_mono_poly

/-- `streamBestSlotLabel` runs in `O((r ^ Q + 1) * poly(|input|))` native time and polynomial
workspace. -/
theorem computableInO_streamBestSlotLabel :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      ComputableInOWithOutput
        (fun a : StreamSlotIn =>
          streamBestSlotLabel a.params.numVars a.params.wordLen a.params.alphabetSize
            a.params.degreeCap a.params.edges a.scheds a.slot)
        encStreamSlotIn (encList encNat)
        (fun a => (a.params.alphabetSize ^ a.params.wordLen + 1) * poly (encStreamSlotIn a).length)
        (fun a => poly (encStreamSlotIn a).length) :=
  streamBestSlotCertificate_factorTimePolySpace.exists_poly_computableInO

/-- `streamBestSlotLabel` runs in polynomial workspace (`ComputableInPolySpace`) without
materializing `r ^ Q` candidate words. -/
theorem computableInPolySpace_streamBestSlotLabel :
    ComputableInPolySpace
      (fun a : StreamSlotIn =>
        streamBestSlotLabel a.params.numVars a.params.wordLen a.params.alphabetSize
          a.params.degreeCap a.params.edges a.scheds a.slot)
      encStreamSlotIn (encList encNat) :=
  streamBestSlotCertificate_factorTimePolySpace.computableInPolySpace

end Cslib.BalancedSchedules
