/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.GreedyLabelSchedule.Step
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Runtime construction of balanced label schedules

Completes the `(n + m)`-slot greedy pass and empty-scope factor normalization of Lemma 4.5 of
[OpenAI2026ETH] (printed pp. 30–32) on top of
`CslibFrontier.Computability.PolyTime.GreedySlotScore`.

This umbrella module re-exports `GreedyLabelSchedule.Step` (the `(n + m)`-slot pass, prefix
invariants, and Lemma 4.5 occupancy bounds) and establishes the schedule encodings, outer-loop
bit-length bounds, and uniform native machine certificates:

1. **Schedule encodings and bit-length bounds**: `encScheduleDims`, `encScheduleParams`,
   `encOuterAcc`, `encCompleteSchedules`, `length_encSlotSelectState_run_valid_le`,
   `length_encOuterState_run_valid_le`, and `length_encOuterState_run_le`.
2. **Native certificates and resource bounds**: `computableInPolyTime_slotOfIndex`,
   `greedySchedulePassCertificate`, and `constructBalancedSchedulesCertificate` certify
   `O((r ^ Q + 1) * poly(|input|))` native time and polynomial workspace (`ComputableInPolySpace`).

Public encoded `ComputableInPolyTime`, `NativeCertificate`, `ComputableInOWithOutput`, and
`ComputableInPolySpace` theorems govern `slotOfIndex`, `greedySchedulePass`,
`constructBalancedSchedules`, and their certificates (built on the concrete list/integer step and
postprocessing subroutines `pendingSlotOfState`, `greedySlotStepBody`, and
`normalizeEmptyFactorSchedules`) under `encScheduleParams` and `encOuterAcc`, whereas
`constructedVarSchedule` and `constructedFactorSchedule` are unencoded typed specification
bridges (`Fin n → Fin Q → Fin r` and `Fin m → Fin Q → Fin r`) to `greedyLabelPass`,
`completeLabels`, `normalizeEmptyFactors`, `potential`, and `occupancy`. Total fallback conventions:
`slotOfIndex` caps `s` at `n + m` via `min (n + m) s` before unary subtraction and returns `none`
for `s ≥ n + m`; `pendingSlotOfState` and `greedySlotStepBody` leave assigned or out-of-range
indices unchanged; when `r = 0` (`Q > 0`, so `r ^ Q = 0`) or a slot is `none`, fallback words are
`List.replicate Q 0` (when `Q = 0`, every word is `[]`); `normalizeEmptyFactorSchedules` sets every
empty-scope factor (`∀ e ∈ edges, e.1 ≠ f`) to `List.replicate Q 0` (group `⟨0, hr⟩` for
`d_f(t) = 1`); and `constructedVarSchedule` / `constructedFactorSchedule` clamp out-of-range digits
or missing positions to `0` via `wordToSchedule`.

## Main definitions

* `encScheduleDims`, `encScheduleParams`, `encOuterAcc`, `encCompleteSchedules`: encodings for
  schedule parameters, outer loop state, and complete schedule pairs.
* `greedySchedulePassCertificate`, `constructBalancedSchedulesCertificate`: uniform
  `NativeCertificate`s for `greedySchedulePass` and `constructBalancedSchedules`.

## Main results

* `length_encSlotSelectState_run_valid_le`, `length_encOuterState_run_valid_le`,
  `length_encOuterState_run_le`: encoded bit-length bounds across inner and outer loop prefixes.
* `computableInPolyTime_slotOfIndex`, `greedySchedulePassCertificate_factorTimePolySpace`,
  `greedySchedulePassCertificate_bounds`, `computableInO_greedySchedulePass`,
  `computableInPolySpace_greedySchedulePass`,
  `constructBalancedSchedulesCertificate_factorTimePolySpace`,
  `constructBalancedSchedulesCertificate_bounds`, `computableInO_constructBalancedSchedules`,
  `computableInPolySpace_constructBalancedSchedules`: native time and workspace bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §4.4, Lemma 4.5, pp. 30–32.
-/

public section

namespace Cslib.BalancedSchedules

open Finset Cslib.GenericRAM Turing.MultiTapeTM

/-! ### Schedule encodings, bit-length bounds, and native machine certificates -/

/-- Encoding of a pair `(varSched, facSched)` of complete schedule tables, with labels in binary:
the framed list of variable schedule words, then the list of factor schedule words. Each list is
the concatenation of its framed words, each word the concatenation of its framed labels. -/
abbrev encCompleteSchedules : List (List ℕ) × List (List ℕ) ↪ List Bool :=
  encProd (encList (encList encNat)) (encList (encList encNat))

/-- Encoding of `ScheduleDims`: framed unary `numVars`, framed unary `numFactors`, then unary
`wordLen`. -/
enc_structure encScheduleDims : ScheduleDims where
  numVars : encUnary,
  numFactors : encUnary,
  wordLen : encUnary

/-- Encoding of `ScheduleParams`: framed `encScheduleDims` (`(numVars, numFactors, wordLen)` in
unary), framed `encLabelBounds` (`(alphabetSize, degreeCap)` in binary), then binary incidence list
`edges`. -/
enc_structure encScheduleParams : ScheduleParams where
  toScheduleDims : encScheduleDims,
  toLabelBounds : encLabelBounds,
  edges : (encList (encProd encNat encNat))

/-- Encoding of `OuterAcc`: framed `encScheduleParams`, then `encPartialSchedules`. -/
enc_structure encOuterAcc : OuterAcc where
  params : encScheduleParams,
  scheds : encPartialSchedules

/-- Explicit `O((n + m + 1) * (Q + 1) * log(r + 2) + |E| * log(n + m + 2) + log(C + 2))` inner-loop
prefix bit-length bound for valid hypergraph incidences and partial schedules. -/
theorem length_encSlotSelectState_run_valid_le {n m Q r C : ℕ} {edges : List (ℕ × ℕ)}
    {scheds : PartialSchedules} {slot : Bool × ℕ} {j : ℕ}
    (hj : j ≤ r ^ Q) (hslot : slot.2 ≤ n + m)
    (hedges : ∀ e ∈ edges, e.1 < m ∧ e.2 < n)
    (h1 : scheds.varSched.length = n) (h2 : scheds.facSched.length = m)
    (hw1 : ∀ o ∈ scheds.varSched, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1)
    (hw2 : ∀ o ∈ scheds.facSched, ∀ w, o = some w → w.length = Q ∧ ∀ x ∈ w, x < max r 1) :
    (encProd encNat encSlotSelectAcc
      (IndexFold.run selectSlotStep j ⟨⟨⟨n, Q⟩, ⟨r, C⟩, edges⟩, slot, scheds, none⟩)).length ≤
      36 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) +
        28 * edges.length * ((encNat (n + m)).length + 1) + 9 * (encNat C).length + 60 := by
  have hed := length_encEdges_le_of_lt hedges
  have hsch := length_encPartialSchedules_le h1 h2 hw1 hw2
  have helen := length_encNat_le_self edges.length
  have hnlen := length_encNat_le_self n; have hQlen := length_encNat_le_self Q
  have hcub : 2 * (2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1) +
      8 * Q * (encNat r).length + 22 * (n + m) + 14 * Q + 18 * (encNat r).length + 34 ≤
      36 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) := by
    rw [show 36 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) =
      (2 * (2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1) +
        8 * Q * (encNat r).length + 22 * (n + m) + 14 * Q + 18 * (encNat r).length + 34) +
      (20 * ((n + m) * Q * (encNat r).length) + 28 * ((n + m) * Q) +
        36 * ((n + m) * (encNat r).length) + 28 * (Q * (encNat r).length) +
        2 * (n + m) + 22 * Q + 18 * (encNat r).length) by ring]
    exact Nat.le_add_right _ _
  have hed' : 4 * (encList (encProd encNat encNat) edges).length +
      2 * (encNat edges.length).length ≤ 28 * edges.length * ((encNat (n + m)).length + 1) := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left 4 hed) (Nat.mul_le_mul_left 2 helen)).trans ?_
    rw [show 28 * edges.length * ((encNat (n + m)).length + 1) =
      (4 * (edges.length * (6 * (encNat (n + m)).length + 3)) + 2 * edges.length) +
      (4 * (edges.length * (encNat (n + m)).length) + 14 * edges.length) by ring]
    exact Nat.le_add_right _ _
  refine (length_encSlotSelectState_run_le n Q r C edges scheds slot hj).trans ?_
  enc_len [encStreamSlotIn_apply, encStreamSlotInFields, encScoreParams_apply,
    encScoreParamsFields, encScoreDims_apply, encScoreDimsFields, encLabelBounds_apply,
    encLabelBoundsFields]

/-- All-prefix live-state bit-length bound for the outer `(n + m)`-slot `IndexFold.run` loop across
every visited slot prefix `s ≤ n + m`, in terms of input parameters and valid edges. -/
theorem length_encOuterState_run_valid_le {n m Q r C : ℕ} {edges : List (ℕ × ℕ)}
    {s : ℕ} (hs : s ≤ n + m) (hedges : ∀ e ∈ edges, e.1 < m ∧ e.2 < n) :
    (encProd encNat encOuterAcc
      (IndexFold.run greedySlotStepBody s
        ⟨⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩, ⟨List.replicate n none, List.replicate m none⟩⟩)).length ≤
      24 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) +
        28 * edges.length * ((encNat (n + m)).length + 1) + 8 * (encNat C).length + 40 := by
  have hp := run_greedySlotStepBody_params ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩
    ⟨List.replicate n none, List.replicate m none⟩ s
  obtain ⟨h1, h2, hw1, hw2⟩ := run_greedySlotStepBody_wf n m Q r C edges s
  have hsch := length_encPartialSchedules_le h1 h2 hw1 hw2
  have hed := length_encEdges_le_of_lt hedges
  have hslen := (length_encNat_le_self s).trans hs
  have hcub : (2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1) +
      10 * (n + m) + 4 * Q + 8 * (encNat r).length + 23 ≤
      24 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) := by
    have hring : 24 * (n + m + 1) * (Q + 1) * ((encNat r).length + 1) =
        ((2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) + 1) +
          10 * (n + m) + 4 * Q + 8 * (encNat r).length + 23) +
        (16 * ((n + m) * Q * (encNat r).length) + 20 * ((n + m) * Q) +
          24 * ((n + m) * (encNat r).length) + 24 * (Q * (encNat r).length) +
          8 * (n + m) + 20 * Q + 16 * (encNat r).length) := by ring
    rw [hring]
    exact Nat.le_add_right _ _
  have hed' : 2 * (encList (encProd encNat encNat) edges).length ≤
      28 * edges.length * ((encNat (n + m)).length + 1) := by
    refine (Nat.mul_le_mul_left 2 hed).trans ?_
    have hring : 28 * edges.length * ((encNat (n + m)).length + 1) =
        2 * (edges.length * (6 * (encNat (n + m)).length + 3)) +
        (16 * (edges.length * (encNat (n + m)).length) + 22 * edges.length) := by ring
    rw [hring]
    exact Nat.le_add_right _ _
  rw [IndexFold.length_run]
  enc_len [encOuterAcc_apply, encOuterAccFields, hp, encScheduleParams_apply,
    encScheduleParamsFields, encScheduleDims_apply, encScheduleDimsFields,
    encLabelBounds_apply, encLabelBoundsFields]

private theorem scheduleParams_parts_le (p : ScheduleParams) :
    p.numVars + p.numFactors ≤ (encScheduleParams p).length ∧
      p.wordLen ≤ (encScheduleParams p).length ∧
      (encNat p.alphabetSize).length ≤ (encScheduleParams p).length ∧
      (encNat p.degreeCap).length ≤ (encScheduleParams p).length ∧
      (encList (encProd encNat encNat) p.edges).length ≤ (encScheduleParams p).length := by
  simp only [encScheduleParams_apply, encScheduleParamsFields, encScheduleDims_apply,
    encScheduleDimsFields, encLabelBounds_apply, encLabelBoundsFields, length_encProd,
    encUnary_apply, List.length_replicate]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Unconditional all-prefix live-state bit-length bound for the outer `(n + m)`-slot
`IndexFold.run` loop in terms of input bit length `L = |encScheduleParams p|`. -/
theorem length_encOuterState_run_le (p : ScheduleParams) {s : ℕ}
    (hs : s ≤ p.numVars + p.numFactors) :
    (encProd encNat encOuterAcc
      (IndexFold.run greedySlotStepBody s
        ⟨p, ⟨List.replicate p.numVars none, List.replicate p.numFactors none⟩⟩)).length ≤
      8 * (encScheduleParams p).length ^ 3 + 4 * (encScheduleParams p).length ^ 2 +
        10 * (encScheduleParams p).length + 3 := by
  rcases p with ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩
  obtain ⟨hnm, hQ, hr, -, -⟩ := scheduleParams_parts_le ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩
  set L := (encScheduleParams ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩).length with hL
  have hp := run_greedySlotStepBody_params ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩
    ⟨List.replicate n none, List.replicate m none⟩ s
  obtain ⟨h1, h2, hw1, hw2⟩ := run_greedySlotStepBody_wf n m Q r C edges s
  have hsch := length_encPartialSchedules_le h1 h2 hw1 hw2
  have hslen : (encNat s).length ≤ L := (length_encNat_le_self s).trans (hs.trans hnm)
  have hprod : 2 * (n + m) * (2 * Q * (2 * (encNat r).length + 1) + 3) ≤
      8 * L ^ 3 + 4 * L ^ 2 + 6 * L :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnm)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQ)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hr) 1)) 3)).trans_eq (by ring)
  rw [IndexFold.length_run]
  enc_len [encOuterAcc_apply, encOuterAccFields, hp, ← hL]

/-- Structured input `(numVars, numFactors, stepIdx)` to `slotOfIndex`. -/
private structure SlotIdxIn where
  /-- Number of variable slots `n` (encoded in unary). -/
  numVars : ℕ
  /-- Number of factor slots `m` (encoded in unary). -/
  numFactors : ℕ
  /-- Outer step index `s` (encoded in binary). -/
  stepIdx : ℕ

/-- Purely private flat encoding of `SlotIdxIn`: framed unary `numVars`, framed unary
`numFactors`, then binary `stepIdx`. -/
private enc_structure encSlotIdxIn : SlotIdxIn where
  numVars : encUnary, numFactors : encUnary, stepIdx : encNat

/-- `slotOfIndex` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_slotOfIndex :
    ComputableInPolyTime (fun ((n, m), s) => slotOfIndex n m s)
      (encProd (encProd encUnary encUnary) encNat)
        (encSilentOption (encProd encBool encUnary)) := by
  let encOut := encSilentOption (encProd encBool encUnary)
  have _ := ComputableInPolyTime.binary_min_unary'
    (by polytime : ComputableInPolyTime (fun q : SlotIdxIn => q.numVars + q.numFactors)
      encSlotIdxIn encUnary)
    (by polytime : ComputableInPolyTime SlotIdxIn.stepIdx encSlotIdxIn encNat)
  have hlt {f : SlotIdxIn → ℕ} (hf : ComputableInPolyTime f encSlotIdxIn encUnary) :=
    ComputableInPolyTime.binary_lt'
      (by polytime : ComputableInPolyTime SlotIdxIn.stepIdx encSlotIdxIn encNat)
      (ComputableInPolyTime.unary_to_binary.comp' hf)
  have hstruct : ComputableInPolyTime
      (fun q : SlotIdxIn => slotOfIndex q.numVars q.numFactors q.stepIdx) encSlotIdxIn encOut := by
    refine ((hlt (f := SlotIdxIn.numVars) (by polytime)).ite'
      (by polytime : ComputableInPolyTime
        (fun q : SlotIdxIn => some (false, min (q.numVars + q.numFactors) q.stepIdx)) _ encOut)
      ((hlt (f := fun q => q.numVars + q.numFactors) (by polytime)).ite'
        (by polytime : ComputableInPolyTime
          (fun q : SlotIdxIn => some (true, min (q.numVars + q.numFactors) q.stepIdx - q.numVars))
          _ encOut)
        (.const none))).of_enc_eq fun q => ?_
    unfold slotOfIndex
    by_cases h1 : q.stepIdx < q.numVars
    · simp only [h1, decide_true, ↓reduceIte, encOut]
    · by_cases h2 : q.stepIdx < q.numVars + q.numFactors <;>
        simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, encOut]
  exact (hstruct.comp (by polytime : ComputableInPolyTime
    (fun ((n, m), s) => SlotIdxIn.mk n m s)
    (encProd (encProd encUnary encUnary) encNat) encSlotIdxIn)).of_enc_eq fun ((_, _), _) => rfl

private abbrev OuterSt : Type := ℕ × OuterAcc
private abbrev encOuterSt : OuterSt ↪ List Bool := encProd encNat encOuterAcc
private abbrev encSlotOpt : Option (Bool × ℕ) ↪ List Bool :=
  encSilentOption (encProd encBool encUnary)

/-- Structured pair of an outer loop state and a selected `(isFactor, slotIdx)` slot. -/
private structure OuterSlot where
  /-- Current outer loop state `(stepIdx, acc)`. -/
  state : OuterSt
  /-- Selected `(isFactor, slotIdx)` slot. -/
  slot : Bool × ℕ

/-- Bit-for-bit encoding of `OuterSlot` matching `encProd encOuterSt (encProd encBool encUnary)`:
framed `encOuterSt`, then `(encBool, encUnary)` slot. -/
private enc_structure encOuterSlot : OuterSlot where
  state : encOuterSt,
  slot : (encProd encBool encUnary)

private abbrev encFinIn : (OuterSlot × List ℕ) ↪ List Bool :=
  encProd encOuterSlot (encList encNat)

private def outerSlotOfPair (q : OuterSt × (Bool × ℕ)) : OuterSlot := ⟨q.1, q.2⟩

private theorem computableInPolyTime_pendingSlotOfState :
    ComputableInPolyTime pendingSlotOfState encOuterSt encSlotOpt := by
  unfold pendingSlotOfState
  have hsl := computableInPolyTime_slotOfIndex.comp' (by polytime :
    ComputableInPolyTime
      (fun st : OuterSt => ((st.2.params.numVars, st.2.params.numFactors), st.1)) encOuterSt _)
  have hq1 := ComputableInPolyTime.fst encOuterSt (encProd encBool encUnary)
  have hq2 := ComputableInPolyTime.snd encOuterSt (encProd encBool encUnary)
  have _ := (computableInPolyTime_readSlotSchedule.comp
    (hq2.prod (encOuterAcc_scheds_polyTime hq1.snd'))).optionIsSome
  exact ComputableInPolyTime.optionElimWithInput hsl (.const none) (by polytime [encSlotOpt])

private def streamSlotInOfOuter (q : OuterSlot) : StreamSlotIn :=
  let p := q.state.2.params
  ⟨⟨⟨p.numVars, p.wordLen⟩, p.toLabelBounds, p.edges⟩, q.slot, q.state.2.scheds⟩

private def finishGreedySlotStep (q : OuterSlot × List ℕ) : OuterAcc :=
  ⟨q.1.state.2.params, updateSlotSchedules q.1.slot (some q.2) q.1.state.2.scheds⟩

private theorem computableInPolyTime_streamSlotInOfOuter :
    ComputableInPolyTime streamSlotInOfOuter encOuterSlot encStreamSlotIn := by
  polytime [streamSlotInOfOuter]

private theorem computableInPolyTime_finishGreedySlotStep :
    ComputableInPolyTime finishGreedySlotStep encFinIn encOuterAcc :=
  let hq1 := ComputableInPolyTime.fst encOuterSlot (encList encNat)
  let hacc := (encOuterSlot_state_polyTime hq1).snd'
  encOuterAcc_mk_polyTime (encOuterAcc_params_polyTime hacc)
    (computableInPolyTime_updateSlotSchedules.comp
      (((encOuterSlot_slot_polyTime hq1).prod
        ((ComputableInPolyTime.optionSome (encList encNat)).comp (.snd _ _))).prod
        (encOuterAcc_scheds_polyTime hacc)))

private noncomputable def greedySlotStepBodyCertificate :
    NativeCertificate greedySlotStepBody encOuterSt encOuterAcc :=
  let cToSlot :
      NativeCertificate outerSlotOfPair (encProd encOuterSt (encProd encBool encUnary))
        encOuterSlot :=
    NativeCertificate.ofPolyTime (.of_eq fun (_, _) => rfl)
  let cId : NativeCertificate id encOuterSlot encOuterSlot :=
    NativeCertificate.linear (ComputableInOWithOutput.of_linear (.of_eq fun _ => rfl))
  NativeCertificate.option
    (NativeCertificate.ofPolyTime computableInPolyTime_pendingSlotOfState)
    (NativeCertificate.linear (ComputableInOWithOutput.snd encNat encOuterAcc))
    ((((NativeCertificate.ofPolyTime computableInPolyTime_finishGreedySlotStep).comp
      (cId.prod (streamBestSlotCertificate.comp
        (NativeCertificate.ofPolyTime computableInPolyTime_streamSlotInOfOuter)))).comp
      cToSlot).congr fun (_, _) => rfl)

private def outerCount (p : ScheduleParams) : ℕ := p.numVars + p.numFactors

private def outerInit (p : ScheduleParams) : OuterAcc :=
  ⟨p, ⟨List.replicate p.numVars none, List.replicate p.numFactors none⟩⟩

private def finalizeBalancedSchedules (acc : OuterAcc) : List (List ℕ) × List (List ℕ) :=
  let Q := acc.params.wordLen
  let edges := acc.params.edges
  (acc.scheds.varSched.map fun o => o.getD (List.replicate Q 0),
    normalizeEmptyFactorSchedules Q edges
      (acc.scheds.facSched.map fun o => o.getD (List.replicate Q 0)))

private theorem computableInPolyTime_outerCount :
    ComputableInPolyTime outerCount encScheduleParams encNat := by
  polytime [outerCount]

private theorem computableInPolyTime_outerInit :
    ComputableInPolyTime outerInit encScheduleParams encOuterAcc := by
  polytime [outerInit]

private theorem computableInPolyTime_finalizeBalancedSchedules :
    ComputableInPolyTime finalizeBalancedSchedules encOuterAcc encCompleteSchedules := by
  polytime [finalizeBalancedSchedules, normalizeEmptyFactorSchedules, encCompleteSchedules]

private noncomputable def outerAccCertificate :
    NativeCertificate
      (fun p : ScheduleParams => (IndexFold.run greedySlotStepBody (outerCount p) (outerInit p)).2)
      encScheduleParams encOuterAcc :=
  NativeCertificate.snd (IndexFold.certificate
    (NativeCertificate.ofPolyTime computableInPolyTime_outerCount)
    (NativeCertificate.ofPolyTime computableInPolyTime_outerInit)
    greedySlotStepBodyCertificate)

/-- Uniform native machine certificate for `greedySchedulePass`. -/
noncomputable def greedySchedulePassCertificate :
    NativeCertificate
      (fun p : ScheduleParams =>
        greedySchedulePass p.numVars p.numFactors p.wordLen p.alphabetSize p.degreeCap p.edges)
      encScheduleParams encPartialSchedules :=
  ((NativeCertificate.ofPolyTime (encOuterAcc_scheds_polyTime .id')).comp
    outerAccCertificate).congr fun _ => rfl

/-- Uniform native machine certificate for `constructBalancedSchedules` ([OpenAI2026ETH],
Lemma 4.5, p. 31). -/
noncomputable def constructBalancedSchedulesCertificate :
    NativeCertificate
      (fun p : ScheduleParams =>
        constructBalancedSchedules p.numVars p.numFactors p.wordLen p.alphabetSize p.degreeCap
          p.edges)
      encScheduleParams encCompleteSchedules :=
  ((NativeCertificate.ofPolyTime computableInPolyTime_finalizeBalancedSchedules).comp
    outerAccCertificate).congr fun ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩ => by
      have hp := run_greedySlotStepBody_params ⟨⟨n, m, Q⟩, ⟨r, C⟩, edges⟩
        ⟨List.replicate n none, List.replicate m none⟩ (n + m)
      dsimp only [Function.comp_apply, outerCount, outerInit, finalizeBalancedSchedules,
        constructBalancedSchedules, greedySchedulePass]
      rw [hp]

private theorem greedySlotStepBodyCertificate_factorTimePolySpace :
    greedySlotStepBodyCertificate.FactorTimePolySpace
      (fun st : OuterSt => st.2.params.alphabetSize ^ st.2.params.wordLen + 1) := by
  have hIn := streamBestSlotCertificate_factorTimePolySpace.comp_polyPre
    computableInPolyTime_streamSlotInOfOuter fun _ => Nat.succ_pos _
  have hId := (NativeCertificate.FactorTimePolySpace.ofIsPolynomial
    (NativeCertificate.linear_isPolynomial
      (ComputableInOWithOutput.of_linear (.of_eq fun _ => rfl) :
        ComputableInOWithOutput id encOuterSlot encOuterSlot _ _))).mono
    fun q : OuterSlot =>
      Nat.succ_pos (q.state.2.params.alphabetSize ^ q.state.2.params.wordLen)
  have hYesSlot := (hId.prod_same hIn).comp_ofPolyTime (fun _ => Nat.succ_pos _)
    computableInPolyTime_finishGreedySlotStep
  have hYes := (hYesSlot.comp_polyPre
    (.of_eq fun (_, _) => rfl :
      ComputableInPolyTime outerSlotOfPair (encProd encOuterSt (encProd encBool encUnary))
        encOuterSlot)
    fun _ => Nat.succ_pos _).congr fun (_, _) => rfl
  exact NativeCertificate.FactorTimePolySpace.option (fun _ => Nat.succ_pos _)
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime
      computableInPolyTime_pendingSlotOfState).mono fun _ => Nat.succ_pos _)
    ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
      (NativeCertificate.linear_isPolynomial (ComputableInOWithOutput.snd encNat encOuterAcc))).mono
      fun _ => Nat.succ_pos _)
    hYes fun _ _ _ => le_rfl

private theorem outerAccCert_factorTimePolySpace :
    outerAccCertificate.FactorTimePolySpace
      (fun p : ScheduleParams => p.alphabetSize ^ p.wordLen + 1) := by
  let bOuter (L : ℕ) := 8 * L ^ 3 + 4 * L ^ 2 + 10 * L + 3
  refine (IndexFold.certificate_factorTimePolySpace_of_polyBounded
    (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_outerCount)
    (NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_outerInit)
    greedySlotStepBodyCertificate_factorTimePolySpace
    (PolyBounded.of_forall_le 1 1 fun p => by
      simp only [outerCount, one_mul, pow_one]
      exact Nat.le_trans (scheduleParams_parts_le p).1 (Nat.le_add_right _ 1))
    (fun _ => Nat.succ_pos _) (B := fun p => bOuter (encScheduleParams p).length)
    (by growth_poly) (fun p s _ => ?_) (fun p s hs => ?_)).snd
  · have hp := run_greedySlotStepBody_params p
      ⟨List.replicate p.numVars none, List.replicate p.numFactors none⟩ s
    exact Nat.le_of_eq (by dsimp only [outerInit]; rw [hp])
  · have h := length_encOuterState_run_le p hs
    change (encProd encNat encOuterAcc (IndexFold.run greedySlotStepBody s (outerInit p))).length ≤
      bOuter (encScheduleParams p).length at h
    enc_len at h ⊢

/-- `greedySchedulePassCertificate` runs in `(r ^ Q + 1) * poly(|input|)` native time and
polynomial workspace. -/
theorem greedySchedulePassCertificate_factorTimePolySpace :
    greedySchedulePassCertificate.FactorTimePolySpace
      (fun p : ScheduleParams => p.alphabetSize ^ p.wordLen + 1) :=
  (outerAccCert_factorTimePolySpace.comp_ofPolyTime (fun _ => Nat.succ_pos _)
    (encOuterAcc_scheds_polyTime .id')).congr _

/-- `constructBalancedSchedulesCertificate` runs in `(r ^ Q + 1) * poly(|input|)` native time and
polynomial workspace. -/
theorem constructBalancedSchedulesCertificate_factorTimePolySpace :
    constructBalancedSchedulesCertificate.FactorTimePolySpace
      (fun p : ScheduleParams => p.alphabetSize ^ p.wordLen + 1) :=
  (outerAccCert_factorTimePolySpace.comp_ofPolyTime (fun _ => Nat.succ_pos _)
    computableInPolyTime_finalizeBalancedSchedules).congr _

/-- Trajectory-maximum time and polynomial-workspace bounds for `greedySchedulePassCertificate`:
`O((r ^ Q + 1) * poly(|input|))` native time and polynomial workspace. -/
theorem greedySchedulePassCertificate_bounds :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧ Monotone poly ∧
      ∀ p : ScheduleParams,
        greedySchedulePassCertificate.time p ≤
          (p.alphabetSize ^ p.wordLen + 1) * poly (encScheduleParams p).length ∧
        greedySchedulePassCertificate.space p ≤ poly (encScheduleParams p).length :=
  greedySchedulePassCertificate_factorTimePolySpace.exists_mono_poly

/-- `greedySchedulePass` runs in `O((r ^ Q + 1) * poly(|input|))` native time and polynomial
workspace. -/
theorem computableInO_greedySchedulePass :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      ComputableInOWithOutput
        (fun p : ScheduleParams =>
          greedySchedulePass p.numVars p.numFactors p.wordLen p.alphabetSize p.degreeCap p.edges)
        encScheduleParams encPartialSchedules
        (fun p => (p.alphabetSize ^ p.wordLen + 1) * poly (encScheduleParams p).length)
        (fun p => poly (encScheduleParams p).length) :=
  greedySchedulePassCertificate_factorTimePolySpace.exists_poly_computableInO

/-- `greedySchedulePass` runs in polynomial workspace (`ComputableInPolySpace`). -/
theorem computableInPolySpace_greedySchedulePass :
    ComputableInPolySpace
      (fun p : ScheduleParams =>
        greedySchedulePass p.numVars p.numFactors p.wordLen p.alphabetSize p.degreeCap p.edges)
      encScheduleParams encPartialSchedules :=
  greedySchedulePassCertificate_factorTimePolySpace.computableInPolySpace

/-- Trajectory-maximum time and polynomial-workspace bounds for
`constructBalancedSchedulesCertificate` ([OpenAI2026ETH], Lemma 4.5, pp. 30–31). -/
theorem constructBalancedSchedulesCertificate_bounds :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧ Monotone poly ∧
      ∀ p : ScheduleParams,
        constructBalancedSchedulesCertificate.time p ≤
          (p.alphabetSize ^ p.wordLen + 1) * poly (encScheduleParams p).length ∧
        constructBalancedSchedulesCertificate.space p ≤ poly (encScheduleParams p).length :=
  constructBalancedSchedulesCertificate_factorTimePolySpace.exists_mono_poly

/-- `constructBalancedSchedules` runs in `O((r ^ Q + 1) * poly(|input|))` native time
and polynomial workspace. For valid incidence endpoints, this gives
`poly(n, m, |E|, D, Q, r, C)` bit operations, where `D = r ^ (2 * Q)`. -/
theorem computableInO_constructBalancedSchedules :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      ComputableInOWithOutput
        (fun p : ScheduleParams =>
          constructBalancedSchedules p.numVars p.numFactors p.wordLen p.alphabetSize p.degreeCap
            p.edges)
        encScheduleParams encCompleteSchedules
        (fun p => (p.alphabetSize ^ p.wordLen + 1) * poly (encScheduleParams p).length)
        (fun p => poly (encScheduleParams p).length) :=
  constructBalancedSchedulesCertificate_factorTimePolySpace.exists_poly_computableInO

/-- `constructBalancedSchedules` runs in polynomial workspace (`ComputableInPolySpace`) without
materializing `r ^ Q` candidate words. -/
theorem computableInPolySpace_constructBalancedSchedules :
    ComputableInPolySpace
      (fun p : ScheduleParams =>
        constructBalancedSchedules p.numVars p.numFactors p.wordLen p.alphabetSize p.degreeCap
          p.edges)
      encScheduleParams encCompleteSchedules :=
  constructBalancedSchedulesCertificate_factorTimePolySpace.computableInPolySpace

end Cslib.BalancedSchedules
