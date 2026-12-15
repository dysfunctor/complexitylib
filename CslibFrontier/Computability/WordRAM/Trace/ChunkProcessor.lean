/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ChunkParser
public import CslibFrontier.Computability.WordRAM.Trace.ChunkWitnesses
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ClockedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.UnaryPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import CslibFrontier.Tactic.Degree
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ReplayJobs
import all CslibFrontier.Computability.WordRAM.Trace.ChunkWitnesses
import all CslibFrontier.Computability.WordRAM.Trace.ChunkParser

/-!
# A signed universal processor for each raw job chunk

One program simulates a fixed private job description on any sufficiently large processor.
Its raw input contains the framed program, pinned chunk parameters, the reserved chunk and
padding. Its machine guesses one rectangular indexed witness and checks the chunk on each
branch. Counting the accepting branches recovers exactly the product of the private job counts.

## Main results

* `processorWord_length`: the framed processor word has exactly `n` bits.
* `exists_processorWord_count`: one fixed signed program fits the `n ^ 100` clock and its
  universal count equals the raw chunk count.
* `exists_processorSlots_count`: the processor realizes the same count when each raw bit is
  wired to its unique input position and every other input is pinned.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  private processors][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Turing Turing.MultiTapeCTM Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.Universal.Signed

private structure ProcessorInput where
  program : List Bool
  chunk : ChunkInput
  padding : List Bool

private enc_structure eProcessorInput : ProcessorInput where
  program : encBits, chunk : eChunkInput, padding : encBits

/-- The literal signed program, the framed raw chunk with its parameters, then zero padding. -/
def processorWord (d : Desc) (n : ℕ) (bits : List Bool) : List Bool :=
  let header := delimit (eDesc d) ++ delimit (eChunkInput (processorChunkInput n bits))
  header ++ List.replicate (n - header.length) false

private def wordParts (d : Desc) (n : ℕ) (bits : List Bool) : ProcessorInput :=
  let header := delimit (eDesc d) ++ delimit (eChunkInput (processorChunkInput n bits))
  ⟨eDesc d, processorChunkInput n bits, List.replicate (n - header.length) false⟩

private theorem processorWord_eq (d : Desc) (n : ℕ) (bits : List Bool) :
    processorWord d n bits = eProcessorInput (wordParts d n bits) := by
  simp only [processorWord, wordParts, eProcessorInput_apply, encProd_apply, encBits_apply,
    List.append_assoc]

/-- A fixed controller and a reserved chunk fit an `n`-bit processor after zero padding,
for every sufficiently large `n`. -/
theorem processorWord_length (d : Desc) (n : ℕ) (hn : 4096 ≤ n)
    (hh : 16 * (eDesc d).length + 64 ≤ n) (bits : List Bool) (hb : bits.length = n / 8) :
    (processorWord d n bits).length = n := by
  have hs : 64 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have ht : 64 * n.sqrt ≤ n := (Nat.mul_le_mul_right n.sqrt hs).trans (Nat.sqrt_le n)
  have hw : headerWidth n ≤ n.sqrt :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self
  simp only [processorWord, processorChunkInput, eChunkInput_apply, List.length_append,
    length_delimit, length_encProd, encUnary_apply, List.length_replicate, encBits_apply, hb]
  omega

private def parsedJobs (a : ProcessorInput) : Option (List (List Bool)) :=
  readChunk a.chunk.width a.chunk.cap a.chunk.fuel a.chunk.bits

private abbrev ReplayInput := ProcessorInput × List Bool
private abbrev eReplayInput : ReplayInput ↪ List Bool := encProd eProcessorInput encBits

private def intoWitnessArgs (p : ReplayInput) : WitnessArgs :=
  ⟨(eProcessorInput p.1).length ^ 20, (parsedJobs p.1).getD [], p.2⟩

private def pairedJobs (p : ReplayInput) : Option (List (List ℕ × List Bool)) :=
  attachRawWitnesses (intoWitnessArgs p)

private def verifyWord (d : Desc) (p : ReplayInput) : List Bool :=
  if (parsedJobs p.1).isSome && (pairedJobs p).any (checkReplayJobs d) then [true] else []

private theorem verifyWord_eq (d : Desc) (p : ReplayInput) :
    verifyWord d p =
      if acceptRawReplay d p.1.chunk.width p.1.chunk.cap p.1.chunk.fuel
        ((eProcessorInput p.1).length ^ 20) p.1.chunk.bits p.2 then [true] else [] := by
  unfold verifyWord acceptRawReplay
  rw [← show parsedJobs p.1 = readChunk p.1.chunk.width p.1.chunk.cap
    p.1.chunk.fuel p.1.chunk.bits from rfl]
  cases h : parsedJobs p.1 <;> simp [h, pairedJobs, intoWitnessArgs]

private theorem verifyWord_ne_false (d : Desc) (p : ReplayInput) :
    verifyWord d p ≠ [false] := by
  rw [verifyWord_eq]
  split_ifs <;> decide

private theorem sum_verifyWord (d e : Desc) (n : ℕ) (hn : 4096 ≤ n)
    (hh : 16 * (eDesc e).length + 64 ≤ n) (bits : List Bool) (hb : bits.length = n / 8) :
    ((BitString.enumList ((eProcessorInput (wordParts e n bits)).length ^ 21)).countP
      (fun word => verifyWord d (wordParts e n bits, word) == [true]) : ℤ) =
        chunkCount n d bits := by
  classical
  let a := wordParts e n bits
  have ht : (eProcessorInput a).length = n :=
    (congrArg List.length (processorWord_eq e n bits).symm).trans
      (processorWord_length e n hn hh bits hb)
  change ((BitString.enumList ((eProcessorInput a).length ^ 21)).countP
    (fun word => verifyWord d (a, word) == [true]) : ℤ) = _
  rw [ht, BitString.countP_enumList, Finset.natCast_card_filter,
    chunkCount_eq_sum_acceptRawReplay d n (by omega) bits]
  apply Finset.sum_congr rfl
  intro v _
  rw [verifyWord_eq]
  change (if ((if acceptRawReplay d (headerWidth n) n.sqrt (n / 8)
        ((eProcessorInput a).length ^ 20) bits (List.ofFn v) then [true] else []) == [true])
      then (1 : ℤ) else 0) = _
  rw [ht]
  by_cases hv : acceptRawReplay d (headerWidth n) n.sqrt (n / 8) (n ^ 20) bits (List.ofFn v)
  · simp [hv]
  · simp [hv]

private def parseCost (p : ReplayInput) : ℕ :=
  (eReplayInput p).length + (eProcessorInput p.1).length +
    ((eChunkInput p.1.chunk).length + 1) ^ 4

private def pairingCost (p : ReplayInput) : ℕ :=
  ((eReplayInput p).length + (eProcessorInput p.1).length +
    ((eProcessorInput p.1).length + 1) ^ 61) +
  (parseCost p + (eDecodedChunk (parsedJobs p.1)).length + (eReplayInput p).length) +
    ((eWitnessArgs (intoWitnessArgs p)).length + 1) ^ 3

private def verifyCost (p : ReplayInput) : ℕ :=
  parseCost p + (eDecodedChunk (parsedJobs p.1)).length +
    2 * (pairingCost p + (eAttachedWitnesses (pairedJobs p)).length) +
    replayJobsTime ((pairedJobs p).getD []) + replayJobsSpace ((pairedJobs p).getD []) + 7

private theorem inputLength_degree {α : Type} (e : α ↪ List Bool) :
    ComputableInDegree (fun a => (e a).length) e encUnary 1 1 := by
  have h : ComputableInDegree (fun a => e a) e encBits 1 1 := .of_eq fun _ => rfl
  exact (ComputableInO.lengthUnary.computableInDegree DegreeBounded.self
    DegreeBounded.self (show 1 ≤ 1 from le_rfl)).comp h

private theorem verifyWord_inO (d : Desc) :
    ComputableInO (verifyWord d) eReplayInput encBits verifyCost verifyCost := by
  have ha := ComputableInO.fst eProcessorInput encBits
  have hb := ComputableInO.snd eProcessorInput encBits
  have hChunk : ComputableInDegree ProcessorInput.chunk eProcessorInput eChunkInput 1 1 := by degree
  have hParse : ComputableInO (fun p : ReplayInput => parsedJobs p.1)
      eReplayInput eDecodedChunk parseCost parseCost :=
    readChunk_degree.inO.comp (hChunk.inO_one.comp ha)
  have hJobs := (ComputableInDegree.optionGetD (encList encBits) []).inO_one.comp hParse
  have hClock := (ComputableInDegree.unary_pow_degree 20).inO.comp
    ((inputLength_degree eProcessorInput).inO_one.comp ha)
  have hChosen := (hClock.prod (hJobs.prod hb)).of_enc_eq
    (g := intoWitnessArgs) (encC := eWitnessArgs) (fun _ => rfl)
  have hPair : ComputableInO pairedJobs eReplayInput eAttachedWitnesses
      pairingCost pairingCost := by
    have hc := attachRawWitnesses_degree.inO.comp hChosen
    refine (hc.mono_le ?_ ?_).of_enc_eq (fun _ => rfl)
    all_goals
      intro p
      simp only [Function.comp_apply, pairingCost, eReplayInput, eDecodedChunk,
        encUnary_apply, List.length_replicate, show 3 * 20 + 1 = 61 by decide,
        le_refl]
  have hParseOK := (ComputableInDegree.isSome (encList encBits)).inO_one.comp hParse
  have hPairOK := (ComputableInDegree.isSome eReplayJobs).inO_one.comp hPair
  have hcheck := (checkReplayJobs_inO d).comp
    ((ComputableInDegree.optionGetD eReplayJobs []).inO_one.comp hPair)
  have hmerge := (ComputableInDegree.of_finite
    (encIn := encProd encBool (encProd encBool encBool)) (encMid := encBits)
    (fun p : Bool × Bool × Bool => if p.1 && p.2.1 && p.2.2 then [true] else [])).inO_one
  have h := hmerge.comp (hParseOK.prod (hPairOK.prod hcheck))
  refine (h.mono 1 (fun p => ?_) fun p => ?_).of_enc_eq fun p => ?_
  · simp only [Function.comp_apply, verifyCost, eDecodedChunk, eAttachedWitnesses,
      length_encProd, encBool_apply, List.length_singleton]
    omega
  · simp only [Function.comp_apply, verifyCost, eDecodedChunk, eAttachedWitnesses,
      length_encProd, encBool_apply, List.length_singleton]
    omega
  · cases hc : pairedJobs p <;> simp [Function.comp_def, hc, verifyWord, Bool.and_assoc]

private theorem processorInput_bounds (a : ProcessorInput) :
    let n := (eProcessorInput a).length
    2 ≤ n ∧ (eChunkInput a.chunk).length ≤ n ∧ a.chunk.cap ≤ n ∧ a.chunk.fuel ≤ n := by
  have hc : a.chunk.cap + a.chunk.fuel ≤ (eChunkInput a.chunk).length := by
    simp only [eChunkInput_apply, length_encProd, encUnary_apply, List.length_replicate,
      encBits_apply]
    omega
  dsimp only
  simp only [eProcessorInput_apply, length_encProd, encBits_apply]
  omega

private theorem parsedJobs_bounds (a : ProcessorInput) :
    let n := (eProcessorInput a).length
    let js := (parsedJobs a).getD []
    js.length ≤ n ∧ ∀ j ∈ js, j.length ≤ n := by
  obtain ⟨_, _, hcap, hfuel⟩ := processorInput_bounds a
  dsimp only
  cases hp : parsedJobs a with
  | none => simp
  | some js =>
    obtain ⟨hcount, hlen⟩ := readChunk_bounds (show
      readChunk a.chunk.width a.chunk.cap a.chunk.fuel a.chunk.bits = some js from hp)
    exact ⟨hcount.trans hfuel, fun j hj => (hlen j hj).trans hcap⟩

private theorem jobList_size (a : ProcessorInput) :
    let n := (eProcessorInput a).length
    ((encList encBits) ((parsedJobs a).getD [])).length ≤ 3 * (n + 1) ^ 2 := by
  let n := (eProcessorInput a).length
  obtain ⟨hcount, hjob⟩ := parsedJobs_bounds a
  have hsize := length_encList_le encBits ((parsedJobs a).getD []) (b := n)
    (fun j hj => hjob j hj)
  have h := hsize.trans (Nat.mul_le_mul_right (2 * n + 1) hcount)
  change _ ≤ 3 * (n + 1) ^ 2
  nlinarith

private theorem pairedJobs_bounds (a : ProcessorInput) (word : List Bool)
    (hw : word.length = (eProcessorInput a).length ^ 21) :
    let n := (eProcessorInput a).length
    let js := (pairedJobs (a, word)).getD []
    js.length ≤ n ∧
      ∀ p ∈ js, p.1.length ≤ n ∧ (∀ a ∈ p.1, a ≤ 1) ∧ p.2.length = n ^ 20 := by
  let n := (eProcessorInput a).length
  let js := (parsedJobs a).getD []
  obtain ⟨hc, hj⟩ := parsedJobs_bounds a
  have hunused : js.length * n ^ 20 ≤ word.length := by
    rw [hw, pow_succ' n 20]
    exact Nat.mul_le_mul_right _ hc
  obtain ⟨words, suffix, he⟩ := exists_witnessBits_append js (n ^ 20) word hunused
  change ((attachRawWitnesses ⟨n ^ 20, js, word⟩).getD []).length ≤ n ∧
    ∀ p ∈ (attachRawWitnesses ⟨n ^ 20, js, word⟩).getD [],
      p.1.length ≤ n ∧ (∀ a ∈ p.1, a ≤ 1) ∧ p.2.length = n ^ 20
  rw [he, attachRawWitnesses_witnessBits]
  by_cases hs : suffix.all (!·)
  · rw [ite_eq_left hs, Option.getD_some]
    refine ⟨by simpa only [attachReplayWords, List.length_ofFn] using hc, ?_⟩
    intro p hp
    unfold attachReplayWords at hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨by simpa only [List.length_map] using hj (js.get i) (List.get_mem ..), ?_,
      List.length_ofFn⟩
    intro s h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    cases b <;> decide
  · rw [ite_eq_right hs]; simp

private theorem verifyCost_le (a : ProcessorInput) (word : List Bool)
    (hw : word.length = (eProcessorInput a).length ^ 21) :
    verifyCost (a, word) ≤ 1000000 * ((eProcessorInput a).length + 1) ^ 84 := by
  let n := (eProcessorInput a).length
  let m := n + 1
  let p : ReplayInput := (a, word)
  have hm : 1 ≤ m := Nat.succ_pos n
  have hpow {i j : ℕ} (h : i ≤ j) : m ^ i ≤ m ^ j := Nat.pow_le_pow_right hm h
  have h1 : 1 ≤ m ^ 21 := Nat.one_le_pow _ _ hm
  have ha : n ≤ m ^ 84 := (Nat.le_succ _).trans
    (by simpa only [pow_one] using hpow (show 1 ≤ 84 by decide))
  have h841 : 1 ≤ m ^ 84 := Nat.one_le_pow _ _ hm
  obtain ⟨hn, hraw, _, _⟩ := processorInput_bounds a
  have hRaw4 : ((eChunkInput a.chunk).length + 1) ^ 4 ≤ m ^ 84 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hraw) 4).trans (hpow (by decide))
  have hW : word.length ≤ m ^ 21 := hw.trans_le (Nat.pow_le_pow_left (Nat.le_succ n) 21)
  have hEnc : (eReplayInput p).length ≤ 4 * m ^ 84 := by
    have hw' := hW.trans (hpow (show 21 ≤ 84 by decide))
    simp only [p, eReplayInput, length_encProd, encBits_apply]
    omega
  have hDecoded : (eDecodedChunk (parsedJobs a)).length ≤ 4 * m ^ 84 := by
    have hl := jobList_size a
    change ((encList encBits) ((parsedJobs a).getD [])).length ≤ 3 * m ^ 2 at hl
    have hh := hpow (show 2 ≤ 84 by decide)
    cases h : parsedJobs a with
    | none =>
      simp only [eDecodedChunk, encOption_none, List.length_nil]
      omega
    | some js =>
      simp only [h, Option.getD_some] at hl
      simp only [eDecodedChunk, encOption_some, List.length_cons]
      omega
  have hWitness : (eWitnessArgs (intoWitnessArgs p)).length + 1 ≤ 12 * m ^ 21 := by
    have hj := jobList_size a
    change ((encList encBits) ((parsedJobs a).getD [])).length ≤ 3 * m ^ 2 at hj
    have hpow' := hpow (show 2 ≤ 21 by decide)
    have ht : n ^ 20 ≤ m ^ 21 := (Nat.pow_le_pow_left (Nat.le_succ n) 20).trans
      (hpow (by decide))
    change (eProcessorInput a).length ^ 20 ≤ m ^ 21 at ht
    simp only [p, intoWitnessArgs, eWitnessArgs_apply, length_encProd, encUnary_apply,
      List.length_replicate, encBits_apply]
    omega
  have hCube : ((eWitnessArgs (intoWitnessArgs p)).length + 1) ^ 3 ≤ 1728 * m ^ 84 := by
    refine (Nat.pow_le_pow_left hWitness 3).trans ?_
    rw [Nat.mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (hpow (by decide))
  obtain ⟨hjobs, hfit⟩ := pairedJobs_bounds a word hw
  obtain ⟨hT, hS⟩ := replayJobs_resources_le n (le_trans (by decide : 1 ≤ 2) hn)
    ((pairedJobs p).getD []) hjobs fun j hj => by
      obtain ⟨hl, hb, he⟩ := hfit j hj
      exact ⟨hl, hb, he.le⟩
  have h84 : n ^ 81 ≤ m ^ 84 := (Nat.pow_le_pow_left (Nat.le_succ n) 81).trans
    (hpow (by decide))
  have hT' := hT.trans (Nat.mul_le_mul_left _ h84)
  have hS' := hS.trans (Nat.mul_le_mul_left _ h84)
  have hAttached : (eAttachedWitnesses (pairedJobs p)).length ≤ 100000 * m ^ 84 := by
    cases he : pairedJobs p with
    | none =>
      simp only [eAttachedWitnesses, encOption_none, List.length_nil]
      omega
    | some js =>
      simp only [he, Option.getD_some, replayJobsSpace] at hS'
      simp only [eAttachedWitnesses, encOption_some, List.length_cons]
      omega
  have hP61 := hpow (show 61 ≤ 84 by decide)
  change verifyCost p ≤ 1000000 * m ^ 84
  unfold verifyCost pairingCost parseCost
  change (eReplayInput p).length + n + ((eChunkInput a.chunk).length + 1) ^ 4 +
      (eDecodedChunk (parsedJobs a)).length +
      2 * (((eReplayInput p).length + n + m ^ 61) +
        ((eReplayInput p).length + n + ((eChunkInput a.chunk).length + 1) ^ 4 +
          (eDecodedChunk (parsedJobs a)).length + (eReplayInput p).length) +
        ((eWitnessArgs (intoWitnessArgs p)).length + 1) ^ 3 +
        (eAttachedWitnesses (pairedJobs p)).length) +
      replayJobsTime ((pairedJobs p).getD []) + replayJobsSpace ((pairedJobs p).getD []) + 7 ≤ _
  omega

/-- A fixed signed universal program realizes the exact completion count of a reserved raw
chunk. Its binary guessing, parsing and replay all fit the physical processor clock. -/
theorem exists_processorWord_count (d : Desc) :
    ∃ (program : Desc) (N : ℕ), Turing.MultiTapeTM.Universal.Signed.valid program ∧
      ∀ (n : ℕ), N ≤ n → ∀ bits : List Bool, bits.length = n / 8 →
        (processorWord program n bits).length = n ∧
        universalCount (processorWord program n bits) = chunkCount n d bits := by
  let target (a : ProcessorInput) := (eProcessorInput a).length ^ 21
  let T (a : ProcessorInput) := ((eProcessorInput a).length + 1) ^ 64
  let budget (a : ProcessorInput) := 1000000 * ((eProcessorInput a).length + 1) ^ 84
  have hp : ComputableInDegree target eProcessorInput encUnary 64 21 :=
    ((ComputableInDegree.unary_pow_degree 21).comp
      (inputLength_degree eProcessorInput)).mono (by decide) (by decide)
  obtain ⟨K, k, Q, _, machine, clock, hbin, _, hclock, hrun⟩ :=
    exists_verifier_machine_onLength_bigO eProcessorInput target T T
      (by obtain ⟨c, hc, _⟩ := hp.inO; exact ⟨c, hc⟩) (verifyWord d)
      (verifyCost ∘ Subtype.val) (verifyCost ∘ Subtype.val) (by
        obtain ⟨c, ⟨k, Q, hQ, tm, htm⟩, _⟩ := verifyWord_inO d
        exact ⟨c, k, Q, hQ, tm, fun a => htm a.val⟩)
      budget (fun a => verifyCost_le _ _ a.property)
  let _ := Fintype.ofFinite Q
  let e : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  let program := descCounting e machine
  let C := K * 1000004 * 2 ^ 84
  let N := max 4096 (max (16 * (eDesc program).length + 64) C)
  refine ⟨program, N, valid_descCounting e machine hbin, fun n hn bits hb => ?_⟩
  have hn' : 4096 ≤ n := le_trans (le_max_left ..) hn
  have hdesc : 16 * (eDesc program).length + 64 ≤ n :=
    le_trans (le_max_left ..) (le_trans (le_max_right ..) hn)
  have hC : C ≤ n := le_trans (le_max_right ..) (le_trans (le_max_right ..) hn)
  let a := wordParts program n bits
  have hl := processorWord_length program n hn' hdesc bits hb
  have hparts : processorWord program n bits = eProcessorInput a := processorWord_eq _ _ _
  have hlen : (eProcessorInput a).length = n := (congrArg List.length hparts.symm).trans hl
  have hsmall : clock a ≤ K * 1000004 * (n + 1) ^ 84 := by
    have h64 : (n + 1) ^ 64 ≤ (n + 1) ^ 84 :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
    have h21 : n ^ 21 ≤ (n + 1) ^ 84 := (Nat.pow_le_pow_left (Nat.le_succ n) 21).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (show 21 ≤ 84 by decide))
    have h1 : 1 ≤ (n + 1) ^ 84 := Nat.one_le_pow 84 _ (Nat.succ_pos n)
    have hN : n ≤ (n + 1) ^ 84 := (Nat.le_succ n).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ 84 by decide))
    refine (hclock a).trans ?_
    simp only [T, target, budget, hlen, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hlimit : clock a ≤ n ^ 100 := by
    have hpow : (n + 1) ^ 84 ≤ 2 ^ 84 * n ^ 84 :=
      (Nat.pow_le_pow_left (show n + 1 ≤ 2 * n by omega) 84).trans_eq (Nat.mul_pow ..)
    calc
      _ ≤ K * 1000004 * (n + 1) ^ 84 := hsmall
      _ ≤ C * n ^ 84 := (Nat.mul_le_mul_left _ hpow).trans_eq (Nat.mul_assoc ..).symm
      _ ≤ n * n ^ 84 := Nat.mul_le_mul_right _ hC
      _ = n ^ 85 := (pow_succ' n 84).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨hl, ?_⟩
  let suffix := delimit (eChunkInput a.chunk) ++ a.padding
  have hframe : eProcessorInput a = delimit (eDesc program) ++ suffix := by
    simp only [suffix, a, wordParts, eProcessorInput_apply, encProd_apply, encBits_apply]
  have hsigned : Signed.run (n ^ 100) (eProcessorInput a) =
      (machine.acceptCount (n ^ 100) (machine.initialConfig (eProcessorInput a)).tapes : ℤ) -
        (machine.branchCount (· == [false]) (n ^ 100)
          (machine.initialConfig (eProcessorInput a)).tapes : ℤ) := by
    rw [hframe]
    exact run_descCounting e machine hbin (n ^ 100) suffix
  obtain ⟨hhalt, hemp⟩ := hrun a
  have hpos : (machine.acceptCount (n ^ 100) (machine.initialConfig (eProcessorInput a)).tapes :
      ℤ) = chunkCount n d bits := by
    rw [MultiTapeCTM.acceptCount, hhalt.branchCount_eq hlimit, hhalt.branchCount_eq_countP]
    have hh := hemp.countP_eq (· == [true])
    simp only [List.countP_map, Function.comp_def] at hh
    rw [hh]
    exact sum_verifyWord d program n hn' hdesc bits hb
  have hzero : machine.branchCount (· == [false]) (n ^ 100)
      (machine.initialConfig (eProcessorInput a)).tapes = 0 := by
    rw [hhalt.branchCount_eq hlimit, hhalt.branchCount_eq_countP]
    have hh := hemp.countP_eq (· == [false])
    simp only [List.countP_map, Function.comp_def] at hh
    rw [hh]
    have he : (fun word : List Bool => verifyWord d (a, word) == [false]) = fun _ => false := by
      funext word
      exact Bool.eq_false_iff.mpr fun h => verifyWord_ne_false d (a, word) (beq_iff_eq.mp h)
    rw [he, List.countP_false]
    rfl
  rw [hparts, universalCount, hlen, hsigned, hpos, hzero, Nat.cast_zero, sub_zero]

private theorem chunk_bits_append (n : ℕ) (raw : List Bool) :
    eChunkInput (processorChunkInput n raw) = eChunkInput (processorChunkInput n []) ++ raw := by
  simp only [eChunkInput_apply, encProd_apply, processorChunkInput, encBits_apply,
    List.append_nil, List.append_assoc]

private def dataSlots {α : Type} (xs : List α) : List (Bool ⊕ α) :=
  xs.flatMap fun i => [.inl true, .inr i]

private theorem map_dataSlots {α : Type} (xs : List α) (f : α → Bool) :
    (dataSlots xs).map (Sum.elim id f) = doubled (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons _ _ hi => simp [dataSlots, ← hi]

private def inputSource {α : Type} : Bool ⊕ α → Option α
  | .inl _ => none
  | .inr i => some i

private theorem filterMap_dataSlots {α : Type} (xs : List α) :
    (dataSlots xs).filterMap inputSource = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [dataSlots, List.flatMap_cons, List.cons_append, List.nil_append,
      List.filterMap_cons_none (show inputSource (.inl true) = none from rfl),
      List.filterMap_cons_some (show inputSource (.inr a) = some a from rfl)]
    exact congrArg (a :: ·) ih

/-- Pinned prefix of a private chunk processor before the interleaved raw chunk fields. -/
def processorSlotPrefix (program : Desc) (n : ℕ) : List Bool :=
  delimit (eDesc program) ++ doubled (eChunkInput (processorChunkInput n []))

/-- A processor input slot is either a pinned bit or a single position from its raw chunk. -/
def processorSlots (program : Desc) (n : ℕ) : List (Bool ⊕ Fin (n / 8)) :=
  let pins : List (Bool ⊕ Fin (n / 8)) :=
    (processorSlotPrefix program n).map Sum.inl
  let body := pins ++ dataSlots (List.ofFn id) ++ [.inl false]
  body ++ List.replicate (n - body.length) (.inl false)

/-- Wiring the raw chunk to the processor template produces its literal signed input word. -/
theorem processorSlots_eval (program : Desc) (n : ℕ) (bits : BitString (n / 8)) :
    (processorSlots program n).map (Sum.elim id bits) =
      processorWord program n (List.ofFn bits) := by
  let pre := processorSlotPrefix program n
  let word : List (Bool ⊕ Fin (n / 8)) :=
    pre.map Sum.inl ++ dataSlots (List.ofFn id) ++ [.inl false]
  have hmap : word.map (Sum.elim id bits) = pre ++ doubled (List.ofFn bits) ++ [false] := by
    simp [word, List.map_append, map_dataSlots, List.map_ofFn, Function.comp_def]
  have hlen := congrArg List.length hmap
  rw [List.length_map] at hlen
  change (word ++ List.replicate (n - word.length) (Sum.inl false)).map (Sum.elim id bits) = _
  rw [List.map_append, hmap, List.map_replicate, hlen]
  simp only [processorWord, chunk_bits_append n (List.ofFn bits), delimit_eq_doubled
    (eChunkInput (processorChunkInput n []) ++ List.ofFn bits), doubled_append, pre,
    processorSlotPrefix,
    List.append_assoc, Sum.elim_inl, id_eq]

/-- The extracted source positions are exactly the chunk positions in order, each once. -/
theorem processorSlots_sources (program : Desc) (n : ℕ) :
    (processorSlots program n).filterMap (Sum.elim (fun _ => none) some) = List.ofFn id := by
  have hsource : (Sum.elim (fun _ => none) (some : Fin (n / 8) → Option _)) = inputSource := by
    funext s
    cases s <;> rfl
  rw [hsource]
  simp [processorSlots, List.filterMap_map, Function.comp_def, inputSource, filterMap_dataSlots]

/-- The pinned wiring has precisely the number of input slots of its physical processor. -/
theorem processorSlots_length (program : Desc) (n : ℕ) (hn : 4096 ≤ n)
    (hp : 16 * (eDesc program).length + 64 ≤ n) :
    (processorSlots program n).length = n := by
  let bits : BitString (n / 8) := fun _ => false
  have h := (congrArg List.length (processorSlots_eval program n bits)).trans
    (processorWord_length program n hn hp (List.ofFn bits) List.length_ofFn)
  simpa only [List.length_map] using h

private theorem dataSlots_length {α : Type} (xs : List α) :
    (dataSlots xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dataSlots, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons] at *
    omega

private theorem dataSlots_source {α : Type} (xs : List α) (i : ℕ) (hi : i < xs.length) :
    (dataSlots xs)[2 * i + 1]? = some (.inr xs[i]) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons x xs => rfl
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [dataSlots, List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.mul_succ, List.getElem_cons_succ]
      rw [show 2 * i + 2 + 1 = (2 * i + 1) + 1 + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ih xs hi'

/-- The exact physical bit index receiving a raw chunk bit in its private processor. -/
def processorSlotAddress (program : Desc) (n : ℕ) (i : Fin (n / 8)) : ℕ :=
  (processorSlotPrefix program n).length + 2 * i.val + 1

/-- The actual pinned processor word requires this named raw chunk bit at the stated index. -/
theorem processorSlotAddress_source (program : Desc) (n : ℕ) (i : Fin (n / 8)) :
    (processorSlots program n)[processorSlotAddress program n i]? = some (.inr i) := by
  let p : List (Bool ⊕ Fin (n / 8)) := (processorSlotPrefix program n).map Sum.inl
  let d := dataSlots (List.ofFn (id : Fin (n / 8) → Fin (n / 8)))
  let r := p ++ d ++ [Sum.inl false]
  have hi := i.isLt
  have hp : p.length = (processorSlotPrefix program n).length := by simp only [p, List.length_map]
  have hd : d.length = 2 * (n / 8) := by
    simp only [d, dataSlots_length, List.length_ofFn]
  have hr : r.length = p.length + d.length + 1 := by simp [r, Nat.add_assoc]
  let j := processorSlotAddress program n i
  have hj : j = p.length + 2 * i.val + 1 := congrArg (fun r => r + 2 * i.val + 1) hp.symm
  change (r ++ _)[j]? = _
  rw [List.getElem?_append_left (by omega), show r = (p ++ d) ++ [.inl false] from rfl,
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega), show j - p.length = 2 * i.val + 1 by omega]
  have h := dataSlots_source (List.ofFn (id : Fin (n / 8) → Fin (n / 8))) i.val
    (by simpa only [List.length_ofFn] using i.isLt)
  simpa only [d, List.getElem_ofFn, id_eq] using h

/-- Distinct raw chunk bits are wired to distinct private input positions. -/
theorem processorSlotAddress_injective (program : Desc) (n : ℕ) :
    Function.Injective (processorSlotAddress program n) := by
  intro i j h
  apply Fin.ext
  simp only [processorSlotAddress] at h
  omega

/-- The selected private input position lies within the literal processor word. -/
theorem processorSlotAddress_lt (program : Desc) (n : ℕ) (hn : 4096 ≤ n)
    (hp : 16 * (eDesc program).length + 64 ≤ n) (i : Fin (n / 8)) :
    processorSlotAddress program n i < n := by
  have h := processorSlotAddress_source program n i
  have hlen := processorSlots_length program n hn hp
  apply Nat.lt_of_not_ge
  intro h'
  have hbad : (processorSlots program n).length ≤ processorSlotAddress program n i := by
    rwa [hlen]
  rw [List.getElem?_eq_none hbad] at h
  contradiction

/-- One fixed processor counts every chunk through a pinned template with exactly `n` slots. -/
theorem exists_processorSlots_count (d : Desc) :
    ∃ (program : Desc) (N : ℕ), Signed.valid program ∧ ∀ n, N ≤ n →
      (processorSlots program n).length = n ∧ ∀ bits : BitString (n / 8),
        universalCount ((processorSlots program n).map (Sum.elim id bits)) =
          chunkCount n d (List.ofFn bits) := by
  obtain ⟨program, N, hvalid, hcount⟩ := exists_processorWord_count d
  refine ⟨program, N, hvalid, fun n hn => ⟨?_, ?_⟩⟩
  · let bits : BitString (n / 8) := fun _ => false
    have h := (congrArg List.length (processorSlots_eval program n bits)).trans
      (hcount n hn (List.ofFn bits) List.length_ofFn).1
    simpa only [List.length_map] using h
  · intro bits
    rw [processorSlots_eval]
    exact (hcount n hn (List.ofFn bits) List.length_ofFn).2

end Cslib.WordRAM.RegisterTrace.Jobs
