/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifSlice
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ClockedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Foundations.Data.List.RowMajor
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifInput

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Prepare the physical local motif from the compact guessed frame

The issued motif descriptor carries the prepared fixed register and table
words, nine slice records, a binary scratch count and the dense claim. The
public bit tape stays in the descriptor. A single private word supplies all
hidden references; its bits are never supplied as part of the public header.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

open Turing.MultiTapeTM NativeMotifLayout Cslib.WordRAM

/-- The compact frame for one local occurrence, before its private guesses. -/
structure RawFrame where
  /-- The fixed register image and fixed lookup tables, in physical order. -/
  head : List ℕ
  /-- Eight supply fields in supply order, then the padded exterior field. -/
  cuts : Fin 9 → RawCut
  /-- Number of zero scratch words before the supplied claim. -/
  scratch : ℕ
  /-- The literal claim in scalar number order. -/
  claim : List ℕ
  /-- The public tape addressed by the exterior field references. -/
  exterior : List Bool

private abbrev FrameRep := List ℕ × ((Fin 9 → RawCut) × (ℕ × (List ℕ × List Bool)))

private def RawFrame.rep (f : RawFrame) : FrameRep :=
  (f.head, (f.cuts, (f.scratch, (f.claim, f.exterior))))

private noncomputable abbrev frameRepEncoding : FrameRep ↪ List Bool :=
  encProd (encList encNat) (encProd (encPi RawCut.encoding)
    (encProd encNat (encProd (encList encNat) encBits)))

/-- Frame metadata and tape words use the existing delimited product encoding. -/
noncomputable def RawFrame.encoding : RawFrame ↪ List Bool :=
  (⟨RawFrame.rep, by
    intro a b h
    cases a
    cases b
    simpa [RawFrame.rep] using h⟩ : RawFrame ↪ FrameRep).trans frameRepEncoding

/-- The candidate private word is separate from all public input. -/
@[expose] noncomputable def framedInput : RawFrame × List Bool ↪ List Bool :=
  encProd RawFrame.encoding encBits

/-- Read one field from the two physical bit tapes. -/
@[expose] def RawFrame.cutInput (a : RawFrame × List Bool) (j : Fin 9) : CutInput :=
  (a.1.cuts j, (a.1.exterior, a.2))

private def frameFields (a : RawFrame × List Bool) : List (Fin 9) → List ℕ
  | [] => []
  | j :: js => (readCut (RawFrame.cutInput a j)).map Bool.toNat ++ frameFields a js

/-- Expand into the exact input-list order consumed by the fixed processor. -/
def frameWords (a : RawFrame × List Bool) : List ℕ :=
  a.1.head ++ frameFields a (List.finRange 9) ++ List.replicate a.1.scratch 0 ++ a.1.claim

/-- Charge each of the nine cuts and the allocated scratch, plus the full input encoding. -/
@[expose] noncomputable def frameCost (a : RawFrame × List Bool) : ℕ :=
  (framedInput a).length + a.1.scratch + ∑ j : Fin 9, cutCost (RawFrame.cutInput a j)

private theorem cut_input_inO (j : Fin 9) :
    ComputableInO (fun a => RawFrame.cutInput a j) framedInput cutEncoding
      (fun a => (framedInput a).length) (fun a => (framedInput a).length) := by
  let d := ComputableInO.fst frameRepEncoding encBits
  let g := ComputableInO.snd frameRepEncoding encBits
  let cuts := d.snd'.fst'
  let ex := d.snd'.snd'.snd'.snd'
  let cj := (ComputableInO.pi_apply RawCut.encoding j).comp_linear cuts
  let reframe := (cj.prod (ex.prod g)).of_encIn_eq
    (encD := framedInput) (fun a => (a.1.rep, a.2)) (fun _ => rfl)
  refine (reframe.of_enc_eq (encC := cutEncoding) (g := fun a => RawFrame.cutInput a j)
    (fun _ => rfl)).mono 5 (fun a => ?_) fun a => ?_
  all_goals
    have he : (encProd frameRepEncoding encBits (a.1.rep, a.2)).length =
        (framedInput a).length := rfl
    dsimp only [Function.comp_apply]
    omega

private theorem frame_fields_inO (js : List (Fin 9)) :
    ComputableInO (fun a => frameFields a js) framedInput (encList encNat)
      (fun a => (framedInput a).length +
        (js.map (fun j => (framedInput a).length + cutCost (RawFrame.cutInput a j))).sum)
      (fun a => (framedInput a).length +
        (js.map (fun j => (framedInput a).length + cutCost (RawFrame.cutInput a j))).sum) := by
  induction js with
  | nil => simpa only [frameFields, List.map_nil, List.sum_nil, Nat.add_zero] using
      (ComputableInO.const (encIn := framedInput) (encMid := encList encNat) [])
  | cons j js ih =>
    simpa only [frameFields, List.map_cons, List.sum_cons, Function.comp_apply, Nat.add_left_comm]
      using
      (ComputableInO.listAppend' (readWordCut_inO.comp (cut_input_inO j)) ih)

/-- One fixed native multitape program expands the compact descriptor and the
actual private bit word, within the sum of the literal slice charges. -/
theorem frameWords_inO :
    ComputableInO frameWords framedInput (encList encNat) frameCost frameCost := by
  let d := ComputableInO.fst frameRepEncoding encBits
  let rebase (a : RawFrame × List Bool) := (a.1.rep, a.2)
  have head := d.fst'.of_encIn_eq (encD := framedInput) rebase (fun _ => rfl)
  have claim := d.snd'.snd'.snd'.fst'.of_encIn_eq (encD := framedInput) rebase (fun _ => rfl)
  have pad := d.snd'.snd'.fst'.of_encIn_eq (encD := framedInput) rebase (fun _ => rfl)
  have tail := (zeroWords_inO.comp pad).listAppend' claim
  have full := head.listAppend' ((frame_fields_inO (List.finRange 9)).listAppend' tail)
  have hEq := full.of_enc_eq (g := frameWords) (encC := encList encNat) (fun a => by
    simp only [frameWords, rebase, RawFrame.rep, Function.comp_apply, List.append_assoc])
  refine hEq.mono 14 (fun a => ?_) fun a => ?_
  all_goals
    have he : (encProd frameRepEncoding encBits (a.1.rep, a.2)).length =
        (framedInput a).length := rfl
    dsimp only [Function.comp_apply, rebase, RawFrame.rep, id_eq] at he ⊢
    rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change _ ≤ 14 * ((framedInput a).length + a.1.scratch +
      ∑ j : Fin 9, cutCost (RawFrame.cutInput a j) + 1)
    omega

/-- Equal-length guess tapes incur equal scan costs, irrespective of their bits. -/
theorem frameCost_eq_of_length (f : RawFrame) {guess₁ guess₂ : List Bool}
    (h : guess₁.length = guess₂.length) :
    frameCost (f, guess₁) = frameCost (f, guess₂) := by
  simp only [frameCost, framedInput, cutCost, RawFrame.cutInput, cutEncoding, length_encProd,
    encBits_apply, h]

private theorem frameFields_length (f : RawFrame) {guess₁ guess₂ : List Bool}
    (h : guess₁.length = guess₂.length) (js : List (Fin 9)) :
    (frameFields (f, guess₁) js).length = (frameFields (f, guess₂) js).length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have hTape :
        (if (f.cuts j).hidden then guess₁ else f.exterior).length =
          (if (f.cuts j).hidden then guess₂ else f.exterior).length := by
      split <;> simp only [h]
    simp only [frameFields, List.length_append, List.length_map, readCut, RawFrame.cutInput,
      List.length_take, List.length_drop, List.length_replicate, ih]
    exact congrArg (fun n => min (f.cuts j).length (n - (f.cuts j).start) +
      (f.cuts j).padding + (frameFields (f, guess₂) js).length) hTape

/-- The initialized word count depends only on the lengths of the supplied bit tapes. -/
theorem frameWords_length_eq_of_length (f : RawFrame) {guess₁ guess₂ : List Bool}
    (h : guess₁.length = guess₂.length) :
    (frameWords (f, guess₁)).length = (frameWords (f, guess₂)).length := by
  simp only [frameWords, List.length_append, frameFields_length f h]

/-- The public encoding charges the actual exterior tape and only word-sized metadata,
including the nine field records. No expansion of a private field is transmitted. -/
theorem RawFrame.encoding_length {w : ℕ} (f : RawFrame)
    (hHead : InputFits w f.head) (hClaim : InputFits w f.claim) (hScratch : Fits w f.scratch)
    (hCut : ∀ i, Fits w (f.cuts i).start ∧
      Fits w (f.cuts i).length ∧ Fits w (f.cuts i).padding) :
    (RawFrame.encoding f).length ≤ f.exterior.length +
      (f.head.length + f.claim.length) * (4 * w + 2) + (182 * w + 202) := by
  have hHead' := length_encList_le_of_inputFits hHead
  have hClaim' := length_encList_le_of_inputFits hClaim
  have hScratch' := length_encNat_le_of_lt_two_pow hScratch
  have hCuts' := length_encPi_le RawCut.encoding f.cuts (bound := 5 * w + 5)
    (fun i => by
      obtain ⟨ha, hb, hc⟩ := hCut i
      exact (f.cuts i).encoding_length ha hb hc)
  simp only [Fintype.card_fin] at hCuts'
  change (frameRepEncoding f.rep).length ≤ _
  simp only [RawFrame.rep, length_encProd, encBits_apply]
  nlinarith

/-- The sum-of-cuts initialization charges at most nine scans of the two tape
lengths, plus their binary headers and numeric cursor bounds. -/
theorem frameCost_le {w cap : ℕ} (f : RawFrame) (guess : List Bool)
    (hCuts : ∀ i, Fits w (f.cuts i).start ∧
      Fits w (f.cuts i).length ∧ Fits w (f.cuts i).padding)
    (hCap : ∀ i, (f.cuts i).start + (f.cuts i).length + (f.cuts i).padding ≤ cap) :
    frameCost (f, guess) ≤ (framedInput (f, guess)).length + f.scratch +
      9 * (10 * w + 12 + 2 * f.exterior.length + guess.length + cap) := by
  unfold frameCost
  apply Nat.add_le_add_left
  let charge := 10 * w + 12 + 2 * f.exterior.length + guess.length + cap
  have hCharge : (∑ _ : Fin 9, charge) = 9 * charge := by simp
  change _ ≤ 9 * charge
  rw [← hCharge]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨ha, hb, hc⟩ := hCuts i
  have hEnc := (f.cuts i).encoding_length ha hb hc
  have hi := hCap i
  simp only [cutCost, RawFrame.cutInput, cutEncoding, length_encProd, encBits_apply]
  omega

variable {S : Sizes} {v : Party} {outside hidden : ℕ}

private def sourceCut (D : Descriptor S v outside hidden) (e : Supply) : RawCut :=
  if h : supplySrc e = v ∨ supplyTgt e = v then
    (D.supply ⟨e, h⟩).rawCut (S.stride - (S.copies * S.selectorBits + D.payload e))
  else ⟨false, 0, 0, S.stride⟩

/-- Issue the compact fields for this actual six-party motif. Only the original
public tape is included. Private tapes are references until after guessing. -/
noncomputable def compileFrame (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars) :
    RawFrame where
  head := args D ++ widthImage width ++ [0, S.targetBits] ++ indexImage shape index
  cuts := Fin.addCases (m := 8) (n := 1)
    (fun i => sourceCut D (NativeAdmission.supplyOrder i)) (fun _ => D.target.rawCut 0)
  scratch := 9 + 11 * S.copies
  claim := List.ofFn D.claim
  exterior := List.ofFn publicBits

private theorem sourceCut_eq (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) (e : Supply) :
    (readCut (sourceCut D e, (List.ofFn publicBits, List.ofFn guess))).map Bool.toNat =
      List.ofFn (sourceCell D publicBits guess e) := by
  by_cases h : supplySrc e = v ∨ supplyTgt e = v
  · let f := D.supply ⟨e, h⟩
    let L := S.copies * S.selectorBits + D.payload e
    have hSize : L ≤ S.stride := Nat.add_le_add_left (D.payload_le e) _
    rw [sourceCut, dite_eq_left h, readCut_rawCut]
    change ((List.ofFn (FieldRef.read publicBits guess f)) ++
      List.replicate (S.stride - L) false).map Bool.toNat = _
    rw [List.map_append, List.map_ofFn, List.map_replicate]
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, List.length_replicate]
      omega
    · intro i hi hj
      have hf : i < S.stride := by simpa only [List.length_ofFn] using hj
      by_cases inField : i < L
      · rw [List.getElem_append_left (by rwa [List.length_ofFn]), List.getElem_ofFn,
          List.getElem_ofFn]
        have hJ : i < S.copies * S.selectorBits + D.payload e := inField
        simp only [sourceCell, dite_eq_left h, dite_eq_left hJ, f, Function.comp_def]
      · have hJ : ¬i < S.copies * S.selectorBits + D.payload e := inField
        rw [List.getElem_append_right (by
          rw [List.length_ofFn]
          change L ≤ i
          omega), List.getElem_replicate, List.getElem_ofFn]
        simp only [sourceCell, dite_eq_left h, dite_eq_right hJ, Bool.toNat_false]
  · rw [sourceCut, dite_eq_right h]
    simp only [readCut, Bool.false_eq_true, ↓reduceIte, List.drop_zero, List.take_zero,
      List.nil_append]
    rw [List.map_replicate, Bool.toNat_false, ← List.ofFn_const]
    apply congrArg List.ofFn
    funext j
    simp only [sourceCell, dite_eq_right h]

private theorem frameFields_flatMap (a : RawFrame × List Bool) (js : List (Fin 9)) :
    frameFields a js = js.flatMap fun j => (readCut (RawFrame.cutInput a j)).map Bool.toNat := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [frameFields, List.flatMap_cons, ih]

private theorem fields_compile (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars) :
    frameFields (compileFrame D publicBits shape index, List.ofFn guess) (List.finRange 9) =
      sourceImage D publicBits guess ++ targetImage D publicBits guess := by
  let a := (compileFrame D publicBits shape index, List.ofFn guess)
  have hs (j : Fin 8) :
      (readCut (RawFrame.cutInput a (Fin.castAdd 1 j))).map Bool.toNat =
        List.ofFn (sourceCell D publicBits guess (NativeAdmission.supplyOrder j)) := by
    simpa only [a, RawFrame.cutInput, compileFrame, Fin.addCases_left] using
      sourceCut_eq D publicBits guess (NativeAdmission.supplyOrder j)
  have ht :
      (readCut (RawFrame.cutInput a (Fin.natAdd 8 (0 : Fin 1)))).map Bool.toNat =
        targetImage D publicBits guess := by
    simp only [a, RawFrame.cutInput, compileFrame, Fin.addCases_right, readCut_rawCut,
      List.replicate_zero, List.append_nil, List.map_ofFn, targetImage, Function.comp_def]
  rw [frameFields_flatMap, List.finRange_succ_last,
    List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
  have hw : Fin.last 8 = Fin.natAdd 8 (0 : Fin 1) := rfl
  rw [hw, ht]
  change (List.finRange 8).flatMap
    (fun j => (readCut (RawFrame.cutInput a (Fin.castAdd 1 j))).map Bool.toNat) ++ _ = _
  simp only [hs, List.flatMap_ofFn_prod, sourceImage, rectangle]

/-- The physically computed expansion of the compact descriptor is the exact input
word list already proved to run the native local processor. -/
theorem frameWords_compile (D : Descriptor S v outside hidden)
    (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars) :
    frameWords (compileFrame D publicBits shape index, List.ofFn guess) =
      words D publicBits guess shape index := by
  rw [frameWords, fields_compile]
  simp only [compileFrame, words, List.append_assoc]

/-- Compact producer for the immutable payload of a scheduled occurrence. All references
are expanded by the existing fixed framed machine. -/
noncomputable def compilePayload (D : Descriptor S v outside hidden)
    (publicBits : BitString outside)
    {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars) :
    RawFrame :=
  { compileFrame D publicBits shape index with
    head := widthImage width ++ [0, S.targetBits] ++ indexImage shape index
    scratch := 0
    claim := [] }

/-- Expanding this actual frame gives exactly the relocatable read-only payload. -/
theorem frameWords_compilePayload (D : Descriptor S v outside hidden)
    (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars) :
    frameWords (compilePayload D publicBits shape index, List.ofFn guess) =
      payloadWords D publicBits guess shape index := by
  have frameFields_congr (js : List (Fin 9)) :
      frameFields (compilePayload D publicBits shape index, List.ofFn guess) js =
        frameFields (compileFrame D publicBits shape index, List.ofFn guess) js := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [frameFields, frameFields, ih]
      rfl
  rw [frameWords, frameFields_congr, fields_compile]
  simp only [compilePayload, payloadWords, List.replicate_zero, List.append_nil, List.append_assoc]

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

end
