/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Binary encoded fields for private compressor jobs

The framed program selects a contiguous slice from the exterior or hidden
bit word. Offsets, widths and zero padding are transmitted in binary. The
private machine charges their actual values when making scan cursors.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

open Turing.MultiTapeTM Cslib.WordRAM

/-- The serialized metadata for one padded physical field. -/
structure RawCut where
  /-- Select the private guess tape, or the exterior tape when false. -/
  hidden : Bool
  /-- Number of preceding bits on the selected tape. -/
  start : ℕ
  /-- Number of literal bits to read. -/
  length : ℕ
  /-- Number of zero bits after the literal bits. -/
  padding : ℕ

/-- Each numeric field of the source descriptor is binary framed. -/
def RawCut.encoding : RawCut ↪ List Bool :=
  (⟨fun c => (c.hidden, (c.start, (c.length, c.padding))), by
      intro a b h
      cases a
      cases b
      simpa using h⟩ : RawCut ↪ Bool × (ℕ × (ℕ × ℕ))).trans
    (encProd encBool (encProd encNat (encProd encNat encNat)))

/-- One source record uses three binary words and a tape tag, even when the field
itself has many literal coordinates. -/
theorem RawCut.encoding_length {w : ℕ} (c : RawCut)
    (hStart : Fits w c.start) (hLength : Fits w c.length) (hPadding : Fits w c.padding) :
    (RawCut.encoding c).length ≤ 5 * w + 5 := by
  have hs := length_encNat_le_of_lt_two_pow hStart
  have hl := length_encNat_le_of_lt_two_pow hLength
  have hp := length_encNat_le_of_lt_two_pow hPadding
  change (encProd encBool (encProd encNat (encProd encNat encNat))
    (c.hidden, (c.start, (c.length, c.padding)))).length ≤ _
  simp only [length_encProd, encBool_apply, List.length_singleton]
  omega

/-- The runtime field record paired with the two unchanged literal tapes. -/
abbrev CutInput := RawCut × (List Bool × List Bool)

/-- The field record is separate from both declared bit tapes. -/
@[expose] def cutEncoding : CutInput ↪ List Bool :=
  encProd RawCut.encoding (encProd encBits encBits)

/-- Expand the actual padded field, preserving the order in the selected bit word. -/
@[expose] def readCut (a : CutInput) : List Bool :=
  let ⟨cut, exterior, guess⟩ := a
  let tape := if cut.hidden then guess else exterior
  ((tape.drop cut.start).take cut.length) ++ List.replicate cut.padding false

/-- Numeric cursor charges include decoding their binary descriptions. -/
@[expose] def cutCost (a : CutInput) : ℕ :=
  (cutEncoding a).length + a.1.start + a.1.length + a.1.padding

private theorem list_read_slice {extent n : ℕ} (s : Slice extent n) (tape : BitString extent) :
    ((List.ofFn tape).drop s.start).take n = List.ofFn (s.read tape) := by
  have hlen : ((List.ofFn tape).drop s.start).length ≥ n := by
    have := s.endpoint
    simp only [List.length_drop, List.length_ofFn]
    omega
  apply List.ext_getElem
  · simp only [List.length_take, Nat.min_eq_left hlen, List.length_ofFn]
  · intro i _ _
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, Slice.read]

/-- Compile a verified field reference to its compact binary record. -/
def FieldRef.rawCut {outside hidden size : ℕ} (f : FieldRef outside hidden size)
    (padding : ℕ) : RawCut :=
  match f with
  | .exterior s => ⟨false, s.start, size, padding⟩
  | .internal s => ⟨true, s.start, size, padding⟩

/-- The physical cut reads the exact original field, then writes only the requested padding. -/
theorem readCut_rawCut {outside hidden size : ℕ} (f : FieldRef outside hidden size)
    (exterior : BitString outside) (guess : BitString hidden) (padding : ℕ) :
    readCut (f.rawCut padding, (List.ofFn exterior, List.ofFn guess)) =
      List.ofFn (FieldRef.read exterior guess f) ++ List.replicate padding false := by
  cases f with
  | exterior s => exact congrArg (· ++ List.replicate padding false) (list_read_slice s exterior)
  | internal s => exact congrArg (· ++ List.replicate padding false) (list_read_slice s guess)

private def zeroTransducer : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by decide
  length_final_le _ := by decide

private theorem zeroTransducer_run (word : List Bool) :
    zeroTransducer.run () word = List.replicate word.length false := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    simp only [Transducer.run_cons, zeroTransducer, List.length_cons, List.replicate_succ]
    exact congrArg (false :: ·) ih

/-- Emit unary many zero bits for the physical padding of a field. -/
theorem zeroBits_inO : ComputableInO (fun n => List.replicate n false)
    encUnary encBits id id := by
  have run : ComputableInTimeAndSpace (fun n => List.replicate n false) encUnary encBits
      (fun n => 4 * (encUnary n).length + 8) (fun _ => 0) :=
    zeroTransducer.computableInTimeAndSpace fun n => by
      change List.replicate n false = zeroTransducer.run () (List.replicate n true)
      rw [zeroTransducer_run, List.length_replicate]
  refine ComputableInO.of_bounds run 8 (fun n => ?_) (fun n => by omega) (fun n => ?_)
  · simp only [encUnary_apply, List.length_replicate, id_eq]
    omega
  · simp only [encBits_apply, List.length_replicate, id_eq]
    omega

private abbrev tripleEncoding : (ℕ × (ℕ × ℕ)) ↪ List Bool :=
  encProd encNat (encProd encNat encNat)

private abbrev rawEncoding : (Bool × (ℕ × (ℕ × ℕ))) ↪ List Bool :=
  encProd encBool tripleEncoding

private abbrev tapesEncoding : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

private def rawInput (a : CutInput) :
    (Bool × (ℕ × (ℕ × ℕ))) × (List Bool × List Bool) :=
  ((a.1.hidden, (a.1.start, (a.1.length, a.1.padding))), a.2)

private theorem cut_decodeSize (a : CutInput) :
    (encProd rawEncoding tapesEncoding (rawInput a)).length = (cutEncoding a).length := rfl

/-- A fixed deterministic multitape computation reads one framed field in time and
space linear in the descriptor, the available bytes and the actual numeric cursors. -/
theorem readCut_inO : ComputableInO readCut cutEncoding encBits cutCost cutCost := by
  let input := encProd rawEncoding tapesEncoding
  let info := ComputableInO.fst rawEncoding tapesEncoding
  let tapes := ComputableInO.snd rawEncoding tapesEncoding
  let choose := info.fst'
  let openBits := tapes.fst'
  let hiddenBits := tapes.snd'
  let start := ComputableInO.natToUnary.comp info.snd'.fst'
  let len := ComputableInO.natToUnary.comp info.snd'.snd'.fst'
  let pad := ComputableInO.natToUnary.comp info.snd'.snd'.snd'
  let selected := choose.ite hiddenBits openBits
  let dropped := ComputableInDegree.bitsDrop.inO_one.comp (selected.prod start)
  let taken := ComputableInDegree.bitsTake.inO_one.comp (dropped.prod len)
  let zeros := zeroBits_inO.comp pad
  have h := (taken.bitsAppend' zeros).of_encIn_eq (encD := cutEncoding) rawInput (fun _ => rfl)
  refine (h.of_enc_eq (g := readCut) (fun _ => rfl)).mono 100 (fun a => ?_) fun a => ?_
  all_goals
    have hParts : (encBool a.1.hidden).length + (encNat a.1.start).length +
        (encNat a.1.length).length + (encNat a.1.padding).length +
        a.2.1.length + a.2.2.length ≤ (cutEncoding a).length := by
      rw [← cut_decodeSize]
      simp only [rawInput, length_encProd, encBits_apply]
      omega
    dsimp only [Function.comp_apply, id_eq, readCut, rawInput] at *
    simp only [encUnary_apply, encBits_apply, length_encProd, List.length_replicate,
      List.length_drop] at *
    change _ ≤ 100 * ((cutEncoding a).length + a.1.start + a.1.length + a.1.padding + 1)
    rcases a with ⟨⟨bit, _, _, _⟩, _, _⟩
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

private def doubleBits : List Bool → List Bool := List.flatMap (fun bit => [bit, bit])

private def doubleTransducer : Transducer Bool Unit where
  q₀ := ()
  step _ bit := ((), [bit, bit])
  final _ := []
  length_step_le _ _ := by change 2 ≤ 2; decide
  length_final_le _ := by decide

private theorem double_run (word : List Bool) : doubleTransducer.run () word = doubleBits word := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    simp only [Transducer.run_cons, doubleTransducer, doubleBits, List.flatMap_cons] at ih ⊢
    exact congrArg ([b, b] ++ ·) ih

private def fieldWordTransducer : Transducer Bool Bool where
  q₀ := false
  step second bit := if second then (false, [false])
    else (true, if bit then [true, true] else [])
  final _ := []
  length_step_le s b := by cases s <;> cases b <;> decide
  length_final_le _ := by decide

private theorem fieldWord_run (word : List Bool) :
    fieldWordTransducer.run false (doubleBits word) = encList encNat (word.map Bool.toNat) := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    change fieldWordTransducer.run false (b :: b :: doubleBits rest) =
      encList encNat (b.toNat :: rest.map Bool.toNat)
    rw [Transducer.run_cons, Transducer.run_cons, encList_cons]
    cases b
    · exact congrArg (false :: ·) ih
    · exact congrArg (fun w => true :: true :: false :: w) ih

private theorem doubleBits_length (word : List Bool) :
    (doubleBits word).length = 2 * word.length := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    change ([b, b] ++ doubleBits rest).length = 2 * (b :: rest).length
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Encode a literal bit as an ordinary binary-encoded natural word without
changing order. The native routine uses a fixed finite-state alphabet conversion. -/
theorem bitsToWords_inO : ComputableInO (List.map Bool.toNat) encBits (encList encNat)
    List.length List.length := by
  have hd : ComputableInO doubleBits encBits encBits List.length List.length := by
    have hm := doubleTransducer.computableInTimeAndSpace
      (encIn := encBits) (encOut := encBits) (f := doubleBits)
      (fun w => (double_run w).symm)
    refine ComputableInO.of_bounds hm 8 (fun w => ?_) (fun _ => by omega) (fun w => ?_)
    · simp only [encBits_apply]
      omega
    · simp only [encBits_apply, doubleBits_length]
      omega
  have hs : ComputableInO (fieldWordTransducer.run false) encBits encBits
      List.length List.length := by
    have hm := fieldWordTransducer.computableInTimeAndSpace
      (encIn := encBits) (encOut := encBits) (f := fieldWordTransducer.run false)
      (fun _ => rfl)
    refine ComputableInO.of_bounds hm 8 (fun w => ?_) (fun _ => by omega) (fun w => ?_)
    · simp only [encBits_apply]
      omega
    · simp only [encBits_apply]
      have hl (q : Bool) : (fieldWordTransducer.run q w).length ≤ 2 * w.length := by
        induction w generalizing q with
        | nil => rfl
        | cons bit rest ih =>
          rw [Transducer.run_cons, List.length_append, List.length_cons]
          have hStep := fieldWordTransducer.length_step_le q bit
          have hTail := ih (fieldWordTransducer.step q bit).1
          omega
      have := hl false
      omega
  refine ((hs.comp hd).of_enc_eq (fun w => (fieldWord_run w).symm)).mono 3 (fun w => ?_)
    fun w => ?_
  all_goals simp only [doubleBits_length]; omega

/-- The slice loader directly emits ordinary framed words for the private RAM. -/
theorem readWordCut_inO : ComputableInO (fun a => (readCut a).map Bool.toNat)
    cutEncoding (encList encNat) cutCost cutCost := by
  refine (bitsToWords_inO.comp readCut_inO).mono 2 (fun a => ?_) fun a => ?_
  all_goals
    have hTake := Nat.min_le_left a.1.length
      (((if a.1.hidden then a.2.2 else a.2.1).drop a.1.start).length)
    simp only [readCut, List.length_append, List.length_take, List.length_replicate, cutCost]
    omega

/-- Expand a binary scratch count into framed zero words, charging the actual count. -/
theorem zeroWords_inO : ComputableInO (fun n => List.replicate n 0)
    encNat (encList encNat) id id := by
  have h := ((bitsToWords_inO.comp zeroBits_inO).comp ComputableInO.natToUnary).of_enc_eq
    (encC := encList encNat) (g := fun n => List.replicate n 0)
    (fun n => by simp [List.map_replicate])
  refine h.mono 3 (fun n => ?_) fun n => ?_
  all_goals simp only [id_eq, List.length_replicate]; omega

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

end
