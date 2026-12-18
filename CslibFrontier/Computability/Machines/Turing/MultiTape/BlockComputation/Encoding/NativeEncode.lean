/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayAccess
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool

/-!
# Native serialization of runtime-width block results

The finite machine and its control numbering are fixed; block width, residues and all window
cells are runtime data. The serializer uses exactly the semantic codec's FAIL bit, control
rank, input-first head ordering, track bits and row-major two-bit cells. Raw ternary symbol
codes are decoded before serialization: written one is `[true,true]`, not the binary code 2.

Both FAIL and successful results retain explicit window buffers at the input boundary.
Every tape must contain exactly three blocks before serialization is accepted. Thus even the
zero-filled FAIL word is paid by actual stored windows, with binary width metadata paying for
head padding when there are no work tapes. Allocating these buffers remains a caller operation.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.Encoding.NativeEncode

open Cslib Cslib.BitString MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput QueryReplay

variable {k s : ℕ} {Q : Type}

/-- Runtime block width, success tag and explicit returned local data. FAIL also retains its
buffers, so its fixed-width serialized output has an actual encoded space charge. -/
structure Args (k : ℕ) (Q : Type) where
  /-- Runtime block width in cells. -/
  width : ℕ
  /-- Outer success tag (`true` for a valid view, `false` for FAIL). -/
  success : Bool
  /-- Decoded explicit local replay data (retained even on FAIL to charge output space). -/
  raw : RawResult k Q

section

variable [Finite Q]

noncomputable section

/-- Binary encoding of `(width, (success, raw))`: framed binary block width (`encNat`), framed
outer success tag (`encBool`), and explicit decoded local data (`encRawResult`). -/
enc_structure encArgs : Args k Q where
  width : encNat, success : encBool, raw : (encRawResult (k := k) (Q := Q))

end

end

/-- Exactly three blocks on every tape. A rejected call returns the empty word. -/
@[expose] def valid (a : Args k Q) : Bool :=
  let (_, _, _, cells) := a.raw
  (List.ofFn fun tape : Fin k => decide ((cells tape).length = 3 * a.width)).all id

/-- Fixed-width little-endian binary word. It reads bits directly without allocating a power. -/
@[expose] def word (b n : ℕ) : List Bool :=
  List.ofFn fun j : Fin b.size => n.testBit j

/-- Raw ternary cells pass through the same semantic cell decoder as replay results. -/
@[expose] def cellWord (n : ℕ) : List Bool :=
  List.ofFn (encodeCell (cellOfCode n))

/-- Serialize one explicit local window. The list is streamed, without an index list. -/
@[expose] def windowWord (cells : List ℕ) : List Bool := cells.flatMap cellWord

/-- The payload in the semantic codec's field order. In particular, `finSuccEquiv k` places
`none` (the input head) first, followed by work heads. -/
@[expose] def payload (e : Q ≃ Fin s) (b : ℕ) (raw : RawResult k Q) : List Bool :=
  let (control, residues, track, cells) := raw
  List.ofFn (encodeState e control) ++
    (List.ofFn fun h : Fin (k + 1) => word b (residues (finSuccEquiv k h) % b)).flatten ++
    List.ofFn (encodeTrack track) ++ (List.ofFn fun tape : Fin k => windowWord (cells tape)).flatten

/-- Serialize a success or FAIL using the existing fixed layout. FAIL blanks every payload
bit by streaming the charged payload, rather than allocating an uncharged width-sized word. -/
@[expose] def serialize (e : Q ≃ Fin s) (a : Args k Q) : List Bool :=
  if valid a then a.success :: (payload e a.width a.raw).map (fun bit => a.success && bit) else []

private theorem finiteAppend {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {n : ℕ} {f : Fin n → α → List Bool}
    (hf : ∀ i, ComputableInSpaceWithOutput (f i) enc (encList encBool) S) :
    ComputableInSpaceWithOutput (fun a => (List.ofFn fun i => f i a).flatten)
      enc (encList encBool) S := by
  induction n with
  | zero => exact (budget_const []).of_enc_eq fun _ => rfl
  | succ n ih =>
    refine (budget_listAppend (hf 0) (ih fun i => hf i.succ)).of_enc_eq fun a => ?_
    simp only [List.ofFn_succ, List.flatten_cons]

/-- Binary width metadata pays the fixed-width head word, including at tape count zero. -/
theorem word_inSpace : ComputableInSpaceWithOutput (fun q : ℕ × ℕ => word q.1 q.2)
    (encProd encNat encNat) (encList encBool)
    (fun q => (encProd encNat encNat q).length) := by
  have h := budget_prod (budget_comp_linear natSize (fst encNat encNat)) (snd encNat encNat)
  have hwidth (q : ℕ × ℕ) : q.1.size ≤ (encProd encNat encNat q).length := by
    enc_len [← length_encNat_eq_size]
  refine (budget_comp ComputableInSpaceWithOutput.lowBits_inSpace h
    ((BigOLe.of_le hwidth).add h.length_le)).of_enc_eq fun q => ?_
  rw [Cslib.BitString.lowBits_eq_ofFn]
  rfl

private theorem cellWord_inSpace : ComputableInSpaceWithOutput cellWord encNat (encList encBool)
    (fun n => (encNat n).length) := by
  refine (by space : ComputableInSpaceWithOutput (fun n : ℕ =>
    if n = 1 then [true, false] else if n = 2 then [true, true] else [false, false])
    encNat (encList encBool) fun n => (encNat n).length).of_enc_eq fun n => ?_
  by_cases h1 : n = 1 <;> by_cases h2 : n = 2 <;> simp [cellWord, cellOfCode, h1, h2, encodeCell]

private theorem length_windowWord (cells : List ℕ) :
    (windowWord cells).length = 2 * cells.length := by
  simp [windowWord, cellWord, List.length_flatMap, Nat.mul_comm]

private theorem foldl_cells (cells : List ℕ) (out : List Bool) :
    cells.foldl (fun acc n => acc ++ cellWord n) out = out ++ windowWord cells := by
  simp only [List.foldl_append_eq_append, ← List.flatMap_def, windowWord]

/-- Cell conversion streams the supplied list, so malformed short buffers never cause padding
up to the requested block width. -/
theorem windowWord_inSpace :
    ComputableInSpaceWithOutput windowWord (encList encNat) (encList encBool)
    (fun cells => (encList encNat cells).length) := by
  have hid : ComputableInSpaceWithOutput (fun l : List ℕ => l) (encList encNat) (encList encNat)
      (fun l => (encList encNat l).length) := of_inO ComputableInDegree.id'.inO_one
  have hs := budget_listAppend (fst (encList encBool) encNat)
    (budget_comp_linear cellWord_inSpace (snd (encList encBool) encNat))
  have hstate (cells : List ℕ) (i : ℕ) (hi : i ≤ cells.length) :
      (encList encBool ((cells.take i).foldl (fun acc n => acc ++ cellWord n) [])).length ≤
        6 * (encList encNat cells).length := by
    rw [foldl_cells, List.nil_append]
    have hl := length_le_length_encList encNat cells
    have hw := length_windowWord (cells.take i)
    rw [length_encList_encBool, hw]
    nlinarith [List.length_take_le i cells]
  have hspace (cells : List ℕ) (i : ℕ) (hi : i < cells.length) :
      (encProd (encList encBool) encNat
        ((cells.take i).foldl (fun acc n => acc ++ cellWord n) [], cells[i])).length ≤
          16 * ((encList encNat cells).length + 1) := by
    have h := hstate cells i hi.le
    have hv := length_le_encList_of_mem encNat (List.getElem_mem hi)
    enc_len
  have h := ComputableInSpaceWithOutput.foldl hid
    (budget_const (Bs := fun cells => (encList encNat cells).length) []) hs hspace hstate
  refine h.weaken (.of_le_linear 64 64 fun _ => by omega) |>.of_enc_eq ?_
  intro cells
  simp only [foldl_cells, List.nil_append]

section

variable [Finite Q]

private theorem valid_inSpace : ComputableInSpaceWithOutput (valid (k := k) (Q := Q))
    encArgs encBool (fun a => (encArgs a).length) := by
  classical
  have htuple : ComputableInSpaceWithOutput
      (fun a : Args k Q => fun i : Fin k =>
        let (_, _, _, cells) := a.raw
        decide ((cells i).length = 3 * a.width))
      encArgs (encPi (Index := Fin k) encBool) fun a => (encArgs a).length :=
    pi_linear fun _ => by space
  exact (budget_finite (encC := encBool)
    (fun checks : Fin k → Bool => (List.ofFn checks).all id) htuple).of_enc_eq fun _ => rfl

/-- All data fields are serialized in native space linear in their actual encodings. -/
theorem payload_inSpace (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (fun a : ℕ × RawResult k Q => payload e a.1 a.2)
      (encProd encNat (encRawResult (k := k) (Q := Q))) (encList encBool)
      (fun a => (encProd encNat (encRawResult (k := k) (Q := Q)) a).length) := by
  classical
  let E := encProd encNat (encRawResult (k := k) (Q := Q))
  have hr := snd encNat (encRawResult (k := k) (Q := Q))
  have := word_inSpace
  have := windowWord_inSpace
  have hs := budget_finite (encC := encList encBool)
    (fun q : Option Q => List.ofFn (encodeState e q)) hr.fst'
  have ht := budget_finite (encC := encList encBool)
    (fun t : OutputSummary => List.ofFn (encodeTrack t)) hr.snd'.snd'.fst'
  have := finiteAppend (enc := E) (S := fun a => (E a).length)
    (f := fun (i : Fin (k + 1)) (a : ℕ × RawResult k Q) =>
      word a.1 (a.2.2.1 (finSuccEquiv k i) % a.1)) fun _ => by space
  have := finiteAppend (enc := E) (S := fun a => (E a).length)
    (f := fun (i : Fin k) (a : ℕ × RawResult k Q) =>
      windowWord (a.2.2.2.2 i)) fun _ => by space
  space [payload]

/-- Both tag branches have a native linear-space certificate. The FAIL branch streams the
retained payload; it cannot create a width-sized word from binary width metadata alone. -/
theorem serialize_inSpace (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (serialize e : Args k Q → List Bool) encArgs (encList encBool)
      (fun a => (encArgs a).length) := by
  classical
  have htag : ComputableInSpaceWithOutput (fun a : Args k Q => a.success) encArgs encBool
      fun a => (encArgs a).length := by space
  have := payload_inSpace (k := k) e
  have hpayload : ComputableInSpaceWithOutput (fun a : Args k Q => payload e a.width a.raw)
      encArgs (encList encBool) fun a => (encArgs a).length := by space
  -- Mapping the tag over a Boolean word is a fixed Boolean operation, not a lookup on words.
  have hmap := ComputableInSpaceWithOutput.mapWith
    (enc := encBool) (encP := encBool) (encK := encBool)
    (budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2)
      (budget_id (.refl _))) htag hpayload
  have hmap' : ComputableInSpaceWithOutput
      (fun a : Args k Q => (payload e a.width a.raw).map (fun bit => a.success && bit))
      encArgs (encList encBool) (fun a => (encArgs a).length) := by
    refine hmap.weaken ?_
    obtain ⟨c, hc⟩ := hpayload.length_le
    refine .of_le_linear (32 * (c + 1)) (32 * (c + 1)) fun a => ?_
    have hm :
        (encList encBool ((payload e a.width a.raw).map (fun bit => a.success && bit))).length =
        (encList encBool (payload e a.width a.raw)).length := by
      simp [length_encList, List.map_map, Function.comp_def, encBool_apply]
    simp only [hm, show (encBool a.success).length = 1 from rfl]
    have hmax : listMax (fun p : Bool => (encProd encBool encBool (a.success, p)).length)
        (payload e a.width a.raw) ≤ 4 := listMax_le fun _ _ => by simp [encBool_apply]
    have hc' := hc a
    nlinarith
  have := valid_inSpace (k := k) (Q := Q)
  space [serialize]

/-- Raw-word output composes directly with the native parser's `encBits` input. -/
theorem serialize_bits_inSpace (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (serialize e : Args k Q → List Bool) encArgs encBits
      (fun a => (encArgs a).length) :=
  (budget_comp_linear (f := serialize e) (g := fun l : List Bool => l)
    listToBits (serialize_inSpace e)).of_enc_eq fun _ => rfl

end

/-- Direct bit access uses the semantic codec's little-endian convention. -/
theorem word_encodeResidue {b : ℕ} [NeZero b] (n : ℕ) :
    word b (n % b) = List.ofFn (encodeResidue (n : ZMod b)) := by
  unfold word
  congr 1 with j
  simp only [encodeResidue, equivFin_symm_apply, ZMod.val_natCast]

private theorem windowWord_encode {b : ℕ} (cells : List ℕ)
    (hlen : cells.length = 3 * b) :
    windowWord cells = List.ofFn
      (blocksEquiv.symm fun port : Fin 3 => blocksEquiv.symm fun r : Fin b =>
        encodeCell (cellOfCode (cells.getD (port.val * b + r.val) 0))) := by
  simp only [ofFn_blocksEquiv_symm]
  conv_lhs => rw [← List.ofFn_getD_eq_of_length 0 hlen]
  rw [windowWord, List.flatMap_def, List.map_ofFn, List.ofFn_mul, List.flatten_flatten,
    List.map_ofFn]
  rfl

/-- Canonical window buffers serialize exactly as the existing positive-width codec. Head
residues may be arbitrary naturals: runtime modular reduction agrees with `RawResult.toView`. -/
theorem payload_eq_encodePayload (e : Q ≃ Fin s) {b : ℕ} [NeZero b]
    (raw : RawResult k Q) (hvalid : valid ⟨b, true, raw⟩ = true) :
    payload e b raw = List.ofFn (encodePayload e (raw.toView b)) := by
  rcases raw with ⟨control, residues, track, cells⟩
  have hlen (i : Fin k) : (cells i).length = 3 * b :=
    of_decide_eq_true (List.all_eq_true.mp hvalid _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hh : (List.ofFn fun h : Fin (k + 1) =>
      word b (residues (finSuccEquiv k h) % b)).flatten =
      List.ofFn (encodeHeads (fun h => (residues h : ZMod b))) := by
    rw [encodeHeads, ofFn_blocksEquiv_symm]
    exact congrArg List.flatten
      (congrArg List.ofFn (funext fun i => word_encodeResidue (residues (finSuccEquiv k i))))
  have hw : (List.ofFn fun tape : Fin k => windowWord (cells tape)).flatten =
      List.ofFn (encodeWindows (b := b) (fun h d r =>
        cellOfCode ((cells h).getD (d.val * b + r.val) 0))) := by
    unfold windowBits
    rw [encodeWindows, ofFn_blocksEquiv_symm]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
    simpa only [ZMod.val_natCast, fun r : Fin b => Nat.mod_eq_of_lt r.isLt] using
      windowWord_encode (cells i) (hlen i)
  unfold payloadBits
  simp only [payload, RawResult.toView, encodePayload, List.ofFn_fin_append, List.append_assoc]
  rw [hh, hw]

/-- Successful serialization preserves the outer tag and every field of the semantic codec. -/
theorem serialize_some (e : Q ≃ Fin s) {b : ℕ} [NeZero b] (raw : RawResult k Q)
    (hvalid : valid ⟨b, true, raw⟩ = true) :
    serialize e ⟨b, true, raw⟩ = List.ofFn (encode e (some (raw.toView b))) := by
  unfold width
  simp only [serialize, hvalid, ↓reduceIte, Bool.true_and, List.map_id_fun', id_eq,
    payload_eq_encodePayload e raw hvalid, encode, List.ofFn_succ]
  rfl

/-- FAIL is encoded at the same paid width; its buffers remain part of the caller's input. -/
theorem serialize_fail (e : Q ≃ Fin s) {b : ℕ} [NeZero b] (raw : RawResult k Q)
    (hvalid : valid ⟨b, false, raw⟩ = true) :
    serialize e ⟨b, false, raw⟩ = List.ofFn (encode (k := k) (b := b) e none) := by
  have hv : valid ⟨b, true, raw⟩ = true := hvalid
  have hp := payload_eq_encodePayload e raw hv
  unfold width
  simp only [serialize, hvalid, ↓reduceIte, Bool.false_and, hp, List.map_ofFn,
    encode, List.ofFn_succ, Function.comp_def]
  rfl

end Turing.MultiTapePTM.BlockComputation.Encoding.NativeEncode
