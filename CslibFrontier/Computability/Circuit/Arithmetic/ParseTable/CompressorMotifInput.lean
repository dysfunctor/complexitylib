/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifLayout

/-!
# One private compressor motif from exterior and hidden field slices

Each local field selects an ordered slice of the public exterior word or the
single private word of hidden fields. Two references to the same hidden field
always select the same guessed bits. The expanded physical image uses the
ordinary word-list input convention of the checked local processor.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

open Cslib.WordRAM NativeMotifLayout Turing.MultiTapeTM

/-- A contiguous ordered slice with its declared length verified. -/
structure Slice (extent size : ℕ) where
  /-- The field's local offset in the appropriate bit tape. -/
  start : ℕ
  /-- The complete field is within the selected tape. -/
  endpoint : start + size ≤ extent

/-- Read a slice in literal order. -/
@[expose] def Slice.read {extent size : ℕ} (S : Slice extent size)
    (tape : BitString extent) : BitString size :=
  fun i => tape ⟨S.start + i.val, by have := S.endpoint; have := i.isLt; omega⟩

/-- A field is addressed in one of the two actual bit tapes. -/
inductive FieldRef (outside hidden size : ℕ) where
  /-- A field supplied by the public history and final arguments. -/
  | exterior (slice : Slice outside size)
  /-- A field shared via the private hidden-bit identifiers. -/
  | internal (slice : Slice hidden size)

/-- Read literal bits with no independent guess at a referenced use. -/
@[expose] def FieldRef.read {outside hidden size : ℕ} (exterior : BitString outside)
    (guess : BitString hidden) : FieldRef outside hidden size → BitString size
  | .exterior f => f.read exterior
  | .internal f => f.read guess

/-- The local part of the private job description for one occurrence of a six-party map. -/
structure Descriptor (S : Sizes) (v : Party) (outside hidden : ℕ) where
  /-- The declared widths, checked against the decoded selectors by the private job. -/
  payload : Supply → ℕ
  /-- Each declaration fits its reserved slice. -/
  payload_le : ∀ e, payload e ≤ S.copies * S.baseBits
  /-- Each source refers to a whole local field, including its selector header. -/
  supply : (e : Incident v) →
    FieldRef outside hidden (S.copies * S.selectorBits + payload e.val)
  /-- The padded exterior coordinate in copy order. -/
  target : FieldRef outside hidden (S.copies * S.targetBits)
  /-- The claimed exponent of each scalar in the fixed dense scalar order. -/
  claim : Fin S.scalars → ℕ

variable {S : Sizes} {v : Party} {outside hidden : ℕ}

/-- The field seen by the canonical selector and payload predicate. -/
@[expose] def Descriptor.fields (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) (e : Incident v) :
    SelectorField S.copies S.selectorBits (D.payload e.val) where
  header i j := FieldRef.read publicBits guess (D.supply e)
    ⟨i.val * S.selectorBits + j.val, by
      have hi := Nat.mul_le_mul_right S.selectorBits i.isLt
      have hj := j.isLt
      rw [Nat.succ_mul] at hi
      omega⟩
  bits j := FieldRef.read publicBits guess (D.supply e)
    ⟨S.copies * S.selectorBits + j.val, by have := j.isLt; omega⟩

/-- The actual target bits split into their fixed-width local coordinates. -/
@[expose] def Descriptor.output (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) (i : Fin S.copies) : BitString S.targetBits :=
  fun j => FieldRef.read publicBits guess D.target ⟨i.val * S.targetBits + j.val, by
    have hi := Nat.mul_le_mul_right S.targetBits i.isLt
    have hj := j.isLt
    rw [Nat.succ_mul] at hi
    omega⟩

private def args (D : Descriptor S v outside hidden) : List ℕ :=
  List.ofFn (NativeRawLocalJob.initial (S.layout v) S.selectors S.copies S.selectorBits
    S.baseBits S.scalars D.payload (fun _ => 0)).regs

private def rectangle {r c : ℕ} (cell : Fin r → Fin c → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (r * c) =>
    let p := finProdFinEquiv.symm i
    cell p.1 p.2

private theorem rectangle_length {r c : ℕ} (cell : Fin r → Fin c → ℕ) :
    (rectangle cell).length = r * c := List.length_ofFn

private theorem product_offset {r c : ℕ} (i : Fin r) (j : Fin c) :
    (finProdFinEquiv (i, j)).val = c * i.val + j.val := by
  change _ + _ = _ + _
  ac_rfl

private def widthImage (width : Fin S.selectors → Supply → ℕ) : List ℕ :=
  rectangle (fun i j => width i (NativeAdmission.supplyOrder j))

private noncomputable def indexImage {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars) :
    List ℕ :=
  List.ofFn (NativeScalar.tableWord shape index)

private def sourceCell (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) (e : Supply) (j : Fin S.stride) : ℕ :=
  if h : supplySrc e = v ∨ supplyTgt e = v then
    if hj : j.val < S.copies * S.selectorBits + D.payload e then
      (FieldRef.read publicBits guess (D.supply ⟨e, h⟩) ⟨j.val, hj⟩).toNat
    else 0
  else 0

private def sourceImage (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) : List ℕ :=
  rectangle (fun i => sourceCell D publicBits guess (NativeAdmission.supplyOrder i))

private def targetImage (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) : List ℕ :=
  List.ofFn fun i => (FieldRef.read publicBits guess D.target i).toNat

/-- The immutable words of one occurrence, with no argument prefix, scratch, or local claim. -/
noncomputable def payloadWords (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars) :
    List ℕ :=
  widthImage width ++ [0, S.targetBits] ++ indexImage shape index ++
    sourceImage D publicBits guess ++ targetImage D publicBits guess

/-- The immutable payload ends exactly where the old local scratch began. -/
theorem payloadWords_end (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars)
    (hShape : shape.bits = S.baseBits) :
    widthTable + (payloadWords D publicBits guess shape index).length = S.numbers := by
  simp only [payloadWords, List.length_append, widthImage, rectangle_length, indexImage,
    sourceImage, targetImage, List.length_ofFn, List.length_cons, List.length_nil, hShape]
  unfold Sizes.numbers Sizes.target Sizes.sources Sizes.scalarTable Sizes.targetWidth
    Sizes.zeroWidth
  omega

/-- The private word frame, with exact public and guessed provenance for every source bit. -/
noncomputable def words (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars) :
    List ℕ :=
  args D ++ widthImage width ++ [0, S.targetBits] ++ indexImage shape index ++
    sourceImage D publicBits guess ++ targetImage D publicBits guess ++
    List.replicate (9 + 11 * S.copies) 0 ++ List.ofFn D.claim

/-- The raw private guess changes the content only. The packed word count is exact. -/
theorem words_length (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars)
    (hShape : shape.bits = S.baseBits) :
    (words D publicBits guess shape index).length = S.inputWords := by
  simp only [words, List.length_append, args, List.length_ofFn, widthImage, rectangle_length,
    indexImage, sourceImage, targetImage, List.length_replicate, List.length_cons,
    List.length_nil, hShape, Sizes.inputWords_eq]
  ring

private theorem read_segment {r : ℕ} (before data suffix : List ℕ) (i : Fin data.length) :
    (Data.init (before ++ data ++ suffix) : Data r).mem (before.length + 1 + i.val) = data[i] := by
  rw [show before.length + 1 + i.val = (before.length + i.val) + 1 by omega, Data.init_mem_succ]
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left i.isLt, List.getElem?_eq_getElem i.isLt]
  rfl

private theorem read_ofFn {r n : ℕ} (before suffix : List ℕ) (f : Fin n → ℕ) (i : Fin n) :
    (Data.init (before ++ List.ofFn f ++ suffix) : Data r).mem (before.length + 1 + i.val) = f i :=
  (read_segment before (List.ofFn f) suffix (Fin.cast List.length_ofFn.symm i)).trans
    (by simp [List.getElem_ofFn])

private theorem rectangle_read {r rows cols : ℕ} (before suffix : List ℕ)
    (f : Fin rows → Fin cols → ℕ) (i : Fin rows) (j : Fin cols) :
    (Data.init (before ++ rectangle f ++ suffix) : Data r).mem
      (before.length + 1 + (cols * i.val + j.val)) = f i j := by
  rw [← product_offset i j]
  unfold rectangle
  simpa only [Equiv.symm_apply_apply] using
    (read_ofFn (r := r) before suffix
      (fun p : Fin (rows * cols) =>
        let pos := finProdFinEquiv.symm p
        f pos.1 pos.2) (finProdFinEquiv (i, j)))

/-- A payload word can be moved to another block without retaining the old frame.
This identifies its original physical address with its index in the compact block. -/
theorem payloadWords_at (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars)
    (j : Fin (payloadWords D publicBits guess shape index).length) :
    (Data.init (words D publicBits guess shape index) : Data 377).mem (widthTable + j.val) =
      (payloadWords D publicBits guess shape index)[j] := by
  have h := read_segment (r := 377) (args D) (payloadWords D publicBits guess shape index)
    (List.replicate (9 + 11 * S.copies) 0 ++ List.ofFn D.claim) j
  have hAddr : (args D).length + 1 = widthTable := by
    rw [args, List.length_ofFn]
  rw [hAddr] at h
  simpa only [words, payloadWords, List.append_assoc] using h

/-- Denotation of a materialized motif frame in the standalone local processor. -/
structure Image (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars)
    (mem : ℕ → ℕ) : Prop where
  /-- The fixed source width table is ordered exactly as admission expects. -/
  widths : ∀ (i : Fin S.selectors) (j : Fin 8),
    mem (widthTable + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j)
  /-- The two constants used by the source-padding and target passes. -/
  constants : mem S.zeroWidth = 0 ∧ mem S.targetWidth = S.targetBits
  /-- The fixed dense scalar lookup table. -/
  scalars : ∀ i : Fin (NativeScalar.slots S.selectors shape.bits),
    mem (S.scalarTable + i.val) = NativeScalar.tableWord shape index i
  /-- The descriptor source reference is used at every actual field bit. -/
  source : ∀ (e : Incident v) (j : Fin (S.copies * S.selectorBits + D.payload e.val)),
    mem (S.source e.val + j.val) = (FieldRef.read publicBits guess (D.supply e) j).toNat
  /-- The descriptor target reference is used at every actual target bit. -/
  target : ∀ i : Fin (S.copies * S.targetBits),
    mem (S.target + i.val) = (FieldRef.read publicBits guess D.target i).toNat
  /-- The claim remains in the fixed dense order. -/
  claim : ∀ i : Fin S.scalars, mem (S.claim + i.val) = D.claim i

/-- Every initialized physical address denotes the indicated descriptor field, including
coordinates selected by a shared hidden-bit reference. -/
theorem image (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars)
    (hShape : shape.bits = S.baseBits) :
    Image D publicBits guess shape index
      (Data.init (words D publicBits guess shape index) : Data 377).mem := by
  let w := widthImage width
  let c : List ℕ := [0, S.targetBits]
  let t := indexImage shape index
  let s := sourceImage D publicBits guess
  let e := targetImage D publicBits guess
  let z := List.replicate (9 + 11 * S.copies) 0
  let p := List.ofFn D.claim
  have hA : (args D).length + 1 = widthTable := by rw [args, List.length_ofFn]
  have hW : (args D ++ w).length + 1 = S.zeroWidth := by
    simp only [w, List.length_append, widthImage, rectangle_length, Sizes.zeroWidth, ← hA]
    ac_rfl
  have hC : (args D ++ w ++ c).length + 1 = S.scalarTable := by
    simp only [List.length_append, Sizes.scalarTable, Sizes.targetWidth, c, List.length_cons,
      List.length_nil] at hW ⊢
    omega
  have hT : (args D ++ w ++ c ++ t).length + 1 = S.sources := by
    simp only [List.length_append, Sizes.sources, t, indexImage, List.length_ofFn, hShape]
      at hC ⊢
    omega
  have hS : (args D ++ w ++ c ++ t ++ s).length + 1 = S.target := by
    simp only [List.length_append, Sizes.target, s, sourceImage, rectangle_length] at hT ⊢
    omega
  have hP : (args D ++ w ++ c ++ t ++ s ++ e ++ z).length + 1 = S.claim := by
    simp only [List.length_append, e, targetImage, List.length_ofFn, z, List.length_replicate,
      Sizes.claim, Sizes.entries, Sizes.rows, Sizes.numbers] at hS ⊢
    omega
  constructor
  · intro i j
    have read := rectangle_read (r := 377) (args D) (c ++ t ++ s ++ e ++ z ++ p)
      (fun i j => width i (NativeAdmission.supplyOrder j)) i j
    rw [hA, ← Nat.add_assoc] at read
    simpa only [words, c, t, s, e, z, p, widthImage, List.append_assoc] using read
  · constructor
    · have read := read_segment (r := 377) (args D ++ w) c (t ++ s ++ e ++ z ++ p)
        ⟨0, by change 0 < 2; decide⟩
      rw [hW, Nat.add_zero] at read
      change _ = 0 at read
      simpa only [words, w, c, t, s, e, z, p, List.append_assoc] using read
    · have read := read_segment (r := 377) (args D ++ w) c (t ++ s ++ e ++ z ++ p)
        ⟨1, by change 1 < 2; decide⟩
      rw [hW] at read
      change _ = S.targetBits at read
      simpa only [words, w, c, t, s, e, z, p, List.append_assoc, Sizes.targetWidth] using read
  · intro i
    have read := read_ofFn (r := 377) (args D ++ w ++ c) (s ++ e ++ z ++ p)
      (NativeScalar.tableWord shape index) i
    rw [hC] at read
    simpa only [words, w, c, s, e, z, p, indexImage, List.append_assoc] using read
  · intro f i
    let row := NativeAdmission.supplyOrder.symm f.val
    have hCap : S.copies * S.selectorBits + D.payload f.val ≤ S.stride :=
      Nat.add_le_add_left (D.payload_le f.val) _
    let j := Fin.castLE hCap i
    have read := rectangle_read (r := 377) (args D ++ w ++ c ++ t) (e ++ z ++ p)
      (fun q => sourceCell D publicBits guess (NativeAdmission.supplyOrder q)) row j
    rw [hT, ← Nat.add_assoc, Nat.mul_comm S.stride row.val] at read
    have hRow := NativeAdmission.supplyOrder.apply_symm_apply f.val
    have hCell : sourceCell D publicBits guess (NativeAdmission.supplyOrder row) j =
        (FieldRef.read publicBits guess (D.supply f) i).toNat := by
      rw [show NativeAdmission.supplyOrder row = f.val from hRow]
      simp only [sourceCell, dite_eq_left f.property,
        dite_eq_left (show j.val < S.copies * S.selectorBits + D.payload f.val from i.isLt)]
      rfl
    rw [hCell] at read
    simpa only [words, w, c, t, e, z, p, sourceImage, List.append_assoc, Sizes.source, row,
      j, Fin.val_castLE] using read
  · intro i
    have read := read_ofFn (r := 377) (args D ++ w ++ c ++ t ++ s) (z ++ p)
      (fun j => (FieldRef.read publicBits guess D.target j).toNat) i
    rw [hS] at read
    simpa only [words, w, c, t, s, z, p, targetImage, List.append_assoc] using read
  · intro i
    have read := read_ofFn (r := 377) (args D ++ w ++ c ++ t ++ s ++ e ++ z) [] D.claim i
    rw [hP, List.append_nil] at read
    simpa only [words, w, c, t, s, e, z, List.append_assoc] using read

/-- The ordinary argument prefix matches the exact local processor registers. -/
theorem args_read (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars)
    (mem : ℕ → ℕ) (i : Fin 377) :
    (words D publicBits guess shape index).getD i.val 0 =
      (NativeRawLocalJob.initial (S.layout v) S.selectors S.copies S.selectorBits
        S.baseBits S.scalars D.payload mem).regs i := by
  have hi : i.val < (args D).length := by simpa only [args, List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem?_getD, words]
  simp only [List.append_assoc]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some, args, List.getElem_ofFn]
  exact congrFun (NativeRawLocalJob.initial_regs (S.layout v) S.selectors S.copies S.selectorBits
    S.baseBits S.scalars D.payload (fun _ => 0) mem) i

/-- The boxed output field transported to the actual demand dimension. -/
@[expose] def Descriptor.demandField (D : Descriptor S v outside hidden)
    (publicBits : BitString outside)
    (guess : BitString hidden) (target : Demand → ℕ) (hout : S.targetBits = targetWidth target v)
    (i : Fin S.copies) : BitString (targetWidth target v) :=
  fun j => D.output publicBits guess i (Fin.cast hout.symm j)

/-- A concrete word frame runs the checked physical processor, with its exact local exponent
verdict and a clock depending only on the descriptor dimensions. -/
theorem processor_exec {w : ℕ} (D : Descriptor S v outside hidden) (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars)
    (hShape : shape.bits = S.baseBits) (hout : S.targetBits = targetWidth target v)
    (hBits : S.baseBits ≤ w) (hSelector : S.selectorBits ≤ w)
    (hEndpoint : Fits w S.endpoint) (hFits : InputFits w (words D publicBits guess shape index)) :
    ∃ b t : ℕ, b ≤ 1 ∧ t ≤ 41 * (S.copies * S.selectorBits) +
        99 * (S.copies * S.baseBits) + 394 * S.copies + 14 * S.scalars + 849 ∧
      Executes w NativeRawLocalJob.processor
        (.init (words D publicBits guess shape index)) b t ∧
      (b = 1 ↔ ∃ labels, localEntry width target v D.payload (D.fields publicBits guess)
        (D.demandField publicBits guess target hout) = some labels ∧
          ∀ e, D.claim (index e) = exponent labels e) := by
  let ws := words D publicBits guess shape index
  let mem := (Data.init ws : Data 377).mem
  let output := D.demandField publicBits guess target hout
  have himg : Image D publicBits guess shape index mem :=
    image D publicBits guess shape index hShape
  have hSum : Fits w (S.copies * S.baseBits) := by
    apply hEndpoint.of_le
    unfold Sizes.endpoint Sizes.counters Sizes.claim Sizes.entries Sizes.rows Sizes.numbers
      Sizes.target Sizes.stride
    omega
  have valid : (S.layout v).Valid w S.selectors S.copies S.selectorBits shape.bits S.scalars
      D.payload (targetWidth target v) := by
    rw [hShape, ← hout]
    exact S.valid v w D.payload D.payload_le hBits hSelector hSum hEndpoint
  have header_read (e : Incident v) (i : Fin S.copies) (j : Fin S.selectorBits) :
      mem ((S.layout v).entry.admission.header e + i.val * S.selectorBits + j.val) =
        ((D.fields publicBits guess e).header i j).toNat := by
    have hi := Nat.mul_le_mul_right S.selectorBits i.isLt
    have hj := j.isLt
    rw [Nat.succ_mul] at hi
    simpa only [Sizes.layout, Descriptor.fields, Nat.add_assoc] using
      himg.source e ⟨i.val * S.selectorBits + j.val, by omega⟩
  have bit_read (e : Incident v) (j : Fin (D.payload e.val)) :
      mem ((S.layout v).entry.admission.header e + S.copies * S.selectorBits + j.val) =
        ((D.fields publicBits guess e).bits j).toNat := by
    have hj := j.isLt
    simpa only [Sizes.layout, Descriptor.fields, Nat.add_assoc] using
      himg.source e ⟨S.copies * S.selectorBits + j.val, by omega⟩
  have tgt_read (i : Fin S.copies) (j : Fin (targetWidth target v)) :
      mem ((S.layout v).entry.targetBits + i.val * targetWidth target v + j.val) =
        (output i j).toNat := by
    let j' := Fin.cast hout.symm j
    have hi := Nat.mul_le_mul_right S.targetBits i.isLt
    have hj := j'.isLt
    rw [Nat.succ_mul] at hi
    have hr := himg.target ⟨i.val * S.targetBits + j'.val, by omega⟩
    have he : S.target + (i.val * S.targetBits + j'.val) =
        (S.layout v).entry.targetBits + i.val * targetWidth target v + j.val := by
      change S.target + (i.val * S.targetBits + j.val) = _
      rw [hout, Sizes.layout, Nat.add_assoc]
    exact he ▸ hr
  obtain ⟨y, hy, _, hVerdict, hExact⟩ := NativeRawLocalJob.exec v (S.layout v)
    width target D.payload shape valid (D.fields publicBits guess) output mem index himg.widths
    header_read bit_read himg.constants.1 (hout ▸ himg.constants.2) tgt_read himg.scalars
  have hLen : ws.length = S.inputWords := words_length D publicBits guess shape index hShape
  have hInput : 377 ≤ ws.length := by rw [hLen, Sizes.inputWords_eq]; omega
  have hEnd : Fits w (ws.length + 1) := by
    apply hEndpoint.of_le
    rw [hLen, Sizes.inputWords, Sizes.endpoint]
    have hl := hInput
    rw [hLen, Sizes.inputWords] at hl
    omega
  let x := NativeRawLocalJob.initial (S.layout v) S.selectors S.copies S.selectorBits
    shape.bits S.scalars D.payload mem
  have hRegisters (i : Fin 377) : x.regs i = ws.getD i.val 0 := by
    simpa only [x, hShape] using (args_read D publicBits guess shape index mem i).symm
  have hx : x.mem = mem := NativeRawLocalJob.initial_mem _ _ _ _ _ _ _ _
  obtain ⟨t, ht, hex⟩ := NativeRawLocalJob.processor_exec ws x y hFits hInput hEnd hRegisters hx hy
  refine ⟨y.regs NativeRawLocalJob.verdict, t, hVerdict, ?_, hex, ?_⟩
  · rw [hShape, S.processor_ticks] at ht
    exact ht
  · rw [hExact]
    simp only [Sizes.layout, himg.claim, output]

/-- The encoded physical word image costs at most one framed word per allocated cell. -/
theorem encodedWords_length {w : ℕ} (D : Descriptor S v outside hidden)
    (publicBits : BitString outside)
    (guess : BitString hidden) {width : Fin S.selectors → Supply → ℕ} {target : Demand → ℕ}
    (shape : NativeScalar.Shape width target) (index : EntryIndex width target ≃ Fin S.scalars)
    (hShape : shape.bits = S.baseBits)
    (hFits : InputFits w (words D publicBits guess shape index)) :
    (encList encNat (words D publicBits guess shape index)).length ≤
      S.inputWords * (2 * w + 1) := by
  rw [← words_length D publicBits guess shape index hShape]
  exact length_encList_le_of_inputFits hFits

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

end
