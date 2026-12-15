/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHeaderWrite
import CslibFrontier.Computability.WordRAM.ExactLog
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHeaderWrite
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifSlice

/-! # Materialize the nine native history cut records from the live public dimensions -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Jobs Turing.MultiTapeTM
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

/-- The four scalar columns of the nine cut records in their serialization order. -/
noncomputable def historyCutWord {h low r k w hidden : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ)
    (j : Fin 36) : ℕ :=
  let c := historyRequestCuts cuts literalWords ⟨j.val / 4, by omega⟩
  (![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) ⟨j.val % 4, by omega⟩

/-- Every raw cut scalar fits once the two referenced tape extents fit. -/
theorem historyCutWord_fits {h low r k w hidden W : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ)
    (hOne : Fits W 1)
    (hExtent : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden)) (j : Fin 36) :
    Fits W (historyCutWord cuts literalWords j) := by
  let i : Fin 9 := ⟨j.val / 4, by omega⟩
  let refs := historyPacketRefs (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := literalWords * w) cuts
  let c := historyRequestCuts cuts literalWords i
  have hc := cut_endpoint refs i
  change c.start + c.length + c.padding ≤ _ at hc
  have fit (t : Fin 4) :
      Fits W ((![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) t) := by
    fin_cases t
    · exact hOne.of_le (Bool.toNat_le _)
    · exact hExtent.of_le (by change c.start ≤ _; omega)
    · exact hExtent.of_le (by change c.length ≤ _; omega)
    · exact hExtent.of_le (by change c.padding ≤ _; omega)
  exact fit ⟨j.val % 4, by omega⟩

private abbrev cursor : Fin 11 := 0
private abbrev one : Fin 11 := 1
private abbrev clipped : Fin 11 := 5
private abbrev width : Fin 11 := 6

private def cutFields : Fin 36 → Fin 11 :=
  ![1, 7, 3, 2, 1, 8, 3, 2, 1, 9, 3, 2, 1, 10, 3, 2,
    2, 2, 4, 2, 2, 4, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

/-- The register inputs name the four actual history starts and the public field extents. -/
@[expose] def cutTapeInput {h low r k w hidden : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords base : ℕ)
    (mem : ℕ → ℕ) : Data 11 :=
  ⟨![base, 1, 0, inputPortSize h low r k w, (r + 2) * k + (w + 1), literalWords, w,
    (cuts 0).start, (cuts 1).start, (cuts 2).start, (cuts 3).start], mem⟩

/-- Compute the clipped bit length, then store the nine records at consecutive addresses. -/
def cutTapeCode : Code .exact 11 :=
  .seq (.op (.exactBin .mul clipped clipped width))
    (LiteralPacket.writeFields cursor one 35 cutFields)

-- Reduce the fixed 36-slot field vector and its cursor lookup.
private theorem cutFields_read {h low r k w hidden : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords base : ℕ)
    (mem : ℕ → ℕ) (j : Fin 36) :
    ((cutTapeInput cuts literalWords base mem).set clipped (literalWords * w)).regs
      (cutFields j) = historyCutWord cuts literalWords j := by
  fin_cases j <;> rfl

/-- The finite cut tape uses 72 native instructions. Its entries are exactly the
selectors, starts, lengths and padding of the actual typed request. -/
theorem cutTapeCode_exec {h low r k w hidden W : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords base : ℕ)
    (mem : ℕ → ℕ) (hClip : Fits W (literalWords * w)) (hEnd : Fits W (base + 35)) :
    ∃ y, Exec W cutTapeCode (cutTapeInput cuts literalWords base mem) y 72 ∧
      y.mem = writeWords mem base (historyCutWord cuts literalWords) := by
  let x := cutTapeInput cuts literalWords base mem
  let z := x.set clipped (literalWords * w)
  have hz : Exec W (.op (.exactBin .mul clipped clipped width)) x z 1 :=
    ExactLog.exec_exactBin rfl hClip
  have hCursor : z.regs cursor = base := rfl
  have hOne : z.regs one = 1 := rfl
  have hNe : ∀ i, cutFields i ≠ cursor := by decide
  obtain ⟨y, hy, hm, _⟩ := LiteralPacket.writeFields_exec cursor one (by decide) 35 cutFields
    z base hCursor hOne hEnd hNe
  refine ⟨y, hz.seq hy, ?_⟩
  have hFields : (fun i => z.regs (cutFields i)) = historyCutWord cuts literalWords :=
    funext (cutFields_read cuts literalWords base mem)
  rw [hm, hFields]
  rfl

private def cutSlot (i : Fin 9) (j : Fin 4) : Fin 36 :=
  ⟨4 * i.val + j.val, by omega⟩

private theorem cutSlot_read {h low r k w hidden : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ)
    (i : Fin 9) (j : Fin 4) :
    let c := historyRequestCuts cuts literalWords i
    historyCutWord cuts literalWords (cutSlot i j) =
      (![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) j := by
  intro c
  have hDiv : (cutSlot i j).val / 4 = i.val := by dsimp [cutSlot]; omega
  have hMod : (cutSlot i j).val % 4 = j.val := by dsimp [cutSlot]; omega
  have hi : (⟨(cutSlot i j).val / 4, by omega⟩ : Fin 9) = i := Fin.ext hDiv
  have hj : (⟨(cutSlot i j).val % 4, by omega⟩ : Fin 4) = j := Fin.ext hMod
  unfold historyCutWord
  rw [hi, hj]

/-- A raw cut's mathematical embedding is the exact bit sequence emitted by the native reader. -/
theorem cutRecordBits_eq_encoding (c : RawCut) :
    RequestHeaderTape.cutRecordBits c.hidden c.start c.length c.padding = RawCut.encoding c := by
  cases c
  simp only [RequestHeaderTape.cutRecordBits, RawCut.encoding, Function.Embedding.trans_apply,
    encProd_apply, encBool_apply, List.append_assoc]
  rfl

/-- The native reader obtains one exact original cut encoding from the four cells
written by `cutTapeCode_exec`. The serialized output is above the raw table. -/
theorem serialize_history_cut {h low r k w hidden W : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords base target : ℕ)
    (mem : ℕ → ℕ) (i : Fin 9) (hOne : Fits W 1)
    (hExtent : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden))
    (hRead : ∀ j : Fin 36, mem (base + j.val) = historyCutWord cuts literalWords j)
    (hSep : base + 36 ≤ target) :
    let c := historyRequestCuts cuts literalWords i
    let bits := RawCut.encoding c
    Fits W (target + bits.length) →
    ∃ y, Exec W RequestHeaderTape.cutRecordCode
        (RequestHeaderTape.cutRecordInput mem target (base + 4 * i.val)) y
        (8 * (c.start.bits.length + c.length.bits.length) + 6 * c.padding.bits.length + 24) ∧
      y.mem = RequestHeaderTape.writeBits mem target bits ∧
      y.regs RequestHeaderTape.endReg = target + bits.length := by
  intro c bits hEnd
  have hCells (j : Fin 4) : mem (base + 4 * i.val + j.val) =
      (![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) j := by
    exact (congrArg mem (Nat.add_assoc base ..)).trans
      ((hRead (cutSlot i j)).trans (cutSlot_read cuts literalWords i j))
  have hFit (j : Fin 4) :
      Fits W ((![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) j) := by
    rw [← cutSlot_read cuts literalWords i j]
    exact historyCutWord_fits cuts literalWords hOne hExtent _
  have hBase : base + 4 * i.val + 4 ≤ target := by omega
  have he : RequestHeaderTape.cutRecordBits c.hidden c.start c.length c.padding = bits :=
    cutRecordBits_eq_encoding c
  have run := RequestHeaderTape.cutRecordCode_exec mem target (base + 4 * i.val)
    c.hidden c.start c.length c.padding (hCells 0) (hCells 1) (hCells 2) (hCells 3)
    (hFit 1) (hFit 2) (hFit 3) hBase (he.symm ▸ hEnd)
  rwa [he] at run

/-- Read one cut and write its delimited element on the compact descriptor's cut list. -/
def wrappedHistoryCutCode {regs : ℕ} (record wrap : Fin 8 ↪ Fin regs) : Code .exact regs :=
  RequestHeaderTape.wrapWrittenCode RequestHeaderTape.cutRecordCode record wrap

/-- Produce the exact list element from the original raw cut tape. The wrapping
pass derives its length from the endpoint of the native record serializer. -/
theorem write_history_cut_field {h low r k w hidden W regs : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ)
    (base scratch target spare : ℕ) (x : Data regs) (i : Fin 9)
    (record wrap : Fin 8 ↪ Fin regs) (disjoint : ∀ u v, record u ≠ wrap v)
    (hOne : Fits W 1)
    (hExtent : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden))
    (hRead : ∀ j : Fin 36, x.mem (base + j.val) = historyCutWord cuts literalWords j)
    (hRow : base + 36 ≤ scratch)
    (hRecord : x.comap record = RequestHeaderTape.cutRecordInput x.mem scratch (base + 4 * i.val))
    (hWrap : x.comap wrap = RequestHeaderTape.initial x.mem target spare 0 scratch 0) :
    let c := historyRequestCuts cuts literalWords i
    let bits := RawCut.encoding c
    let field := Cslib.Encoding.delimit bits
    scratch + bits.length ≤ target → Fits W (target + field.length) →
    ∃ y, Exec W (wrappedHistoryCutCode record wrap) x y
        (8 * (c.start.bits.length + c.length.bits.length) + 6 * c.padding.bits.length + 24 +
          1 + (9 * bits.length + 4)) ∧
      y.mem = RequestHeaderTape.writeBits (RequestHeaderTape.writeBits x.mem scratch bits)
        target field ∧
      y.regs (wrap RequestHeaderTape.endReg) = target + field.length ∧
      ∀ j, (∀ u, record u ≠ j) → (∀ v, wrap v ≠ j) → y.regs j = x.regs j := by
  intro c bits field hSep hEnd
  have hScratch : Fits W (scratch + bits.length) := hEnd.of_le (by omega)
  obtain ⟨a, ha, hm, hp⟩ :=
    serialize_history_cut cuts literalWords base scratch x.mem i hOne hExtent hRead hRow hScratch
  exact RequestHeaderTape.wrapWrittenCode_exec RequestHeaderTape.cutRecordCode
    record wrap disjoint x scratch target spare bits hSep hEnd hWrap
    ⟨a, hRecord.symm ▸ ha, hm, hp⟩

/-- One cut's raw scratch and its list element charge are bounded using the exact
source tape extents. These bounds permit all nine cuts to share the scratch. -/
theorem history_cut_field_bounds {h low r k w hidden W : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ) (i : Fin 9)
    (hOne : Fits W 1)
    (hExtent : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden)) :
    let c := historyRequestCuts cuts literalWords i
    let raw := (RawCut.encoding c).length
    raw ≤ 5 * W + 5 ∧
      8 * (c.start.bits.length + c.length.bits.length) + 6 * c.padding.bits.length + 24 +
        1 + (9 * raw + 4) ≤ 67 * W + 74 := by
  intro c raw
  have hf (j : Fin 4) :
      Fits W ((![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) j) := by
    rw [← cutSlot_read cuts literalWords i j]
    exact historyCutWord_fits cuts literalWords hOne hExtent _
  have hS : Fits W c.start := hf 1
  have hL : Fits W c.length := hf 2
  have hP : Fits W c.padding := hf 3
  have hLen : raw ≤ 5 * W + 5 := RawCut.encoding_length c hS hL hP
  have hTicks := RequestHeaderTape.cutRecordTicks_le hS hL hP
  exact ⟨hLen, by omega⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
