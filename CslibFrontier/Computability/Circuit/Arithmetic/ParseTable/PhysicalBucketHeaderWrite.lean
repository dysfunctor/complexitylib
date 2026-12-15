/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketArgumentWrite
public import CslibFrontier.Computability.WordRAM.Trace.NativeRequestHeaderFields
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketJobRequest
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
import CslibFrontier.Computability.WordRAM.ExactLog

/-! # Write the assembled history-request header on the issuer's physical tape -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Turing.MultiTapeTM Chronological.Fetch Jobs LiteralSlices
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput
open Cslib.Circuits.Arithmetic.ParseTable NativeBoundary RecordWords.NativeLinked

/-- The nine canonical cut records for this literal window and hidden supply layout. -/
noncomputable def historyRequestCuts {h low r k w hidden : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ) :
    Fin 9 → RawCut :=
  let refs := historyPacketRefs (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := literalWords * w) cuts
  NativeWeightedBucket.cut refs

/-- The typed descriptor body does not include either public numeric prefix or
the large clipped literal values. -/
noncomputable def historyRequestBody {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (literalWords : ℕ) : List Bool :=
  let fixed := List.ofFn (BucketLiterals.fixedWord w start)
  RawFrame.encoding
    ⟨List.ofFn head, historyRequestCuts cuts literalWords, 0, ProgramTape.words p, fixed⟩

/-- The raw frame encoding is the delimited product of its fields, in order. -/
private theorem rawFrame_encoding_apply (f : RawFrame) :
    RawFrame.encoding f =
      Cslib.Encoding.delimit (Cslib.Encoding.encList encNat f.head) ++
      (Cslib.Encoding.delimit (encPi RawCut.encoding f.cuts) ++
      (Cslib.Encoding.delimit (encNat f.scratch) ++
      (Cslib.Encoding.delimit (Cslib.Encoding.encList encNat f.claim) ++ f.exterior))) := by
  rfl

/-- The body uses four product fields followed by the fixed start row.
Its head and program fields are each exactly one native wrapped word list. -/
theorem historyRequestBody_eq_fields {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ) :
    historyRequestBody head start p cuts literalWords =
      Cslib.Encoding.delimit (Cslib.Encoding.encList encNat (List.ofFn head)) ++
      Cslib.Encoding.delimit (encPi RawCut.encoding (historyRequestCuts cuts literalWords)) ++
      Cslib.Encoding.delimit (encNat 0) ++
      Cslib.Encoding.delimit (Cslib.Encoding.encList encNat (ProgramTape.words p)) ++
      List.ofFn (BucketLiterals.fixedWord w start) := by
  simp only [historyRequestBody, rawFrame_encoding_apply, List.append_assoc]

/-- The formatted body and numeric fields produce the exact header expected by the issuer. -/
theorem historyRequestHeader_eq_body {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (privateWidth privateTicks literalWords : ℕ) :
    historyRequestHeader head start p cuts privateWidth privateTicks literalWords =
      RequestHeaderTape.header privateWidth privateTicks
        (historyRequestBody head start p cuts literalWords) := by
  simp only [historyRequestHeader, historyRequestBody, historyRequestCuts, requestHeader,
    RequestHeaderTape.header, RequestHeaderTape.numericHeader, List.append_assoc]

/-- The native caller writes each cell of the actual header used by
`issue_history_at_lane`. Only the already serialized, untagged descriptor body
is read from the public scratch. The input below the header remains intact. -/
theorem write_history_header {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (privateWidth privateTicks literalWords src target : ℕ) (mem : ℕ → ℕ)
    (hWidth : Fits w privateWidth) (hTicks : Fits w privateTicks) :
    let body := historyRequestBody head start p cuts literalWords
    let header := historyRequestHeader head start p cuts privateWidth privateTicks literalWords
    (∀ j : Fin body.length, mem (src + j.val) = body[j.val].toNat) →
    src + body.length ≤ target → Fits w (target + header.length) →
    ∃ y, Exec w RequestHeaderTape.code
        (RequestHeaderTape.initial mem target privateWidth privateTicks src body.length) y
        (8 * (privateWidth + privateTicks.bits.length) + 9 * body.length + 12) ∧
      (∀ j : Fin header.length, y.mem (target + j.val) = header[j.val].toNat) ∧
      y.regs RequestHeaderTape.endReg = target + header.length ∧
      ∀ j < target, y.mem j = mem j := by
  intro body header hInput hSep hEnd
  have he : header = RequestHeaderTape.header privateWidth privateTicks body :=
    historyRequestHeader_eq_body head start p cuts privateWidth privateTicks literalWords
  obtain ⟨y, hRun, hm, hy⟩ := RequestHeaderTape.code_exec mem target privateWidth privateTicks
    src body hWidth hTicks hInput hSep (he ▸ hEnd)
  rw [← he] at hm hy
  exact ⟨y, hRun, fun j => congrFun hm (target + j.val) |>.trans
    (RequestHeaderTape.writeBits_read mem target header j), hy, fun j hj =>
    (congrFun hm j).trans (RequestHeaderTape.writeBits_before mem target header hj)⟩

private theorem prepared_header_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {initRegs v d a H L w reserved : ℕ} {D : Stored initRegs v} {param : ι ≃ Fin d}
    {source target : CartierRow.Index ι (Fin a) H} {monomial : ι → Fin (L + 1)}
    {P : DescriptionCopy.Append.Layout} {old mem : ℕ → ℕ}
    (ready : Prepared D param target source monomial P old mem)
    (valid : P.Valid w reserved) {base : ℕ} (hSep : P.output + P.activeWords ≤ base)
    (hBox : (entrySources P).Spans d 0 base) (header : List Bool) :
    Prepared D param target source monomial P
      (RequestHeaderTape.writeBits old base header)
      (RequestHeaderTape.writeBits mem base header) := by
  have hd : P.descriptionWords ≤ P.activeWords := Nat.le_add_right ..
  have hf : P.fixedWords ≤ P.descriptionWords := Nat.le_add_right ..
  have hActive : P.activeWords = P.descriptionWords + P.exponentWords := rfl
  have hi : P.descriptionWords = P.fixedWords + P.indexWords := rfl
  have below (m : ℕ → ℕ) (j : ℕ) (hj : j < base) :
      RequestHeaderTape.writeBits m base header j = m j :=
    RequestHeaderTape.writeBits_before m base header hj
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, hBox.frame (fun j _ hj => below mem j hj) ready.entry⟩
  · intro j hj
    rw [below mem _ (by omega), below old _ (by have := valid.fixedBefore; omega)]
    exact ready.image.fixedRead j hj
  · intro j hj
    change RequestHeaderTape.writeBits mem base header (P.output + P.fixedWords + j) = _
    rw [below mem _ (by omega), below old _ (by have := valid.indexBefore; omega)]
    exact ready.image.indexRead j hj
  · intro j hj
    change RequestHeaderTape.writeBits mem base header (P.output + P.descriptionWords + j) = _
    rw [below mem _ (by omega), below old _ (by have := valid.exponentBefore; omega)]
    exact ready.image.exponentRead j hj
  · intro j hj
    by_cases he : base ≤ j ∧ j < base + header.length
    · let i : Fin header.length := ⟨j - base, by omega⟩
      have hAddr : j = base + i.val := by dsimp [i]; omega
      rw [hAddr, RequestHeaderTape.writeBits_read, RequestHeaderTape.writeBits_read]
    · have ho : ¬ (Block.mk base header.length).Owns j := by
        simp only [Block.Owns]
        omega
      unfold RequestHeaderTape.writeBits
      rw [writeWords_of_not_owns ho, writeWords_of_not_owns ho, ready.image.outside _ hj]
  · intro j
    by_cases hj : j < P.descriptionWords
    · rw [descriptionView, ite_eq_left hj, below mem _ (by omega)]
      simpa only [descriptionView, ite_eq_left hj] using ready.description j
    · simpa only [descriptionView, ite_eq_right hj] using ready.description j
  · intro j
    by_cases hj : j < P.activeWords
    · rw [compressorView, ite_eq_left hj, below mem _ (by omega)]
      simpa only [compressorView, ite_eq_left hj] using ready.compressor j
    · simpa only [compressorView, ite_eq_right hj] using ready.compressor j

private theorem writeBits_fits {w base : ℕ} {mem : ℕ → ℕ}
    (hMem : ∀ j, Fits w (mem j)) (bits : List Bool) (hw : Fits w 1) (j : ℕ) :
    Fits w (RequestHeaderTape.writeBits mem base bits j) := by
  by_cases he : base ≤ j ∧ j < base + bits.length
  · let i : Fin bits.length := ⟨j - base, by omega⟩
    have hAddr : j = base + i.val := by dsimp [i]; omega
    rw [hAddr, RequestHeaderTape.writeBits_read]
    exact hw.of_le (Bool.toNat_le _)
  · have ho : ¬ (Block.mk base bits.length).Owns j := by
      simp only [Block.Owns]
      omega
    unfold RequestHeaderTape.writeBits
    rw [writeWords_of_not_owns ho]
    exact hMem j

private def headerLanePrefix {regs : ℕ} (headerBank : Fin 8 ↪ Fin regs)
    (laneBank : Fin 12 ↪ Fin regs) : Code .exact regs :=
  .seq (RequestHeaderTape.code.rename headerBank)
    (.op (.exactBin .sub (laneBank 1) (headerBank RequestHeaderTape.endReg) (laneBank 0)))

/-- A placed history-issue block first writes the header, hands the measured size to
the lane issuer, and then emits the request through the actual job instructions. -/
def headerLaneCode {regs : ℕ} (headerBank : Fin 8 ↪ Fin regs)
    (laneBank : Fin 12 ↪ Fin regs) (pc ret : ℕ) : List (Jobs.Instruction .exact regs) :=
  ((headerLanePrefix headerBank laneBank).assemble pc).map Jobs.Instruction.native ++
    LiteralPacket.lanePacketCode laneBank (pc + (headerLanePrefix headerBank laneBank).size) ret

/-- One placed block consumes the numeric private bounds and compact descriptor body,
writes the complete framed header and clipping arguments, and issues the exact history
job on the copied description. The caller's lane size register is overwritten from
the actual header endpoint. Registers outside the two banks remain intact. -/
theorem issue_history_from_body {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h low r k w hidden initRegs v d a H L regs pc ret reserved : ℕ}
    (D : Stored initRegs v) (param : ι ≃ Fin d)
    (source target : CartierRow.Index ι (Fin a) H)
    (monomial : ι → Fin (L + 1)) (P : DescriptionCopy.Append.Layout)
    (old mem : ℕ → ℕ) (ready : Prepared D param target source monomial P old mem)
    (valid : P.Valid w reserved)
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (privateWidth privateTicks bodyBase metadataBase t : ℕ) (lane : Fin (2 ^ h))
    (prog : List (Jobs.Instruction .exact regs))
    (headerBank : Fin 8 ↪ Fin regs) (laneBank : Fin 12 ↪ Fin regs) (x : Data regs)
    (hBanks : ∀ i j, headerBank i ≠ laneBank j)
    (hPlaced : Cslib.Program.Contains prog pc (headerLaneCode headerBank laneBank pc ret))
    (hMem : ∀ j, Fits w (mem j)) (hLen : P.activeWords ≤ 2 ^ w)
    (hGrid : Fits w (2 ^ (h + low))) (hCover : P.activeWords + t ≤ 2 ^ (h + low))
    (hSeparate : P.output + P.activeWords ≤ metadataBase)
    (hSpans : (entrySources P).Spans d 0 metadataBase)
    (hWidth : Fits w privateWidth) (hTicks : Fits w privateTicks) (unusedLen : ℕ) :
    let size := 2 ^ low
    let base := lane.val * size
    let pad := 2 ^ (h + low) - (P.activeWords + t)
    let args : LiteralPacket.Args := ⟨P.activeWords, w, base, size, pad, P.output⟩
    let first := cut pad P.activeWords base
    let count := count pad P.activeWords base size
    let words := fun a => (compressorWords D param source monomial)[a]?.getD 0
    let fit := fun z => by
      change Fits w ((compressorWords D param source monomial)[z]?.getD 0)
      rw [← ready.compressor]
      unfold compressorView
      split
      · exact hMem _
      · exact fits_zero w
    let slice := ((literalAdvice P.activeWords hLen words fit).drop first).take count
    let body := historyRequestBody head start p cuts count
    let header := historyRequestHeader head start p cuts privateWidth privateTicks count
    let job := publicRequest privateWidth privateTicks
      (historyRawFrame h low head start slice p cuts)
    (∀ j : Fin body.length, mem (bodyBase + j.val) = body[j.val].toNat) →
    bodyBase + body.length ≤ metadataBase → Fits w (metadataBase + header.length + 5) →
    x.comap headerBank = RequestHeaderTape.initial mem metadataBase privateWidth privateTicks
      bodyBase body.length →
    x.comap laneBank = LiteralPacket.laneInput mem metadataBase unusedLen
      P.activeWords w lane.val low h P.output t →
    ∃ y ticks, ticks ≤ 8 * (privateWidth + privateTicks.bits.length) + 9 * body.length +
        14 * header.length + (7 * w + 8) * count + 77 ∧
      Emission w prog ⟨pc, x⟩ ⟨ret, y⟩ ticks (Jobs.encode [job]) ∧
      y.mem = writeWords (RequestHeaderTape.writeBits mem metadataBase header)
        (metadataBase + header.length) args.image ∧
      TorusEntryInput.Boxed (entrySources P) param source target (fun a => (monomial a).val)
        y.mem ∧
      (∀ j, (∀ i, headerBank i ≠ j) → (∀ i, laneBank i ≠ j) → y.regs j = x.regs j) := by
  intro size base pad args first count words fit slice body header job
    hBody hBodySep hEnd hStart hLane
  let mid := pc + (headerLanePrefix headerBank laneBank).size
  let out := RequestHeaderTape.writeBits mem metadataBase header
  have hEnd' : Fits w (metadataBase + header.length) := hEnd.of_le (Nat.le_add_right ..)
  have he : header = RequestHeaderTape.header privateWidth privateTicks body :=
    historyRequestHeader_eq_body head start p cuts privateWidth privateTicks count
  obtain ⟨b, hb, hm, hp⟩ := RequestHeaderTape.code_exec mem metadataBase privateWidth
    privateTicks bodyBase body hWidth hTicks hBody hBodySep (he ▸ hEnd')
  rw [← he] at hm hp
  let c := b.extend headerBank x
  let y := c.set (laneBank 1) header.length
  have hPtr : c.regs (headerBank RequestHeaderTape.endReg) = metadataBase + header.length :=
    (Data.extend_regs_of_eq headerBank.injective b x _ _ rfl).trans hp
  have hReg (j : Fin 12) : c.regs (laneBank j) = x.regs (laneBank j) :=
    Data.extend_regs_of_forall_ne b x _ (fun i => hBanks i j)
  have hBase : c.regs (laneBank 0) = metadataBase :=
    (hReg 0).trans (congrArg (fun st : Data 12 => st.regs 0) hLane)
  have hUsed : Fits w header.length := hEnd'.of_le (Nat.le_add_left ..)
  have hSub : Exec w (.op (.exactBin .sub (laneBank 1) (headerBank RequestHeaderTape.endReg)
      (laneBank 0))) c y 1 := by
    apply ExactLog.exec_exactBin _ hUsed
    rw [hPtr, hBase]
    simp only [BinOp.evalExact, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  have placePrefix := hPlaced.append_left
  have placeLane :
      Cslib.Program.Contains prog mid (LiteralPacket.lanePacketCode laneBank mid ret) := by
    simpa only [List.length_map, Code.length_assemble, mid] using hPlaced.append_right
  have hPrefix : Emission w prog ⟨pc, x⟩ ⟨mid, y⟩
      (8 * (privateWidth + privateTicks.bits.length) + 9 * body.length + 12 + 1) [] :=
    Emission.assemble (((hStart.symm ▸ hb).rename headerBank.injective).seq hSub) placePrefix
  have hY : y.comap laneBank = LiteralPacket.laneInput out metadataBase header.length
      P.activeWords w lane.val low h P.output t := by
    rw [show y = c.set (laneBank 1) header.length from rfl, Data.comap_set laneBank.injective]
    apply Data.ext
    · funext j
      change Function.update (fun i => c.regs (laneBank i)) 1 header.length j = _
      have hRegs : (fun i => c.regs (laneBank i)) =
          (LiteralPacket.laneInput mem metadataBase unusedLen P.activeWords w lane.val
            low h P.output t).regs := by
        funext i
        exact (hReg i).trans (congrArg (fun st : Data 12 => st.regs i) hLane)
      rw [hRegs]
      fin_cases j <;> rfl
    · exact hm
  have hReady : Prepared D param target source monomial P
      (RequestHeaderTape.writeBits old metadataBase header) out :=
    prepared_header_frame ready valid hSeparate hSpans header
  have hOut : ∀ j, Fits w (out j) :=
    writeBits_fits hMem header (hGrid.of_le (Nat.succ_le_of_lt (Nat.two_pow_pos (h + low))))
  obtain ⟨z, ticks, hTime, hIssue, hWrite, hBox, hRegs⟩ :=
    issue_history_at_lane D param source target monomial P _ out hReady head start p cuts
      privateWidth privateTicks metadataBase t lane prog laneBank y placeLane hOut hLen hGrid hCover
      (hEnd'.of_le (by omega)) hSeparate hSpans
      (fun j => RequestHeaderTape.writeBits_read mem metadataBase header j) hEnd hY
  refine ⟨z, 8 * (privateWidth + privateTicks.bits.length) + 9 * body.length + 12 + 1 + ticks,
    ?_, ?_, hWrite, hBox, ?_⟩
  · change ticks ≤ 14 * header.length + (7 * w + 8) * count + 64 at hTime
    omega
  · simpa only [List.nil_append] using hPrefix.seq hIssue
  · intro j hHead hTail
    have hy : y.regs j = c.regs j := Function.update_of_ne (Ne.symm (hTail 1)) ..
    exact (hRegs j hTail).trans (hy.trans (Data.extend_regs_of_forall_ne b x j hHead))

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
