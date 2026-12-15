/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketJobRequest
public import CslibFrontier.Computability.WordRAM.Trace.JobPacketLane
import all CslibFrontier.Computability.WordRAM.Trace.JobPacketLane
import CslibFrontier.Computability.WordRAM.RegisterFrame
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketJobRequest
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor

/-! # Issue a physical bucket after writing its native clipping fields -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Cslib.Circuits.Arithmetic.ParseTable
open NativeBoundary RecordWords.NativeLinked
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput
open Jobs WordEmitter LiteralSlices Chronological.Fetch Turing.MultiTapeTM

/-- The clipped request receives its six scalar fields from the public registers.
The same program writes the fields, initializes the packet reader, and issues the exact
history request. The literal source and the boxed Cartier input stay below the writes. -/
theorem issue_history_with_args {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h low r k w hidden initRegs v d a H L regs pc ret : ℕ}
    (D : Stored initRegs v) (param : ι ≃ Fin d)
    (source target : CartierRow.Index ι (Fin a) H)
    (monomial : ι → Fin (L + 1)) (P : DescriptionCopy.Append.Layout)
    (old mem : ℕ → ℕ) (ready : Prepared D param target source monomial P old mem)
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (privateWidth privateTicks metadataBase base size pad : ℕ)
    (prog : List (Jobs.Instruction .exact regs)) (bank : Fin 10 ↪ Fin regs) (x : Data regs)
    (hPlaced : Cslib.Program.Contains prog pc (LiteralPacket.codeWithArgs bank pc ret))
    (hMem : ∀ j, Fits w (mem j)) (hLen : P.activeWords ≤ 2 ^ w)
    (hBase : Fits w (base + size)) (hSource : Fits w (P.output + P.activeWords))
    (hSeparate : P.output + P.activeWords ≤ metadataBase)
    (hSpans : (entrySources P).Spans d 0 metadataBase) :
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
    let frame := historyRawFrame h low head start slice p cuts
    let header := historyRequestHeader head start p cuts privateWidth privateTicks count
    let job := publicRequest privateWidth privateTicks frame
    (∀ j : Fin header.length, mem (metadataBase + j.val) = header[j.val].toNat) →
    Fits w (metadataBase + header.length + 5) →
    x.comap bank = LiteralPacket.argumentInput mem metadataBase header.length args →
    ∃ y ticks, ticks ≤ 14 * header.length + (7 * w + 8) * count + 55 ∧
      Emission w prog ⟨pc, x⟩ ⟨ret, y⟩ ticks (Jobs.encode [job]) ∧
      y.mem = writeWords mem (metadataBase + header.length) args.image ∧
      TorusEntryInput.Boxed (entrySources P) param source target (fun a => (monomial a).val)
        y.mem ∧ (∀ j, (∀ i, bank i ≠ j) → y.regs j = x.regs j) := by
  intro args first count words fit slice frame header job hMeta hFit hInput
  have hRead (j : ℕ) (hj : j < P.activeWords) : mem (P.output + j) = words j := by
    change _ = (compressorWords D param source monomial)[j]?.getD 0
    rw [← ready.compressor, compressorView, ite_eq_left hj]
  have hLiteralEnd : first + count ≤ P.activeWords := end_le ..
  have hLength : slice.length = count := by
    simp only [slice, List.length_take, List.length_drop, literalAdvice, List.length_ofFn]
    omega
  have hHeader : requestHeader privateWidth privateTicks frame
      (List.ofFn (BucketLiterals.fixedWord w start)) = header := by
    dsimp only [frame, header]
    rw [historyRequestHeader_eq, hLength]
  have hJob : job = header ++ tagBits (payload mem (P.output + first) w count) ++ [false] := by
    rw [← hHeader]
    exact history_request_from_literals (base := base) (size := size) (pad := pad)
      head start p cuts privateWidth privateTicks hLen words mem fit hRead
  have hSep : args.source + args.length ≤ metadataBase + header.length := by
    change P.output + P.activeWords ≤ metadataBase + header.length
    omega
  obtain ⟨y, ticks, hTime, hEmit, hWrite, hRegs⟩ :=
    LiteralPacket.emit_packet_with_args prog bank x mem header args hPlaced hInput hMeta hFit
      hBase hSource rfl hSep (fun j _ => hMem (P.output + j))
  have hKeep (j : ℕ) (_ : 0 ≤ j) (hj : j < metadataBase) : y.mem j = mem j := by
    rw [hWrite]
    apply writeWords_of_not_owns
    intro hp
    have hAddr : metadataBase + header.length ≤ j := hp.1
    omega
  rw [← hJob] at hEmit
  exact ⟨y, ticks, hTime, hEmit, hWrite, hSpans.frame hKeep ready.entry, hRegs⟩

/-- The selected physical lane supplies the clipping geometry and dispatches one
real serialized request using a single placed block. Only the header bit tape and
the original public register input are required before this block. -/
theorem issue_history_at_lane {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h low r k w hidden initRegs v d a H L regs pc ret : ℕ}
    (D : Stored initRegs v) (param : ι ≃ Fin d)
    (source target : CartierRow.Index ι (Fin a) H)
    (monomial : ι → Fin (L + 1)) (P : DescriptionCopy.Append.Layout)
    (old mem : ℕ → ℕ) (ready : Prepared D param target source monomial P old mem)
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (privateWidth privateTicks metadataBase t : ℕ) (lane : Fin (2 ^ h))
    (prog : List (Jobs.Instruction .exact regs)) (bank : Fin 12 ↪ Fin regs) (x : Data regs)
    (hPlaced : Cslib.Program.Contains prog pc (LiteralPacket.lanePacketCode bank pc ret))
    (hMem : ∀ j, Fits w (mem j)) (hLen : P.activeWords ≤ 2 ^ w)
    (hGrid : Fits w (2 ^ (h + low))) (hCover : P.activeWords + t ≤ 2 ^ (h + low))
    (hSource : Fits w (P.output + P.activeWords))
    (hSeparate : P.output + P.activeWords ≤ metadataBase)
    (hSpans : (entrySources P).Spans d 0 metadataBase) :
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
    let frame := historyRawFrame h low head start slice p cuts
    let header := historyRequestHeader head start p cuts privateWidth privateTicks count
    let job := publicRequest privateWidth privateTicks frame
    (∀ j : Fin header.length, mem (metadataBase + j.val) = header[j.val].toNat) →
    Fits w (metadataBase + header.length + 5) →
    x.comap bank = LiteralPacket.laneInput mem metadataBase header.length
      P.activeWords w lane.val low h P.output t →
    ∃ y ticks, ticks ≤ 14 * header.length + (7 * w + 8) * count + 64 ∧
      Emission w prog ⟨pc, x⟩ ⟨ret, y⟩ ticks (Jobs.encode [job]) ∧
      y.mem = writeWords mem (metadataBase + header.length) args.image ∧
      TorusEntryInput.Boxed (entrySources P) param source target (fun a => (monomial a).val)
        y.mem ∧ (∀ j, (∀ i, bank i ≠ j) → y.regs j = x.regs j) := by
  intro size base pad args first count words fit slice frame header job hMeta hFit hStart
  let stage := pc + LiteralPacket.laneCode.size
  let packetBank := LiteralPacket.argumentBank.trans bank
  change Cslib.Program.Contains prog pc
    (((LiteralPacket.laneCode.rename bank).assemble pc).map Jobs.Instruction.native ++
      LiteralPacket.codeWithArgs packetBank stage ret) at hPlaced
  have placedPacket : Cslib.Program.Contains prog stage
      (LiteralPacket.codeWithArgs packetBank stage ret) := by
    simpa only [List.length_map, Code.length_assemble, Code.size_rename, stage]
      using hPlaced.append_right
  obtain ⟨a, ha, hBank, _, hBase⟩ := LiteralPacket.lane_exec mem
    metadataBase header.length P.activeWords lane.val low h P.output t hGrid hCover lane.isLt
  let y := a.extend bank x
  have hRun : Emission w prog ⟨pc, x⟩ ⟨stage, y⟩ 9 [] := by
    have he := Emission.assemble ((hStart.symm ▸ ha).rename bank.injective) hPlaced.append_left
    simpa only [Code.size_rename] using he
  have hInput : y.comap packetBank = LiteralPacket.argumentInput mem metadataBase header.length
      args := by
    change (y.comap bank).comap LiteralPacket.argumentBank = _
    rw [Data.comap_extend bank.injective]
    exact hBank
  obtain ⟨z, ticks, hTime, hIssue, hWrite, hBox, hRegs⟩ :=
    issue_history_with_args D param source target monomial P old mem ready head start p cuts
      privateWidth privateTicks metadataBase base size pad prog packetBank y placedPacket
      hMem hLen hBase hSource hSeparate hSpans hMeta hFit hInput
  refine ⟨z, 9 + ticks, ?_, ?_, hWrite, hBox, ?_⟩
  · change ticks ≤ 14 * header.length + (7 * w + 8) * count + 55 at hTime
    omega
  · simpa only [List.nil_append] using hRun.seq hIssue
  · intro j hj
    exact (hRegs j (fun i => hj (LiteralPacket.argumentBank i))).trans
      (Data.extend_regs_of_forall_ne a x j hj)

/-- The metadata header is linear in the physical field widths and fixed instruction
count. The cut endpoint bound uses tape lengths as numbers fitting in the metadata
word, so their contribution is logarithmic in the actual tape sizes. -/
theorem historyRequestHeader_length_le {h low r k w hidden W : ℕ}
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (privateWidth privateTicks literalWords : ℕ)
    (hHead : InputFits W (List.ofFn head)) (hProgram : InputFits W (ProgramTape.words p))
    (hTicks : Fits W privateTicks)
    (hTape : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden)) :
    (historyRequestHeader head start p cuts privateWidth privateTicks literalWords).length ≤
      2 * (privateWidth + W + ((r + 2) * k + (w + 1))) +
        2 * ((1936 + 4 * p.length) * (4 * W + 2)) + 364 * W + 406 := by
  let fixed := List.ofFn (BucketLiterals.fixedWord w start)
  let refs := historyPacketRefs (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := literalWords * w) cuts
  have hFixed : fixed.length = (r + 2) * k + (w + 1) := List.length_ofFn
  have hHeadLen : (List.ofFn head).length = 1936 := List.length_ofFn
  have hClaimLen := ProgramTape.words_length p
  change (requestHeader privateWidth privateTicks
    ⟨List.ofFn head, NativeWeightedBucket.cut refs, 0, ProgramTape.words p, fixed⟩
      fixed).length ≤ _
  -- Keep the 1936-word head and the program image opaque: unfolding them is too deep.
  generalize List.ofFn head = hd at hHead hHeadLen ⊢
  generalize ProgramTape.words p = cl at hProgram hClaimLen ⊢
  have hCuts (i : Fin 9) : Fits W (cut refs i).start ∧ Fits W (cut refs i).length ∧
      Fits W (cut refs i).padding := by
    have hEnd := cut_endpoint refs i
    exact ⟨hTape.of_le (by omega), hTape.of_le (by omega), hTape.of_le (by omega)⟩
  have hDesc := RawFrame.encoding_length ⟨hd, cut refs, 0, cl, fixed⟩ hHead hProgram
    (fits_zero W) hCuts
  have hTickLen := length_encNat_le_of_lt_two_pow hTicks
  simp only [requestHeader, List.length_append, length_delimit, encUnary_apply,
    List.length_replicate, tagBits, length_flatMap_pair, hHeadLen, hClaimLen] at hDesc ⊢
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
