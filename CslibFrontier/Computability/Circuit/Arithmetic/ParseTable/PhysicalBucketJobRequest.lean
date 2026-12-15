/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHistoryInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalLiteralIssue
public import CslibFrontier.Computability.WordRAM.Trace.JobLiteralPacket
public import CslibFrontier.Computability.WordRAM.Trace.JobEmissionRename
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativePreparedLiteralIssue
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketHistoryInput
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketDescriptor
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-! # Exact public serialization of the physical bucket request -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Turing.MultiTapeTM
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput
open Jobs WordEmitter LiteralSlices Layers Clock Chronological.Fetch
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open Cslib.Circuits.Arithmetic.ParseTable
open Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

/-- The request header includes private width, timeout, typed descriptor and fixed
public bits. The exterior literal tail is deliberately excluded from this header. -/
noncomputable def requestHeader (width ticks : ℕ) (frame : RawFrame)
    (fixed : List Bool) : List Bool :=
  Cslib.Encoding.delimit (encUnary width) ++ Cslib.Encoding.delimit (encNat ticks) ++
    tagBits (RawFrame.encoding {frame with exterior := fixed})

/-- Before its last delimiter, the actual public request is the compact header
and the streamed, tagged literal values. The candidate is a separate suffix. -/
theorem requestEncoding_eq_header (width ticks : ℕ) (frame : RawFrame)
    (fixed literals candidate : List Bool) (hExt : frame.exterior = fixed ++ literals) :
    requestEncoding (width, ticks, (frame, candidate)) =
      requestHeader width ticks frame fixed ++ tagBits literals ++ false :: candidate := by
  have hFrame : RawFrame.encoding frame =
      RawFrame.encoding {frame with exterior := fixed} ++ literals := by
    simp only [RawFrame.encoding, Function.Embedding.trans_apply, encProd_apply, encBits_apply]
    let withExterior := fun bits =>
      Cslib.Encoding.delimit (encList encNat frame.head) ++
        (Cslib.Encoding.delimit (encPi RawCut.encoding frame.cuts) ++
          (Cslib.Encoding.delimit (encNat frame.scratch) ++
            (Cslib.Encoding.delimit (encList encNat frame.claim) ++ bits)))
    change withExterior frame.exterior = withExterior fixed ++ literals
    simp only [withExterior, hExt, List.append_assoc]
  simp only [requestEncoding, framedInput, encProd_apply, requestHeader, encBits_apply, hFrame,
    delimit_eq_tagBits, tagBits, List.flatMap_append, List.append_assoc, List.cons_append,
    List.nil_append]

/-- The public job's encoding contains no guessed history bits. A private
candidate extends it to exactly the input of the checked private processor. -/
noncomputable def publicRequest (width ticks : ℕ) (frame : RawFrame) : List Bool :=
  requestEncoding (width, ticks, (frame, []))

theorem requestEncoding_eq_publicRequest (width ticks : ℕ) (frame : RawFrame)
    (candidate : List Bool) :
    requestEncoding (width, ticks, (frame, candidate)) =
      publicRequest width ticks frame ++ candidate := by
  simp only [requestEncoding, framedInput, publicRequest, encProd_apply, encBits_apply,
    List.append_assoc, List.append_nil]

/-- Serialize only the branch metadata and the fixed public start row. The current
bucket's literal count determines its clipped reference without reading its literal words. -/
noncomputable def historyRequestHeader {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (privateWidth privateTicks literalWords : ℕ) : List Bool :=
  let fixed := List.ofFn (BucketLiterals.fixedWord w start)
  let refs := historyPacketRefs (fixedSize := (r + 2) * k + (w + 1))
    (clipSize := literalWords * w) cuts
  let header : RawFrame := ⟨List.ofFn head, cut refs, 0, ProgramTape.words p, fixed⟩
  requestHeader privateWidth privateTicks header fixed

/-- The metadata serializer depends on the exact choice of references and the
size of the literal slice. The bulk literal values are only streamed by the issuer. -/
theorem historyRequestHeader_eq {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (privateWidth privateTicks : ℕ)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    requestHeader privateWidth privateTicks (historyRawFrame h low head start slice p cuts)
      (List.ofFn (BucketLiterals.fixedWord w start)) =
      historyRequestHeader head start p cuts privateWidth privateTicks slice.length := by
  simp only [historyRequestHeader, requestHeader, historyRawFrame, rawFrame]

/-- A history frame contains the original start row and the literal values in native
high-bit-first order. The references and opcode table remain in the typed header. -/
theorem historyRawFrame_exterior {h low r k w hidden : ℕ} (head : Fin 1936 → ℕ)
    (start : RowAdjacency.Row r k)
    (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) :
    (historyRawFrame h low head start slice p cuts).exterior =
      List.ofFn (BucketLiterals.fixedWord w start) ++
        (List.ofFn fun i : Fin slice.length =>
          List.ofFn (BitString.highBits w (slice[i]).2.val)).flatten := by
  simp only [historyRawFrame, rawFrame, publicTape, List.ofFn_fin_append,
    BitString.ofFn_blocksEquiv_symm]

/-- Extend the existing word-list field with this job's exponents immediately after
the original opcode records. The public literal tape and cut references are shared. -/
@[expose] def withHistoryExponents (frame : RawFrame) (exponents : List ℕ) : RawFrame :=
  { frame with claim := frame.claim ++ exponents }

/-- The empty exponent suffix recovers the original history request. -/
@[simp] theorem withHistoryExponents_nil (frame : RawFrame) :
    withHistoryExponents frame [] = frame := by
  cases frame
  simp only [withHistoryExponents, List.append_nil]

/-- The literal bit source in the actual request is the native cropped window.
Only the fixed header must be serialized into a separate public tape. -/
theorem history_request_from_literals_suffix {h low r k w hidden m src base size pad : ℕ}
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (width ticks : ℕ) (exponents : List ℕ) (hm : m ≤ 2 ^ w) (word memory : ℕ → ℕ)
    (hFit : ∀ a, Fits w (word a)) (hCopy : ∀ a < m, memory (src + a) = word a) :
    let first := cut pad m base
    let count := count pad m base size
    let advice := literalAdvice m hm word hFit
    let slice := (advice.drop first).take count
    let frame := withHistoryExponents (historyRawFrame h low head start slice p cuts) exponents
    publicRequest width ticks frame =
      requestHeader width ticks frame (List.ofFn (BucketLiterals.fixedWord w start)) ++
        tagBits (payload memory (src + first) w count) ++ [false] := by
  intro first count advice slice frame
  have hEnd : first + count ≤ m := end_le ..
  have hLen : slice.length = count := by
    simp only [slice, List.length_take, List.length_drop, advice, literalAdvice,
      List.length_ofFn]
    omega
  have hClip :
      (List.ofFn fun i : Fin slice.length =>
        List.ofFn (BitString.highBits w (slice[i]).2.val)).flatten =
        (List.ofFn fun j : Fin count => List.ofFn (BitString.highBits w
          ((advice[first + j.val]?).map (fun p => p.2.val) |>.getD 0))).flatten := by
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn, hLen]
    · intro j hj h'
      simp only [List.getElem_ofFn]
      have hget : (slice[j]'(by simpa only [List.length_ofFn] using hj)).2.val =
          (advice[first + j]?.map (fun p => p.2.val)).getD 0 := by
        simp only [slice, List.getElem_take, List.getElem_drop]
        rw [List.getElem?_eq_getElem (by
          simp only [advice, literalAdvice, List.length_ofFn]
          have : j < count := by simpa only [List.length_ofFn] using h'
          omega)]
        rfl
      change List.ofFn (BitString.highBits w (slice[j]'(by simpa only [List.length_ofFn]
        using hj)).2.val) = _
      rw [hget]
  have hPayload := Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked.literal_payload
    (w := w) (base := base) (size := size) (pad := pad) hm word memory hFit hCopy
  have hExt : frame.exterior = List.ofFn (BucketLiterals.fixedWord w start) ++
      payload memory (src + first) w count := by
    change (historyRawFrame h low head start slice p cuts).exterior = _
    rw [historyRawFrame_exterior, hClip]
    exact congrArg (List.ofFn (BucketLiterals.fixedWord w start) ++ ·) hPayload.symm
  exact requestEncoding_eq_header width ticks frame _ _ [] hExt

/-- The literal bit source in the actual request is the native cropped window.
Only the fixed header must be serialized into a separate public tape. -/
theorem history_request_from_literals {h low r k w hidden m src base size pad : ℕ}
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (width ticks : ℕ) (hm : m ≤ 2 ^ w) (word memory : ℕ → ℕ)
    (hFit : ∀ a, Fits w (word a)) (hCopy : ∀ a < m, memory (src + a) = word a) :
    let first := cut pad m base
    let count := count pad m base size
    let advice := literalAdvice m hm word hFit
    let slice := (advice.drop first).take count
    let frame := historyRawFrame h low head start slice p cuts
    publicRequest width ticks frame =
      requestHeader width ticks frame (List.ofFn (BucketLiterals.fixedWord w start)) ++
        tagBits (payload memory (src + first) w count) ++ [false] := by
  simpa only [withHistoryExponents_nil] using
    history_request_from_literals_suffix (base := base) (size := size) (pad := pad)
      head start p cuts width ticks [] hm word memory hFit hCopy

/-- Issue the actual public request for one selected bucket in the copied Section 19
description. The metadata tape and its six following scalar fields are read by fixed code.
The native literal source is the active copy itself and the entry input remains intact. -/
theorem issue_prepared_history_request {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h low r k w hidden initRegs v d a H L ret : ℕ}
    (D : Stored initRegs v)
    (param : ι ≃ Fin d)
    (source target : CartierRow.Index ι (Fin a) H)
    (monomial : ι → Fin (L + 1)) (P : DescriptionCopy.Append.Layout)
    (old mem : ℕ → ℕ)
    (ready : Prepared
      D param target source monomial P old mem)
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (privateWidth privateTicks metaBase base size pad : ℕ)
    (pre post : List (Jobs.Instruction .exact 8))
    (hMem : ∀ j, Fits w (mem j)) (hLen : P.activeWords ≤ 2 ^ w)
    (hBase : Fits w (base + size)) (hSource : Fits w (P.output + P.activeWords)) :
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
    let header := requestHeader privateWidth privateTicks frame
      (List.ofFn (BucketLiterals.fixedWord w start))
    let job := publicRequest privateWidth privateTicks frame
    (∀ j : Fin header.length, mem (metaBase + j.val) = header[j.val].toNat) →
    (∀ j : Fin 6, mem (metaBase + header.length + j.val) = args.image j) →
    Fits w (metaBase + header.length + 5) →
    ∃ y ticks, ticks ≤ 14 * header.length + (7 * w + 8) * count + 34 ∧
      Emission w (pre ++ LiteralPacket.code pre.length ret ++ post)
        ⟨pre.length, LiteralPacket.initial mem metaBase header.length⟩ ⟨ret, y⟩ ticks
        (Jobs.encode [job]) ∧ y.mem = mem ∧
      TorusEntryInput.Boxed
        (entrySources P) param source target
        (fun a => (monomial a).val) y.mem := by
  intro args first count words fit slice frame header job hMetadata hArgs hFit
  have hRead (j : ℕ) (hj : j < P.activeWords) : mem (P.output + j) = words j := by
    change _ = (compressorWords D param source monomial)[j]?.getD 0
    rw [← ready.compressor, compressorView, ite_eq_left hj]
  have hJob : job = header ++ tagBits (payload mem (P.output + first) w count) ++ [false] :=
    history_request_from_literals (base := base) (size := size) (pad := pad)
      head start p cuts privateWidth privateTicks hLen words mem fit hRead
  obtain ⟨y, ticks, hTicks, hEmit, hPreserve⟩ :=
    LiteralPacket.emit_packet (ret := ret) pre post mem header args
      hMetadata hArgs hFit hBase hSource rfl (fun j _ => hMem (P.output + j))
  rw [← hJob] at hEmit
  exact ⟨y, ticks, hTicks, hEmit, hPreserve, hPreserve.symm ▸ ready.entry⟩

/-- Install the actual bucket issuer inside the compressor's larger register file.
Every register outside the issuer bank is kept for the public loop and tally. -/
theorem issue_prepared_history_request_in {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h low r k w hidden initRegs v d a H L regs pc ret : ℕ}
    (D : Stored initRegs v)
    (param : ι ≃ Fin d)
    (source target : CartierRow.Index ι (Fin a) H)
    (monomial : ι → Fin (L + 1)) (P : DescriptionCopy.Append.Layout)
    (old mem : ℕ → ℕ)
    (ready : Prepared
      D param target source monomial P old mem)
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w))
    (privateWidth privateTicks metaBase base size pad : ℕ)
    (prog : List (Jobs.Instruction .exact regs)) (bank : Fin 8 ↪ Fin regs) (x : Data regs)
    (placed : Cslib.Program.Contains prog pc
      ((LiteralPacket.code pc ret).map (Jobs.Instruction.rename bank)))
    (hMem : ∀ j, Fits w (mem j)) (hLen : P.activeWords ≤ 2 ^ w)
    (hBase : Fits w (base + size)) (hSource : Fits w (P.output + P.activeWords)) :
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
    let header := requestHeader privateWidth privateTicks frame
      (List.ofFn (BucketLiterals.fixedWord w start))
    let job := publicRequest privateWidth privateTicks frame
    (∀ j : Fin header.length, mem (metaBase + j.val) = header[j.val].toNat) →
    (∀ j : Fin 6, mem (metaBase + header.length + j.val) = args.image j) →
    Fits w (metaBase + header.length + 5) →
    x.comap bank = LiteralPacket.initial mem metaBase header.length →
    ∃ y ticks, ticks ≤ 14 * header.length + (7 * w + 8) * count + 34 ∧
      Emission w prog ⟨pc, x⟩ ⟨ret, y⟩ ticks
        (Jobs.encode [job]) ∧ y.mem = mem ∧
      TorusEntryInput.Boxed
        (entrySources P) param source target
        (fun a => (monomial a).val) y.mem ∧
      (∀ j, (∀ i, bank i ≠ j) → y.regs j = x.regs j) := by
  intro args first count words fit slice frame header job hMetadata hArgs hFit hInit
  let pre : List (Jobs.Instruction .exact 8) := List.replicate pc (.native (.halt 0))
  obtain ⟨y, ticks, hTicks, hRun, hMemY, hBox⟩ :=
    issue_prepared_history_request (ret := ret) D param source target monomial P old mem ready
      head start p cuts privateWidth privateTicks metaBase base size pad pre [] hMem hLen hBase
      hSource hMetadata hArgs hFit
  have run : Emission w (pre ++ LiteralPacket.code pc ret)
      ⟨pc, LiteralPacket.initial mem metaBase header.length⟩ ⟨ret, y⟩ ticks
      (Jobs.encode [job]) := by
    simpa only [pre, List.length_replicate, List.append_nil] using hRun
  have hy := run.rename_at 0 bank.injective placed x hInit
  refine ⟨y.extend bank x, ticks, hTicks, hy, hMemY, hBox, ?_⟩
  intro j hj
  exact Data.extend_regs_of_forall_ne y x j hj

/-- The bulk literal part of the packet bound is charged once per copied word.
The remaining work is linear in the exact sum of encoded headers and the lane count. -/
theorem sum_job_packet_ticks (w h low t m : ℕ) (cover : m + t ≤ 2 ^ (h + low))
    (headers used : Layers.Lane h → ℕ) :
    let S := 2 ^ low
    let pad := 2 ^ (h + low) - (m + t)
    (∀ l : Layers.Lane h,
      used l ≤ 14 * headers l + (7 * w + 8) * count pad m (l.val * S) S + 34) →
    (∑ l, used l) ≤ 14 * (∑ l, headers l) + (7 * w + 8) * m + 34 * 2 ^ h := by
  intro S pad hTime
  apply (Finset.sum_le_sum fun l _ => hTime l).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_counts h low t m cover]
  simp [Layers.Lane, Nat.mul_comm]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
