/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBodyWrite
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketBodyWrite

/-! # Prepare the native history descriptor from unencoded input tapes -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Jobs Turing.MultiTapeTM Chronological.Fetch
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput
open Cslib.Encoding

private abbrev cutsBank : Fin 11 ↪ Fin 79 := Fin.castAddEmb 68
private abbrev bodyBank : Fin 68 ↪ Fin 79 := Fin.natAddEmb 11

/-- Exclusive endpoint of the physical history body in the combined producer's bank. -/
abbrev preparedBodyEndReg : Fin 79 := 69

/-- The actual cut-table writer runs before the body assembler in the same memory. -/
noncomputable def prepareHistoryBodyCode : Code .exact 79 :=
  .seq (cutTapeCode.rename cutsBank) (historyBodyCode.rename bodyBank)

/-- Initialize the raw cut parameters and the original source addresses. -/
@[expose] def prepareHistoryBodyInput {h low r k w hidden : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ)
    (mem : ℕ → ℕ) (P : HistoryBodyLayout) (programWords fixedBits : ℕ) : Data 79 :=
  ⟨Fin.append (cutTapeInput cuts literalWords P.cuts mem).regs
    (historyBodyInput mem P programWords fixedBits).regs, mem⟩

/-- The clipped word count consumed by the raw cut initializer. -/
abbrev prepareBodyCountReg : Fin 79 := 5

/-- Updating the live count leaves every other original input register and the memory unchanged. -/
theorem prepareHistoryBodyInput_set_count {h low r k w hidden : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (spare count : ℕ)
    (mem : ℕ → ℕ) (P : HistoryBodyLayout) (n fixedSize : ℕ) :
    (prepareHistoryBodyInput cuts spare mem P n fixedSize).set prepareBodyCountReg count =
      prepareHistoryBodyInput cuts count mem P n fixedSize := by
  apply Data.ext
  · funext j
    refine Fin.addCases (m := 11) (n := 68) ?_ ?_ j
    · intro i
      fin_cases i <;> rfl
    · intro i
      have hi : Fin.natAdd 11 i ≠ prepareBodyCountReg :=
        (Fin.castAdd_ne_natAdd (5 : Fin 11) i).symm
      simp only [Data.set_regs, Function.update_of_ne hi, prepareHistoryBodyInput,
        Fin.append_right]
  · rfl

/-- The charged body clock includes construction of the raw 36-word table. -/
@[expose] def prepareHistoryBodyTicks (W programWords fixedBits : ℕ) : ℕ :=
  (26 * W + 18) * (1936 + programWords) + 9 * (157 * W + 189) + 7 * fixedBits + 99

private theorem registerFits_append {W m n : ℕ} {xs : Fin m → ℕ} {ys : Fin n → ℕ}
    (hx : ∀ i, Fits W (xs i)) (hy : ∀ j, Fits W (ys j)) (a : Fin (m + n)) :
    Fits W (Fin.append xs ys a) := by
  refine Fin.addCases ?_ ?_ a
  · intro i
    rw [Fin.append_left]
    exact hx i
  · intro j
    rw [Fin.append_right]
    exact hy j

private theorem wordListInput_bounded {W : ℕ} (mem : ℕ → ℕ) (src n scratch dst : ℕ)
    (hSrc : Fits W src) (hN : Fits W n) (hScratch : Fits W scratch) (hDst : Fits W dst)
    (hOne : Fits W 1) : ∀ j, Fits W ((historyWordListInput mem src n scratch dst).regs j) := by
  unfold historyWordListInput
  apply registerFits_append (m := 8) (n := 8)
  · intro j
    fin_cases j <;> first | exact hSrc | exact hN | exact hScratch | exact hOne | exact fits_zero W
  · intro j
    fin_cases j <;> first | exact hDst | exact hScratch | exact hOne | exact fits_zero W

private theorem historyBodyInput_bounded {W : ℕ} (mem : ℕ → ℕ) (P : HistoryBodyLayout)
    (n fixedSize : ℕ) (hMem : ∀ j, Fits W (mem j)) (hOne : Fits W 1) (hOutput : Fits W P.output)
    (hHead : P.head + 1936 ≤ P.scratch) (hProgram : P.program + n ≤ P.scratch)
    (hFixed : P.fixed + fixedSize ≤ P.scratch) (hCuts : P.cuts + 36 ≤ P.scratch)
    (hScratch : P.scratch ≤ P.cutList) (hList : P.cutList ≤ P.output) :
    (historyBodyInput mem P n fixedSize).Bounded W := by
  have hScr := hOutput.of_le (hScratch.trans hList)
  have hListFit := hOutput.of_le hList
  have hC := hScr.of_le ((Nat.le_add_right ..).trans hCuts)
  have hHeadBase := hScr.of_le ((Nat.le_add_right ..).trans hHead)
  have hH := hScr.of_le ((Nat.le_add_left ..).trans hHead)
  have hProgBase := hScr.of_le ((Nat.le_add_right ..).trans hProgram)
  have hP := hScr.of_le ((Nat.le_add_left ..).trans hProgram)
  have hFixedBase := hScr.of_le ((Nat.le_add_right ..).trans hFixed)
  have hF := hScr.of_le ((Nat.le_add_left ..).trans hFixed)
  refine ⟨?_, hMem⟩
  unfold historyBodyInput
  apply registerFits_append (m := 16) (n := 52)
    (wordListInput_bounded mem P.head 1936 _ _ hHeadBase hH hScr hOutput hOne)
  apply registerFits_append (m := 26) (n := 26)
  · unfold historyCutFieldInput
    apply registerFits_append (m := 18) (n := 8)
    · intro j
      fin_cases j <;> first | exact hScr | exact hListFit | exact hC | exact fits_zero W
    · intro j
      fin_cases j <;> first | exact hListFit | exact hOne | exact fits_zero W
  · apply registerFits_append (m := 16) (n := 10)
      (wordListInput_bounded mem P.program n _ 0 hProgBase hP hScr (fits_zero W) hOne)
    apply registerFits_append (m := 8) (n := 2)
    · intro j
      fin_cases j <;> first | exact hFixedBase | exact hF | exact hOne | exact fits_zero W
    · intro j
      fin_cases j <;> first | exact hOne | exact fits_zero W

private theorem cutTapeInput_bounded {h low r k w hidden W : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords base : ℕ)
    (mem : ℕ → ℕ) (hMem : ∀ j, Fits W (mem j)) (hOne : Fits W 1)
    (hBase : Fits W base) (hWidth : Fits W w) (hLiteral : Fits W literalWords)
    (hExtent : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden)) :
    (cutTapeInput cuts literalWords base mem).Bounded W := by
  have hHidden : Fits W hidden := hExtent.of_le (Nat.le_add_left ..)
  have hStart (j : Fin 4) : Fits W (cuts j).start :=
    hHidden.of_le ((Nat.le_add_right ..).trans (cuts j).endpoint)
  have hPort : Fits W (inputPortSize h low r k w) :=
    hHidden.of_le ((Nat.le_add_left ..).trans (cuts 0).endpoint)
  have hFixed : Fits W ((r + 2) * k + (w + 1)) := hExtent.of_le (by omega)
  refine ⟨?_, hMem⟩
  intro j
  fin_cases j
  · exact hBase
  · exact hOne
  · exact fits_zero W
  · exact hPort
  · exact hFixed
  · exact hLiteral
  · exact hWidth
  · exact hStart 0
  · exact hStart 1
  · exact hStart 2
  · exact hStart 3

private theorem cut_write_before (mem : ℕ → ℕ) (base : ℕ) (words : Fin 36 → ℕ)
    {j : ℕ} (hj : j < base) : writeWords mem base words j = mem j :=
  writeWords_of_not_owns (fun h => Nat.not_le_of_gt hj h.1)

/-- Original input tapes and the two scratch reservations for the body producer. -/
structure HistoryBodyLayout.Room (P : HistoryBodyLayout) (W programWords fixedSize
    headBits claimBits cutsBits : ℕ) : Prop where
  /-- The register head precedes the cut-table output. -/
  headBefore : P.head + 1936 ≤ P.cuts
  /-- The original program words precede the cut-table output. -/
  programBefore : P.program + programWords ≤ P.cuts
  /-- The fixed bit tape precedes the cut-table output. -/
  fixedBefore : P.fixed + fixedSize ≤ P.cuts
  /-- All raw cut records precede byte scratch. -/
  cutsBefore : P.cuts + 36 ≤ P.scratch
  /-- The reused record scratch precedes the cut list. -/
  recordRoom : P.scratch + (5 * W + 5) ≤ P.cutList
  /-- The unwrapped cut list ends before the final body. -/
  cutListRoom : P.cutList + cutsBits ≤ P.output
  /-- The head's scratch ends before the final body. -/
  headRoom : P.scratch + headBits ≤ P.output
  /-- The program's scratch ends before the final body. -/
  claimRoom : P.scratch + claimBits ≤ P.output

-- The original 1936-word head and combined native banks require deeper fixed-tuple projection.
/-- Install the nine raw records and assemble the exact body on the same RAM.
Locations below the cut table and beyond the body are preserved. -/
theorem prepare_history_request_body {h low r k w hidden W : ℕ}
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k) (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ)
    (mem : ℕ → ℕ) (P : HistoryBodyLayout)
    (hOne : Fits W 1) (hMem : ∀ j, Fits W (mem j))
    (hWidth : Fits W w) (hLiteral : Fits W literalWords)
    (hExtent : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden))
    (hHead : ∀ j : Fin 1936, mem (P.head + j.val) = head j)
    (hProg : ∀ j : Fin (ProgramTape.words p).length,
      mem (P.program + j.val) = (ProgramTape.words p)[j.val])
    (hFixed : ∀ j : Fin ((r + 2) * k + (w + 1)),
      mem (P.fixed + j.val) = (BucketLiterals.fixedWord w start j).toNat)
    (room : P.Room W (ProgramTape.words p).length ((r + 2) * k + (w + 1))
      (encList encNat (List.ofFn head)).length (encList encNat (ProgramTape.words p)).length
      (encPi RawCut.encoding (historyRequestCuts cuts literalWords)).length)
    (hEnd : Fits W (P.output + (historyRequestBody head start p cuts literalWords).length)) :
    let body := historyRequestBody head start p cuts literalWords
    let n := (ProgramTape.words p).length
    let fixedSize := (r + 2) * k + (w + 1)
    ∃ y, ExecWithin W prepareHistoryBodyCode
        (prepareHistoryBodyInput cuts literalWords mem P n fixedSize) y
        (prepareHistoryBodyTicks W n fixedSize) ∧
      y.regs preparedBodyEndReg = P.output + body.length ∧
      (∀ j : Fin body.length, y.mem (P.output + j.val) = (body[j.val]'j.isLt).toNat) ∧
      (∀ j < P.cuts, y.mem j = mem j) ∧ (∀ j, Fits W (y.mem j)) ∧
      (∀ j, P.output + body.length ≤ j → y.mem j = mem j) := by
  let n := (ProgramTape.words p).length
  let fixedSize := (r + 2) * k + (w + 1)
  let x := prepareHistoryBodyInput cuts literalWords mem P n fixedSize
  have tableLe : P.cuts ≤ P.scratch := (Nat.le_add_right ..).trans room.cutsBefore
  have scratchLe : P.scratch ≤ P.cutList := (Nat.le_add_right ..).trans room.recordRoom
  have listLe : P.cutList ≤ P.output := (Nat.le_add_right ..).trans room.cutListRoom
  have hOut : Fits W P.output := hEnd.of_le (Nat.le_add_right ..)
  have hTableEnd : Fits W (P.cuts + 35) :=
    hOut.of_le (by
      exact (show P.cuts + 35 ≤ P.cuts + 36 by omega).trans
        (room.cutsBefore.trans (scratchLe.trans listLe)))
  have hClip : Fits W (literalWords * w) := hExtent.of_le (by omega)
  obtain ⟨a, ha, hm⟩ := cutTapeCode_exec cuts literalWords P.cuts mem hClip hTableEnd
  let z := a.extend cutsBank x
  have hInitCut : x.comap cutsBank = cutTapeInput cuts literalWords P.cuts mem := by
    apply Data.ext
    · funext i
      exact Fin.append_left ..
    · rfl
  have hInitBody : x.comap bodyBank = historyBodyInput mem P n fixedSize := by
    apply Data.ext
    · funext i
      exact Fin.append_right ..
    · rfl
  have hView : z.comap bodyBank = historyBodyInput a.mem P n fixedSize := by
    apply Data.ext
    · funext j
      have hj := Data.extend_regs_of_forall_ne (f := cutsBank) a x (bodyBank j)
        (fun i => Fin.castAdd_ne_natAdd i j)
      exact hj.trans (congrArg (fun st : Data 68 => st.regs j) hInitBody)
    · rfl
  have aFit : ∀ j, Fits W (a.mem j) :=
    (ha.bounded (cutTapeInput_bounded cuts literalWords P.cuts mem hMem hOne
      (hTableEnd.of_le (Nat.le_add_right ..)) hWidth hLiteral hExtent)).2
  have aBelow (j : ℕ) (hj : j < P.cuts) : a.mem j = mem j := by
    rw [hm, cut_write_before _ _ _ hj]
  have hReadCut (j : Fin 36) :
      a.mem (P.cuts + j.val) = historyCutWord cuts literalWords j := by
    rw [hm]
    exact writeWords_add_fin mem P.cuts _ j
  have headBefore := room.headBefore
  have hReadHead (j : Fin 1936) : a.mem (P.head + j.val) = head j :=
    (aBelow _ (by have := j.isLt; omega)).trans (hHead j)
  have progBefore : P.program + n ≤ P.cuts := room.programBefore
  have hReadProg (j : Fin n) : a.mem (P.program + j.val) =
      (ProgramTape.words p)[j.val]'j.isLt :=
    (aBelow _ (by have := j.isLt; omega)).trans (hProg j)
  have fixedBefore : P.fixed + fixedSize ≤ P.cuts := room.fixedBefore
  have hReadFixed (j : Fin fixedSize) : a.mem (P.fixed + j.val) =
      (BucketLiterals.fixedWord w start j).toNat :=
    (aBelow _ (by have := j.isLt; omega)).trans (hFixed j)
  obtain ⟨y, hy, hp, hr, hl, hu⟩ :=
    write_history_request_body head start p cuts literalWords a.mem P hOne aFit hExtent
      hReadHead hReadCut hReadProg hReadFixed (headBefore.trans tableLe) room.cutsBefore
      (progBefore.trans tableLe) (fixedBefore.trans tableLe) room.recordRoom room.cutListRoom
      room.headRoom room.claimRoom hEnd
  let out := y.extend bodyBank z
  have hRun := ((hInitCut.symm ▸ ha).rename cutsBank.injective).within.seq
    ((hView.symm ▸ hy).rename bodyBank.injective)
  have hBounded := hy.bounded (historyBodyInput_bounded a.mem P n fixedSize aFit hOne hOut
    (headBefore.trans tableLe) (progBefore.trans tableLe) (fixedBefore.trans tableLe)
    room.cutsBefore scratchLe listLe)
  refine ⟨out, hRun.mono ?_, ?_, hr, ?_, hBounded.2, ?_⟩
  · unfold prepareHistoryBodyTicks
    omega
  · exact (Data.extend_regs_of_eq bodyBank.injective y z _ _ rfl).trans hp
  · intro j hj
    exact (hl j (hj.trans_le tableLe)).trans (aBelow j hj)
  · intro j hj
    have tableEnd : P.cuts + 36 ≤ j :=
      room.cutsBefore.trans (scratchLe.trans (listLe.trans (by omega)))
    change y.mem j = mem j
    rw [hu j hj, hm, writeWords_of_not_owns (by
      change ¬ (P.cuts ≤ j ∧ j < P.cuts + 36)
      omega)]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
