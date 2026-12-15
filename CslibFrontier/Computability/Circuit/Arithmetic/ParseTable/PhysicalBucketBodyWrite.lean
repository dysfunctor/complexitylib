/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketCutList
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Call
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketCutList

/-! # Assemble the physical compact history descriptor body -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Jobs Turing.MultiTapeTM Chronological.Fetch
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput
open Cslib.Encoding
open RequestHeaderTape

/-- Input tapes, shared record scratch, cut-list scratch and final body destination. -/
structure HistoryBodyLayout where
  /-- The register image as native words. -/
  head : ℕ
  /-- The 36 raw cut cells. -/
  cuts : ℕ
  /-- The original encoded instruction words. -/
  program : ℕ
  /-- The plain bit tape of the public start row and zero slot. -/
  fixed : ℕ
  /-- Reused scratch for word lists and one raw cut. -/
  scratch : ℕ
  /-- The unwrapped cut-list scratch span. -/
  cutList : ℕ
  /-- The final descriptor body. -/
  output : ℕ

private abbrev items : Fin 8 ↪ Fin 16 := Fin.castAddEmb 8
private abbrev wrap : Fin 8 ↪ Fin 16 := Fin.natAddEmb 8
private abbrev wordEnd : Fin 16 := 8

/-- Initialize a word-list writer and its following delimiter pass. -/
def historyWordListInput (mem : ℕ → ℕ) (base count scratch target : ℕ) : Data 16 :=
  ⟨Fin.append (wordListInput mem scratch base count).regs
    (RequestHeaderTape.initial mem target 0 0 scratch 0).regs, mem⟩

private theorem wordField_exec {W : ℕ} (mem : ℕ → ℕ) (base scratch target : ℕ)
    (words : List ℕ) (hRead : ∀ j : Fin words.length, mem (base + j.val) = words[j.val])
    (hFit : ∀ j : Fin words.length, Fits W words[j.val])
    (hSource : base + words.length ≤ scratch) :
    let bits := encList encNat words
    let field := delimit bits
    scratch + bits.length ≤ target → Fits W (target + field.length) →
    ∃ y, ExecWithin W (wrappedWordListCode items wrap)
        (historyWordListInput mem base words.length scratch target) y
        ((26 * W + 18) * words.length + 7) ∧
      y.mem = writeBits (writeBits mem scratch bits) target field ∧
      y.regs wordEnd = target + field.length := by
  intro bits field hSep hOut
  let x := historyWordListInput mem base words.length scratch target
  have hItems : x.comap items = wordListInput mem scratch base words.length := by
    apply Data.ext
    · funext i
      exact Fin.append_left ..
    · rfl
  have hWrap : x.comap wrap = RequestHeaderTape.initial mem target 0 0 scratch 0 := by
    apply Data.ext
    · funext i
      exact Fin.append_right ..
    · rfl
  obtain ⟨y, hy, hm, hp, _⟩ := wrappedWordListCode_exec items wrap (by decide) x base
    scratch target 0 words hRead hFit hSource hSep hOut hItems hWrap
  exact ⟨y, hy.within.mono (wrappedWordListTicks_le words hFit), hm, hp⟩

private abbrev headBank : Fin 16 ↪ Fin 68 := Fin.castAddEmb 52
private abbrev cutBank : Fin 26 ↪ Fin 68 := (Fin.castAddEmb 26).trans (Fin.natAddEmb 16)
private abbrev claimBank : Fin 16 ↪ Fin 68 :=
  ((Fin.castAddEmb 10).trans (Fin.natAddEmb 26)).trans (Fin.natAddEmb 16)
private abbrev fixedBank : Fin 8 ↪ Fin 68 :=
  (((Fin.castAddEmb 2).trans (Fin.natAddEmb 16)).trans (Fin.natAddEmb 26)).trans (Fin.natAddEmb 16)
private abbrev zeroWord : Fin 68 := 66
private abbrev unitWord : Fin 68 := 67

/-- The exclusive endpoint following the original fixed public bits. -/
abbrev historyBodyEndReg : Fin 68 := 58

private def cutLink : Code .exact 68 :=
  .op (.copy (cutBank cutFieldEndReg) (headBank wordEnd))

private def markerCode : Code .exact 68 :=
  .seq (.op (.copy (claimBank wordEnd) (cutBank cutFieldEndReg))) <|
  .seq (.op (.store (claimBank wordEnd) zeroWord))
    (.op (.exactBin .add (claimBank wordEnd) (claimBank wordEnd) unitWord))

private theorem markerCode_exec {W : ℕ} (x : Data 68) (base : ℕ)
    (hb : x.regs (cutBank cutFieldEndReg) = base) (hz : x.regs zeroWord = 0)
    (ho : x.regs unitWord = 1) (hEnd : Fits W (base + 1)) :
    Exec W markerCode x ((x.write base 0).set (claimBank wordEnd) (base + 1)) 3 := by
  wram_exec [markerCode, hb, hz, ho, hEnd]
  apply Data.ext
  · simp only [Data.set_regs, Data.write_regs, Function.update_idem]
  · rfl

private def fixedLink : Code .exact 68 :=
  .op (.copy historyBodyEndReg (claimBank wordEnd))

private noncomputable def historyBodyPrefixCode : Code .exact 68 :=
  .seq ((wrappedWordListCode items wrap).rename headBank) <|
  .seq cutLink (historyCutFieldCode.rename cutBank)

private def historyBodyClaimCode : Code .exact 68 :=
  .seq markerCode ((wrappedWordListCode items wrap).rename claimBank)

private def historyBodyTailCode : Code .exact 68 :=
  .seq historyBodyClaimCode (.seq fixedLink (copyBitsCode.rename fixedBank))

/-- The five fields are installed in their physical order. Each destination comes
from the live endpoint returned by the preceding writer. -/
noncomputable def historyBodyCode : Code .exact 68 :=
  .seq historyBodyPrefixCode historyBodyTailCode

/-- Initial native addresses and source lengths for the fixed body writer. -/
@[expose] def historyBodyInput (mem : ℕ → ℕ) (P : HistoryBodyLayout)
    (programWords fixedBits : ℕ) : Data 68 :=
  ⟨Fin.append (historyWordListInput mem P.head 1936 P.scratch P.output).regs <|
    Fin.append (historyCutFieldInput mem P.cuts P.scratch P.cutList 0).regs <|
    Fin.append (historyWordListInput mem P.program programWords P.scratch 0).regs <|
    Fin.append (RequestHeaderTape.initial mem 0 fixedBits 0 P.fixed 0).regs ![0, 1], mem⟩

private theorem headCut (i : Fin 16) (j : Fin 26) : headBank i ≠ cutBank j := by
  decide +revert

private theorem headClaim (i j : Fin 16) : headBank i ≠ claimBank j := by
  decide +revert

private theorem cutClaim (i : Fin 26) (j : Fin 16) : cutBank i ≠ claimBank j := by
  decide +revert

private theorem headFixed (i : Fin 16) (j : Fin 8) : headBank i ≠ fixedBank j := by
  decide +revert

private theorem cutFixed (i : Fin 26) (j : Fin 8) : cutBank i ≠ fixedBank j := by
  decide +revert

private theorem claimFixed (i : Fin 16) (j : Fin 8) : claimBank i ≠ fixedBank j := by
  decide +revert

private theorem cutSet (mem : ℕ → ℕ) (base scratch listBase target : ℕ) :
    Function.update (historyCutFieldInput mem base scratch listBase 0).regs
      cutFieldEndReg target = (historyCutFieldInput mem base scratch listBase target).regs := by
  funext i
  fin_cases i <;> rfl

private theorem wordSet (mem : ℕ → ℕ) (base count scratch target : ℕ) :
    Function.update (historyWordListInput mem base count scratch 0).regs
      wordEnd target = (historyWordListInput mem base count scratch target).regs := by
  funext i
  fin_cases i <;> rfl

private theorem copySet (mem : ℕ → ℕ) (base count target : ℕ) :
    Function.update (RequestHeaderTape.initial mem 0 count 0 base 0).regs
      endReg target = (RequestHeaderTape.initial mem target count 0 base 0).regs := by
  funext i
  fin_cases i <;> rfl

private theorem otherRegs {a b r : ℕ} (x : Data r) (y : Data a)
    (f : Fin a ↪ Fin r) (g : Fin b ↪ Fin r) (hne : ∀ i j, f i ≠ g j) :
    ((y.extend f x).comap g).regs = (x.comap g).regs := by
  funext j
  exact Data.extend_regs_of_forall_ne y x _ (fun i => hne i j)

private theorem append_read (mem : ℕ → ℕ) (base : ℕ) (xs ys : List Bool)
    (hx : ∀ j : Fin xs.length, mem (base + j.val) = xs[j.val].toNat)
    (hy : ∀ j : Fin ys.length, mem (base + xs.length + j.val) = ys[j.val].toNat) :
    ∀ j : Fin (xs ++ ys).length, mem (base + j.val) = (xs ++ ys)[j.val].toNat := by
  intro j
  by_cases h : j.val < xs.length
  · rw [List.getElem_append_left h]
    exact hx ⟨j.val, h⟩
  · have ht : j.val - xs.length < ys.length := by
      have hj := j.isLt
      simp only [List.length_append] at hj
      omega
    rw [List.getElem_append_right (Nat.le_of_not_lt h)]
    let i : Fin ys.length := ⟨j.val - xs.length, ht⟩
    exact (congrArg mem (by dsimp [i]; omega)).trans (hy i)

-- Project the fixed-size read-only register banks in the native caller.
private theorem bodyPrefix_exec {W : ℕ} (cuts : Fin 9 → RawCut)
    (P : HistoryBodyLayout) (heads : List ℕ) (x : Data 68)
    (hOne : Fits W 1) (hMem : ∀ j, Fits W (x.mem j))
    (hHeadRead : ∀ j : Fin heads.length, x.mem (P.head + j.val) = heads[j.val])
    (hCut : ∀ j : Fin 36, x.mem (P.cuts + j.val) = rawHistoryCutWord cuts j)
    (hCutFit : ∀ j : Fin 36, Fits W (rawHistoryCutWord cuts j))
    (hHeadSrc : P.head + heads.length ≤ P.scratch) (hCutSrc : P.cuts + 36 ≤ P.scratch)
    (hCutScratch : P.scratch + (5 * W + 5) ≤ P.cutList)
    (hCutList : P.cutList + (encPi RawCut.encoding cuts).length
      ≤ P.output)
    (hHeadScratch : P.scratch + (encList encNat heads).length ≤ P.output)
    (xHead : x.comap headBank = historyWordListInput x.mem P.head heads.length P.scratch P.output)
    (xCut : x.comap cutBank = historyCutFieldInput x.mem P.cuts P.scratch P.cutList 0) :
    let headField := delimit (encList encNat heads)
    let cutField := delimit (encPi RawCut.encoding cuts)
    let pre := headField ++ cutField
    Fits W (P.output + pre.length) →
    ∃ y, ExecWithin W historyBodyPrefixCode x y
        ((26 * W + 18) * heads.length + 8 + (9 * (157 * W + 189) + 6)) ∧
      y.regs (cutBank cutFieldEndReg) = P.output + pre.length ∧
      (∀ j : Fin pre.length, y.mem (P.output + j.val) = (pre[j.val]'j.isLt).toNat) ∧
      (∀ j < P.scratch, y.mem j = x.mem j) ∧
      (∀ j, P.output + pre.length ≤ j → y.mem j = x.mem j) ∧
      ∀ j, (∀ i, headBank i ≠ j) → (∀ i, cutBank i ≠ j) → y.regs j = x.regs j := by
  intro headField cutField pre hFull
  have hLen : pre.length = headField.length + cutField.length := List.length_append
  have hHeadWrites : Fits W (P.output + headField.length) := hFull.of_le (by omega)
  obtain ⟨a, ha, hAMem, hAEnd⟩ := wordField_exec x.mem P.head P.scratch P.output heads hHeadRead
    (fun j => hHeadRead j ▸ hMem _) hHeadSrc hHeadScratch hHeadWrites
  let a' := a.extend headBank x
  let cutAt := P.output + headField.length
  have ap : a'.regs (headBank wordEnd) = cutAt :=
    (Data.extend_regs_of_eq headBank.injective a x _ _ rfl).trans hAEnd
  have aRun := (xHead.symm ▸ ha).rename headBank.injective
  let b := a'.set (cutBank cutFieldEndReg) cutAt
  have abRun : Exec W cutLink a' b 1 := by
    change Exec W cutLink a' (a'.set (cutBank cutFieldEndReg) cutAt) 1
    rw [← ap]
    exact Exec.copy
  have bCut : b.comap cutBank = historyCutFieldInput a.mem P.cuts P.scratch P.cutList cutAt := by
    rw [show b = a'.set (cutBank cutFieldEndReg) cutAt from rfl, Data.comap_set cutBank.injective]
    apply Data.ext
    · rw [Data.set_regs, otherRegs x a headBank cutBank headCut, xCut]
      exact cutSet ..
    · rfl
  have aBelow (j : ℕ) (hj : j < P.scratch) : a.mem j = x.mem j := by
    rw [hAMem, writeBits_before _ _ _ (by omega : j < P.output), writeBits_before _ _ _ hj]
  have bCutRead (j : Fin 36) : a.mem (P.cuts + j.val) = rawHistoryCutWord cuts j := by
    rw [aBelow _ (by have := j.isLt; omega)]
    exact hCut j
  have hCutWrites : Fits W (cutAt + cutField.length) := hFull.of_le (by dsimp [cutAt]; omega)
  obtain ⟨c, hc, hCEnd, hCRead, cBelow, _, cGap, cAbove⟩ :=
    write_raw_history_cut_field_list cuts a.mem P.cuts P.scratch P.cutList cutAt
      hOne hCutFit hCutSrc hCutScratch bCutRead
      (hCutList.trans (Nat.le_add_right ..)) hCutWrites
  let c' := c.extend cutBank b
  have cRun := (bCut.symm ▸ hc).rename cutBank.injective
  have cEnd : c'.regs (cutBank cutFieldEndReg) = P.output + pre.length := by
    change c.regs cutFieldEndReg = cutAt + cutField.length at hCEnd
    rw [Data.extend_regs_of_eq cutBank.injective c b _ _ rfl, hCEnd]
    simp only [cutAt, pre, List.length_append, Nat.add_assoc]
  have cPre : ∀ j : Fin pre.length, c.mem (P.output + j.val) = (pre[j.val]'j.isLt).toNat := by
    apply append_read
    · intro j
      have hj := j.isLt
      rw [cGap _ (hCutList.trans (Nat.le_add_right ..)) (by dsimp [cutAt]; omega), hAMem]
      exact writeBits_read _ _ _ j
    · exact hCRead
  refine ⟨c', ?_, cEnd, cPre, ?_, ?_, ?_⟩
  · exact (aRun.seq (abRun.within.seq cRun)).mono (by omega)
  · intro j hj
    exact (cBelow j hj).trans (aBelow j hj)
  · intro j hj
    have hCutEnd : cutAt + cutField.length ≤ j := by dsimp [cutAt]; omega
    change c.mem j = x.mem j
    rw [cAbove _ hCutEnd, hAMem,
      writeBits_after _ _ _ (by omega : P.output + headField.length ≤ j),
      writeBits_after _ _ _ (hHeadScratch.trans (by omega))]
  · intro j hh hc
    exact (Data.extend_regs_of_forall_ne c b j hc).trans
      ((Function.update_of_ne (Ne.symm (hc cutFieldEndReg)) ..).trans
        (Data.extend_regs_of_forall_ne a x j hh))

private theorem bodyClaim_exec {W : ℕ} (x : Data 68) (source scratch target : ℕ)
    (words : List ℕ) (hRead : ∀ j : Fin words.length, x.mem (source + j.val) = words[j.val])
    (hFit : ∀ j : Fin words.length, Fits W words[j.val])
    (hSource : source + words.length ≤ scratch)
    (hTarget : x.regs (cutBank cutFieldEndReg) = target)
    (hz : x.regs zeroWord = 0) (ho : x.regs unitWord = 1)
    (hInput : (x.comap claimBank).regs =
      (historyWordListInput x.mem source words.length scratch 0).regs) :
    let bits := encList encNat words
    let field := delimit bits
    scratch + bits.length ≤ target → Fits W (target + 1 + field.length) →
    ∃ y, ExecWithin W historyBodyClaimCode x y ((26 * W + 18) * words.length + 10) ∧
      y.mem = writeBits (writeBits (writeBits x.mem target [false]) scratch bits)
        (target + 1) field ∧
      y.regs (claimBank wordEnd) = target + 1 + field.length ∧
      ∀ j, (∀ i, claimBank i ≠ j) → y.regs j = x.regs j := by
  intro bits field hSep hOut
  let d := (x.write target 0).set (claimBank wordEnd) (target + 1)
  have hNext : Fits W (target + 1) := hOut.of_le (Nat.le_add_right ..)
  have hd := markerCode_exec x target hTarget hz ho hNext
  have hView : d.comap claimBank =
      historyWordListInput d.mem source words.length scratch (target + 1) := by
    rw [show d = (x.write target 0).set (claimBank wordEnd) (target + 1) from rfl,
      Data.comap_set claimBank.injective]
    apply Data.ext
    · rw [Data.set_regs]
      change Function.update (x.comap claimBank).regs wordEnd (target + 1) = _
      rw [hInput]
      exact wordSet ..
    · rfl
  have hSame (j : Fin words.length) : d.mem (source + j.val) = x.mem (source + j.val) := by
    change writeBits x.mem target [false] (source + j.val) = _
    exact writeBits_before _ _ _ (by have := j.isLt; omega)
  obtain ⟨e, he, hm, hp⟩ := wordField_exec d.mem source scratch (target + 1) words
    (fun j => (hSame j).trans (hRead j)) hFit hSource
    (hSep.trans (Nat.le_succ _)) hOut
  let out := e.extend claimBank d
  refine ⟨out, ?_, hm, ?_, ?_⟩
  · have h := hd.within.seq ((hView.symm ▸ he).rename claimBank.injective)
    exact h.mono (by omega)
  · exact (Data.extend_regs_of_eq claimBank.injective e d _ _ rfl).trans hp
  · intro j hj
    exact (Data.extend_regs_of_forall_ne e d j hj).trans
      (Function.update_of_ne (Ne.symm (hj wordEnd)) ..)

/-- The descriptor encoding after reading its raw table and fixed fields. -/
@[expose] noncomputable def rawHistoryBodyBits
    (heads programs : List ℕ) (cuts : Fin 9 → RawCut) (fixed : List Bool) : List Bool :=
  (delimit (encList encNat heads) ++ delimit (encPi RawCut.encoding cuts)) ++
    ([false] ++ delimit (encList encNat programs)) ++ fixed

/-- The existing body machine serializes any fitted resident cut table. -/
theorem write_raw_history_request_body {W : ℕ} (cuts : Fin 9 → RawCut)
    (mem : ℕ → ℕ) (P : HistoryBodyLayout) (heads programs : List ℕ) (fixed : List Bool)
    (hn : heads.length = 1936)
    (hOne : Fits W 1) (hMem : ∀ j, Fits W (mem j))
    (hHead : ∀ j : Fin heads.length, mem (P.head + j.val) = heads[j.val])
    (hCut : ∀ j : Fin 36, mem (P.cuts + j.val) = rawHistoryCutWord cuts j)
    (hCutFit : ∀ j : Fin 36, Fits W (rawHistoryCutWord cuts j))
    (hProg : ∀ j : Fin programs.length, mem (P.program + j.val) = programs[j.val])
    (hFixed : ∀ j : Fin fixed.length, mem (P.fixed + j.val) = fixed[j.val].toNat)
    (hHeadSrc : P.head + heads.length ≤ P.scratch) (hCutSrc : P.cuts + 36 ≤ P.scratch)
    (hProgSrc : P.program + programs.length ≤ P.scratch)
    (hFixedSrc : P.fixed + fixed.length ≤ P.scratch)
    (hCutScratch : P.scratch + (5 * W + 5) ≤ P.cutList)
    (hCutList : P.cutList + (encPi RawCut.encoding cuts).length
      ≤ P.output)
    (hHeadScratch : P.scratch + (encList encNat heads).length ≤ P.output)
    (hProgScratch : P.scratch + (encList encNat programs).length ≤ P.output)
    (hEnd : Fits W (P.output +
      (rawHistoryBodyBits heads programs cuts fixed).length)) :
    let body := rawHistoryBodyBits heads programs cuts fixed
    ∃ y, ExecWithin W historyBodyCode (historyBodyInput mem P programs.length fixed.length) y
        ((26 * W + 18) * (1936 + programs.length) + 9 * (157 * W + 189) + 7 * fixed.length + 27) ∧
      y.regs historyBodyEndReg = P.output + body.length ∧
      (∀ j : Fin body.length, y.mem (P.output + j.val) = (body[j.val]'j.isLt).toNat) ∧
      (∀ j < P.scratch, y.mem j = mem j) ∧
      (∀ j, P.output + body.length ≤ j → y.mem j = mem j) := by
  let headField := delimit (encList encNat heads)
  let cutBits := encPi RawCut.encoding cuts
  let cutField := delimit cutBits
  let programField := delimit (encList encNat programs)
  let pre := headField ++ cutField
  let claim := [false] ++ programField
  let beforeRow := pre ++ claim
  let x := historyBodyInput mem P programs.length fixed.length
  have xHead :
      x.comap headBank = historyWordListInput mem P.head heads.length P.scratch P.output := by
    rw [hn]
    apply Data.ext
    · funext i
      change (historyBodyInput mem P programs.length fixed.length).regs
        (Fin.castAdd 52 i) = _
      simp only [historyBodyInput, Fin.append_left]
    · rfl
  have xCut : x.comap cutBank = historyCutFieldInput mem P.cuts P.scratch P.cutList 0 := by
    apply Data.ext
    · funext i
      change (historyBodyInput mem P programs.length fixed.length).regs
        (Fin.natAdd 16 (Fin.castAdd 26 i)) = _
      simp only [historyBodyInput, Fin.append_right, Fin.append_left]
    · rfl
  have xClaim :
      x.comap claimBank = historyWordListInput mem P.program programs.length P.scratch 0 := by
    apply Data.ext
    · funext i
      change (historyBodyInput mem P programs.length fixed.length).regs
        (Fin.natAdd 16 (Fin.natAdd 26 (Fin.castAdd 10 i))) = _
      simp only [historyBodyInput, Fin.append_right, Fin.append_left]
    · rfl
  have xFixed : x.comap fixedBank = RequestHeaderTape.initial mem 0 fixed.length 0 P.fixed 0 := by
    apply Data.ext
    · funext i
      change (historyBodyInput mem P programs.length fixed.length).regs
        (Fin.natAdd 16 (Fin.natAdd 26 (Fin.natAdd 16 (Fin.castAdd 2 i)))) = _
      simp only [historyBodyInput, Fin.append_right, Fin.append_left]
    · rfl
  have hFull : Fits W (P.output + (beforeRow ++ fixed).length) := hEnd
  have hPreLen : pre.length = headField.length + cutField.length := List.length_append
  have hAllLengths : (beforeRow ++ fixed).length =
      pre.length + 1 + programField.length + fixed.length := by
    simp only [beforeRow, claim, List.length_append, List.length_singleton, Nat.add_assoc]
  have hPreFits : Fits W (P.output + pre.length) := hFull.of_le (by omega)
  obtain ⟨c', cRun, cEnd, cPre, cBelow, cAbove, cFrame⟩ :=
    bodyPrefix_exec cuts P heads x hOne (fun j => hMem j) hHead
      hCut hCutFit hHeadSrc hCutSrc hCutScratch hCutList hHeadScratch xHead xCut hPreFits
  let markerAt := P.output + pre.length
  let next := markerAt + 1
  have hz : c'.regs zeroWord = 0 := by
    rw [cFrame zeroWord (by decide) (by decide)]
    rfl
  have ho : c'.regs unitWord = 1 := by
    rw [cFrame unitWord (by decide) (by decide)]
    rfl
  have cClaim : (c'.comap claimBank).regs =
      (historyWordListInput c'.mem P.program programs.length P.scratch 0).regs := by
    trans (x.comap claimBank).regs
    · exact funext (fun j =>
        cFrame (claimBank j) (fun i => headClaim i j) (fun i => cutClaim i j))
    · rw [xClaim]
      rfl
  have cProgRead (j : Fin programs.length) : c'.mem (P.program + j.val) =
      (programs[j.val]'j.isLt) := by
    rw [cBelow _ (by have := j.isLt; omega)]
    exact hProg j
  have cProgFit (j : Fin programs.length) : Fits W (programs[j.val]'j.isLt) := by
    rw [← cProgRead j, cBelow _ (by have := j.isLt; omega)]
    exact hMem _
  have hProgEnds : Fits W (next + programField.length) := hFull.of_le (by
    dsimp only [next, markerAt]
    omega)
  obtain ⟨e', eRun, hEMem, hEEnd, eFrame⟩ :=
    bodyClaim_exec c' P.program P.scratch markerAt programs cProgRead cProgFit hProgSrc cEnd
      hz ho cClaim (hProgScratch.trans (Nat.le_add_right ..)) hProgEnds
  let rowAt := P.output + beforeRow.length
  have ep : e'.regs (claimBank wordEnd) = rowAt := by
    change e'.regs (claimBank wordEnd) = markerAt + 1 + programField.length at hEEnd
    rw [hEEnd]
    simp only [rowAt, beforeRow, claim, markerAt, List.length_append,
      List.length_singleton, Nat.add_assoc]
  let f := e'.set historyBodyEndReg rowAt
  have efRun : Exec W fixedLink e' f 1 := by
    change Exec W fixedLink e' (e'.set historyBodyEndReg rowAt) 1
    rw [← ep]
    exact Exec.copy
  have restFixed : (e'.comap fixedBank).regs = (x.comap fixedBank).regs := by
    funext j
    exact (eFrame (fixedBank j) (fun i => claimFixed i j)).trans
      (cFrame (fixedBank j) (fun i => headFixed i j) (fun i => cutFixed i j))
  have fFixed :
      f.comap fixedBank = RequestHeaderTape.initial e'.mem rowAt fixed.length 0 P.fixed 0 := by
    rw [show f = e'.set (fixedBank endReg) rowAt from rfl, Data.comap_set fixedBank.injective]
    apply Data.ext
    · rw [Data.set_regs, restFixed, xFixed]
      exact copySet ..
    · rfl
  have eBelow (j : ℕ) (hj : j < P.scratch) : e'.mem j = mem j := by
    rw [hEMem, writeBits_before _ _ _ (by dsimp [markerAt]; omega),
      writeBits_before _ _ _ hj, writeBits_before _ _ _ (by dsimp [markerAt]; omega)]
    exact cBelow j hj
  have fRead (j : Fin fixed.length) : e'.mem (P.fixed + j.val) = (fixed[j.val]'j.isLt).toNat := by
    rw [eBelow _ (by have := j.isLt; omega)]
    exact hFixed j
  have hRowEnds : Fits W (rowAt + fixed.length) := by
    dsimp only [rowAt]
    rw [Nat.add_assoc, ← List.length_append]
    exact hFull
  obtain ⟨g, hg, hGMem, hGEnd⟩ := copyBitsCode_exec e'.mem rowAt P.fixed fixed fRead
    (by dsimp [rowAt]; omega) hRowEnds
  let out := g.extend fixedBank f
  have outRun := (fFixed.symm ▸ hg).rename fixedBank.injective
  have ePrefix : ∀ j : Fin beforeRow.length, e'.mem (P.output + j.val) =
      (beforeRow[j.val]'j.isLt).toNat := by
    apply append_read
    · intro j
      have hJ := j.isLt
      rw [hEMem, writeBits_before _ _ _ (by dsimp [markerAt]; omega),
        writeBits_after _ _ _ (hProgScratch.trans (Nat.le_add_right ..)),
        writeBits_before _ _ _ (by dsimp [markerAt]; omega)]
      exact cPre j
    · have hm : e'.mem = writeBits (writeBits (writeBits c'.mem markerAt [false]) P.scratch
          (encList encNat programs)) (markerAt + 1) programField := hEMem
      apply append_read
      · intro j
        fin_cases j
        change e'.mem markerAt = 0
        rw [hm, writeBits_before _ _ _ (by omega : markerAt < markerAt + 1),
          writeBits_after _ _ _ (hProgScratch.trans (Nat.le_add_right ..))]
        exact writeBits_read _ _ _ 0
      · intro j
        rw [hm]
        exact writeBits_read _ _ _ j
  have outBits : ∀ j : Fin (beforeRow ++ fixed).length,
      out.mem (P.output + j.val) = ((beforeRow ++ fixed)[j.val]'j.isLt).toNat := by
    apply append_read
    · intro j
      change g.mem _ = _
      rw [hGMem, writeBits_before _ _ _ (by have := j.isLt; dsimp [rowAt]; omega)]
      exact ePrefix j
    · intro j
      change g.mem _ = _
      rw [hGMem]
      exact writeBits_read _ _ _ j
  have total := cRun.seq (eRun.seq (efRun.within.seq outRun.within))
  refine ⟨out, ?_, ?_, outBits, ?_, ?_⟩
  · apply total.mono
    rw [hn]
    simp only [Nat.mul_add]
    omega
  · rw [show historyBodyEndReg = fixedBank endReg from rfl,
      Data.extend_regs_of_eq fixedBank.injective g f _ _ rfl, hGEnd]
    change rowAt + fixed.length = P.output + (beforeRow ++ fixed).length
    simp only [rowAt, List.length_append, Nat.add_assoc]
  · intro j hj
    change g.mem j = mem j
    rw [hGMem, writeBits_before _ _ _ (by dsimp [rowAt]; omega)]
    exact eBelow j hj
  · intro j hj
    change P.output + (beforeRow ++ fixed).length ≤ j at hj
    have hRow : rowAt + fixed.length ≤ j := by
      simpa only [rowAt, List.length_append, Nat.add_assoc] using hj
    have hProgram : markerAt + 1 + programField.length ≤ j := by
      rw [hAllLengths] at hj
      exact (Nat.le_add_right _ fixed.length).trans (by
        simpa only [markerAt, Nat.add_assoc] using hj)
    have hMarker : markerAt ≤ j := by omega
    change g.mem j = mem j
    rw [hGMem, writeBits_after _ _ _ hRow, hEMem, writeBits_after _ _ _ hProgram,
      writeBits_after _ _ _ (hProgScratch.trans (by omega)),
      writeBits_after _ _ _ (by simpa only [List.length_singleton] using
        (show markerAt + 1 ≤ j by omega))]
    exact cAbove j hMarker

private theorem reindexRead (mem : ℕ → ℕ) (base : ℕ) {xs ys : List Bool} (he : xs = ys)
    (h : ∀ j : Fin ys.length, mem (base + j.val) = (ys[j.val]'j.isLt).toNat) :
    ∀ j : Fin xs.length, mem (base + j.val) = (xs[j.val]'j.isLt).toNat := by
  cases he
  exact h

-- Project the fixed head and the four register banks without truncating reduction.
/-- The physical descriptor body from its original native word arrays, cut table
and fixed bit tape. All scratch lies below the output and all source tapes survive. -/
theorem write_history_request_body {h low r k w hidden W : ℕ}
    (head : Fin 1936 → ℕ) (start : RowAdjacency.Row r k)
    (p : List (Jobs.Instruction .exact r))
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ)
    (mem : ℕ → ℕ) (P : HistoryBodyLayout)
    (hOne : Fits W 1) (hMem : ∀ j, Fits W (mem j))
    (hExtent : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden))
    (hHead : ∀ j : Fin 1936, mem (P.head + j.val) = head j)
    (hCut : ∀ j : Fin 36, mem (P.cuts + j.val) = historyCutWord cuts literalWords j)
    (hProg : ∀ j : Fin (ProgramTape.words p).length,
      mem (P.program + j.val) = (ProgramTape.words p)[j.val])
    (hFixed : ∀ j : Fin ((r + 2) * k + (w + 1)),
      mem (P.fixed + j.val) = (BucketLiterals.fixedWord w start j).toNat)
    (hHeadSrc : P.head + 1936 ≤ P.scratch) (hCutSrc : P.cuts + 36 ≤ P.scratch)
    (hProgSrc : P.program + (ProgramTape.words p).length ≤ P.scratch)
    (hFixedSrc : P.fixed + ((r + 2) * k + (w + 1)) ≤ P.scratch)
    (hCutScratch : P.scratch + (5 * W + 5) ≤ P.cutList)
    (hCutList : P.cutList + (encPi RawCut.encoding (historyRequestCuts cuts literalWords)).length
      ≤ P.output)
    (hHeadScratch : P.scratch + (encList encNat (List.ofFn head)).length ≤ P.output)
    (hProgScratch : P.scratch + (encList encNat (ProgramTape.words p)).length ≤ P.output)
    (hEnd : Fits W (P.output + (historyRequestBody head start p cuts literalWords).length)) :
    let body := historyRequestBody head start p cuts literalWords
    let n := (ProgramTape.words p).length
    let fixedSize := (r + 2) * k + (w + 1)
    ∃ y, ExecWithin W historyBodyCode (historyBodyInput mem P n fixedSize) y
        ((26 * W + 18) * (1936 + n) + 9 * (157 * W + 189) + 7 * fixedSize + 27) ∧
      y.regs historyBodyEndReg = P.output + body.length ∧
      (∀ j : Fin body.length, y.mem (P.output + j.val) = (body[j.val]'j.isLt).toNat) ∧
      (∀ j < P.scratch, y.mem j = mem j) ∧
      (∀ j, P.output + body.length ≤ j → y.mem j = mem j) := by
  obtain ⟨heads, hHeads⟩ : ∃ l : List ℕ, List.ofFn head = l := ⟨_, rfl⟩
  rw [hHeads] at hHeadScratch
  let programs := ProgramTape.words p
  obtain ⟨fixed, hFixeds⟩ :
      ∃ l : List Bool, List.ofFn (BucketLiterals.fixedWord w start) = l := ⟨_, rfl⟩
  have hn : heads.length = 1936 := hHeads ▸ List.length_ofFn
  have hf : fixed.length = (r + 2) * k + (w + 1) := hFixeds ▸ List.length_ofFn
  have hEq : historyRequestBody head start p cuts literalWords =
      rawHistoryBodyBits heads programs (historyRequestCuts cuts literalWords) fixed := by
    rw [historyRequestBody_eq_fields, hHeads, hFixeds]
    simp only [rawHistoryBodyBits, programs, List.append_assoc]
    rfl
  have hHeadRead (j : Fin heads.length) : mem (P.head + j.val) = (heads[j.val]'j.isLt) := by
    have hj := hHead ⟨j.val, hn ▸ j.isLt⟩
    subst hHeads
    simpa only [List.getElem_ofFn] using hj
  have hFixedRead (j : Fin fixed.length) :
      mem (P.fixed + j.val) = (fixed[j.val]'j.isLt).toNat := by
    have hj := hFixed ⟨j.val, hf ▸ j.isLt⟩
    subst hFixeds
    simpa only [List.getElem_ofFn] using hj
  obtain ⟨y, hy, hp, hr, hm, hu⟩ :=
    write_raw_history_request_body (historyRequestCuts cuts literalWords) mem P heads programs fixed
      hn hOne hMem hHeadRead hCut (historyCutWord_fits cuts literalWords hOne hExtent)
      hProg hFixedRead (hn.symm ▸ hHeadSrc) hCutSrc hProgSrc
      (hf.symm ▸ hFixedSrc) hCutScratch hCutList hHeadScratch hProgScratch (hEq ▸ hEnd)
  rw [hf] at hy
  exact ⟨y, hy, hp.trans ((congrArg (fun bs : List Bool => P.output + bs.length) hEq).symm),
    reindexRead y.mem P.output hEq hr, hm, fun j hj => hu j (hEq ▸ hj)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
