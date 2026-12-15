/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketCutTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.WordRAM.SymbolicExec
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketCutTape

/-! # Native assembly of the nine history cut list elements -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket

open Jobs Turing.MultiTapeTM
open Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput

private abbrev recordBank : Fin 8 ↪ Fin 18 := Fin.castAddEmb 10
private abbrev wrapBank : Fin 8 ↪ Fin 18 :=
  (Fin.addNatEmb 8).trans (Fin.castAddEmb 2)

private abbrev sourceBase : Fin 18 := 16
private abbrev scratchBase : Fin 18 := 17

/-- The live destination follows the last encoded cut. -/
abbrev cutListEndReg : Fin 18 := 8

private def cutSetup (i : Fin 9) : Code .exact 18 :=
  .seq (.op (.copy 0 scratchBase)) <|
  .seq (.op (.const 1 0)) <|
  .seq (.op (.const 2 0)) <|
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 4 (4 * i.val))) <|
  .seq (.op (.exactBin .add 4 sourceBase 4)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 1)) <|
  .seq (.op (.const 7 0)) <|
  .seq (.op (.const 9 0)) <|
  .seq (.op (.const 10 0)) <|
  .seq (.op (.const 11 0)) <|
  .seq (.op (.copy 12 scratchBase)) <|
  .seq (.op (.const 13 0)) <|
  .seq (.op (.const 14 1)) (.op (.const 15 0))

private def cutReady (x : Data 18) (i : Fin 9) : Data 18 :=
  ⟨![x.regs scratchBase, 0, 0, 0, x.regs sourceBase + 4 * i.val, 0, 1, 0,
    x.regs cutListEndReg, 0, 0, 0, x.regs scratchBase, 0, 1, 0,
    x.regs sourceBase, x.regs scratchBase], x.mem⟩

private theorem cutSetup_exec {W : ℕ} (x : Data 18) (i : Fin 9)
    (hOne : Fits W 1) (hSource : Fits W (x.regs sourceBase + 4 * i.val)) :
    Exec W (cutSetup i) x (cutReady x i) 16 := by
  have hOffset : Fits W (4 * i.val) := hSource.of_le (Nat.le_add_left ..)
  have hZero := fits_zero W
  wram_exec [cutSetup, hOne, hOffset, hSource, hZero]
  apply Data.ext
  · funext j
    fin_cases j <;> rfl
  · rfl

private def cutStep (i : Fin 9) : Code .exact 18 :=
  .seq (cutSetup i) (wrappedHistoryCutCode recordBank wrapBank)

private def cutSteps : List (Fin 9) → Code .exact 18
  | [] => .op (.copy sourceBase sourceBase)
  | i :: is => .seq (cutStep i) (cutSteps is)

private theorem writeBits_after (mem : ℕ → ℕ) (dst : ℕ) (bits : List Bool) {j : ℕ}
    (hj : dst + bits.length ≤ j) : RequestHeaderTape.writeBits mem dst bits j = mem j := by
  unfold RequestHeaderTape.writeBits
  apply writeWords_of_not_owns
  simp only [Block.Owns]
  omega

/-- The four scalar words per resident raw cut in the descriptor's fixed row order. -/
@[expose] def rawHistoryCutWord (cuts : Fin 9 → RawCut) (j : Fin 36) : ℕ :=
  let c := cuts ⟨j.val / 4, by omega⟩
  (![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) ⟨j.val % 4, by omega⟩

private def rawSlot (i : Fin 9) (j : Fin 4) : Fin 36 := ⟨4 * i.val + j.val, by omega⟩

private theorem rawHistoryCutWord_slot (cuts : Fin 9 → RawCut) (i : Fin 9) (j : Fin 4) :
    let c := cuts i
    rawHistoryCutWord cuts (rawSlot i j) =
      (![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) j := by
  have row : (⟨(rawSlot i j).val / 4, by omega⟩ : Fin 9) = i := Fin.ext (by
    dsimp [rawSlot]
    omega)
  have column : (⟨(rawSlot i j).val % 4, by omega⟩ : Fin 4) = j := Fin.ext (by
    dsimp [rawSlot]
    omega)
  unfold rawHistoryCutWord
  rw [row, column]

private theorem raw_cut_field_fit {W : ℕ} (cuts : Fin 9 → RawCut) (i : Fin 9)
    (fit : ∀ j : Fin 36, Fits W (rawHistoryCutWord cuts j)) (j : Fin 4) :
    let c := cuts i
    Fits W ((![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) j) :=
  by
    intro c
    simpa only [rawHistoryCutWord_slot] using fit (rawSlot i j)

private theorem raw_cut_field_bounds {W : ℕ} (cuts : Fin 9 → RawCut) (i : Fin 9)
    (fit : ∀ j : Fin 36, Fits W (rawHistoryCutWord cuts j)) :
    let c := cuts i
    let raw := (RawCut.encoding c).length
    raw ≤ 5 * W + 5 ∧
      8 * (c.start.bits.length + c.length.bits.length) + 6 * c.padding.bits.length + 24 +
        1 + (9 * raw + 4) ≤ 67 * W + 74 := by
  let c := cuts i
  have hS : Fits W c.start := raw_cut_field_fit cuts i fit 1
  have hL : Fits W c.length := raw_cut_field_fit cuts i fit 2
  have hP : Fits W c.padding := raw_cut_field_fit cuts i fit 3
  have length := RawCut.encoding_length c hS hL hP
  have ticks := RequestHeaderTape.cutRecordTicks_le hS hL hP
  refine ⟨length, ?_⟩
  change 8 * (c.start.bits.length + c.length.bits.length) + 6 * c.padding.bits.length + 24 +
    1 + (9 * (RawCut.encoding c).length + 4) ≤ 67 * W + 74
  omega

private theorem wrap_raw_history_cut {W regs : ℕ} (cuts : Fin 9 → RawCut)
    (base scratch target : ℕ) (x : Data regs) (i : Fin 9)
    (record wrap : Fin 8 ↪ Fin regs) (disjoint : ∀ u v, record u ≠ wrap v)
    (fit : ∀ j : Fin 36, Fits W (rawHistoryCutWord cuts j))
    (read : ∀ j : Fin 36, x.mem (base + j.val) = rawHistoryCutWord cuts j)
    (table : base + 36 ≤ scratch)
    (recordAt : x.comap record = RequestHeaderTape.cutRecordInput x.mem scratch (base + 4 * i.val))
    (wrapAt : x.comap wrap = RequestHeaderTape.initial x.mem target 0 0 scratch 0) :
    let c := cuts i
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
  intro c bits field apart room
  have row (j : Fin 4) : x.mem (base + 4 * i.val + j.val) =
      (![c.hidden.toNat, c.start, c.length, c.padding] : Fin 4 → ℕ) j :=
    (congrArg x.mem (Nat.add_assoc base ..)).trans
      ((read (rawSlot i j)).trans (rawHistoryCutWord_slot cuts i j))
  have fields := raw_cut_field_fit cuts i fit
  have recordRoom : Fits W (scratch + bits.length) := room.of_le (by omega)
  have image : RequestHeaderTape.cutRecordBits c.hidden c.start c.length c.padding = bits :=
    cutRecordBits_eq_encoding c
  have hBase : base + 4 * i.val + 4 ≤ scratch := by have := i.isLt; omega
  have run := RequestHeaderTape.cutRecordCode_exec x.mem scratch (base + 4 * i.val)
    c.hidden c.start c.length c.padding (row 0) (row 1) (row 2) (row 3)
    (fields 1) (fields 2) (fields 3) hBase (image.symm ▸ recordRoom)
  rw [image] at run
  obtain ⟨a, ha, hm, hp⟩ := run
  unfold wrappedHistoryCutCode
  exact RequestHeaderTape.wrapWrittenCode_exec RequestHeaderTape.cutRecordCode
    record wrap disjoint x scratch target 0 bits apart room wrapAt
    ⟨a, recordAt.symm ▸ ha, hm, hp⟩

private theorem cutSteps_exec {W : ℕ}
    (cuts : Fin 9 → RawCut)
    (is : List (Fin 9)) (x : Data 18) (hOne : Fits W 1)
    (hFit : ∀ j : Fin 36, Fits W (rawHistoryCutWord cuts j))
    (hTable : x.regs sourceBase + 36 ≤ x.regs scratchBase)
    (hScratch : x.regs scratchBase + (5 * W + 5) ≤ x.regs cutListEndReg)
    (hRead : ∀ j : Fin 36, x.mem (x.regs sourceBase + j.val) = rawHistoryCutWord cuts j) :
    let bits := Cslib.Encoding.encList RawCut.encoding
      (is.map cuts)
    Fits W (x.regs cutListEndReg + bits.length) →
    ∃ y, ExecWithin W (cutSteps is) x y ((67 * W + 90) * is.length + 1) ∧
      y.regs sourceBase = x.regs sourceBase ∧ y.regs scratchBase = x.regs scratchBase ∧
      y.regs cutListEndReg = x.regs cutListEndReg + bits.length ∧
      (∀ j : Fin bits.length, y.mem (x.regs cutListEndReg + j.val) = bits[j.val].toNat) ∧
      (∀ j < x.regs scratchBase, y.mem j = x.mem j) ∧
      (∀ j, x.regs scratchBase + (5 * W + 5) ≤ j → j < x.regs cutListEndReg →
        y.mem j = x.mem j) ∧
      (∀ j, x.regs cutListEndReg + bits.length ≤ j → y.mem j = x.mem j) := by
  induction is generalizing x with
  | nil =>
    intro bits _
    exact ⟨x, ⟨1, by simp, Exec.copy_self⟩, rfl, rfl, rfl, (fun j => Fin.elim0 j),
      (fun _ _ => rfl), (fun _ _ _ => rfl), (fun _ _ => rfl)⟩
  | cons i is ih =>
    intro bits hEnd
    let base := x.regs sourceBase
    let scratch := x.regs scratchBase
    let target := x.regs cutListEndReg
    let c := cuts i
    let raw := RawCut.encoding c
    let field := Cslib.Encoding.delimit raw
    let tail := Cslib.Encoding.encList RawCut.encoding
      (is.map cuts)
    have hBits : bits = field ++ tail := rfl
    have hCap : Fits W (base + 4 * i.val) := hEnd.of_le (by
      have hi := i.isLt
      change base + 36 ≤ scratch at hTable
      change scratch + (5 * W + 5) ≤ target at hScratch
      change target + bits.length < 2 ^ W at hEnd
      change base + 4 * i.val ≤ target + bits.length
      omega)
    let a := cutReady x i
    have ha := cutSetup_exec x i hOne hCap
    have eRecord : a.comap recordBank =
        RequestHeaderTape.cutRecordInput a.mem scratch (base + 4 * i.val) := by
      apply Data.ext
      · funext j
        fin_cases j <;> rfl
      · rfl
    have eWrap : a.comap wrapBank = RequestHeaderTape.initial a.mem target 0 0 scratch 0 := by
      apply Data.ext
      · funext j
        fin_cases j <;> rfl
      · rfl
    have hLE : Fits W (target + field.length) := hEnd.of_le (by
      rw [hBits, List.length_append]
      exact Nat.add_le_add_left (Nat.le_add_right ..) _)
    obtain ⟨hRaw, hTick⟩ := raw_cut_field_bounds cuts i hFit
    change raw.length ≤ 5 * W + 5 at hRaw
    have hRoom : scratch + raw.length ≤ target := by
      change scratch + (5 * W + 5) ≤ target at hScratch
      exact (Nat.add_le_add_left hRaw scratch).trans hScratch
    obtain ⟨b, hb, hMem, hPos, hRegs⟩ := wrap_raw_history_cut cuts
      base scratch target a i recordBank wrapBank (by decide) hFit hRead hTable
      eRecord eWrap hRoom hLE
    have hBase : b.regs sourceBase = base := hRegs sourceBase (by decide) (by decide)
    have hScratch' : b.regs scratchBase = scratch := hRegs scratchBase (by decide) (by decide)
    have hBelow (j : ℕ) (hj : j < scratch) : b.mem j = x.mem j := by
      rw [hMem, RequestHeaderTape.writeBits_before _ _ _ (by omega : j < target),
        RequestHeaderTape.writeBits_before _ _ _ hj]
      rfl
    have hGap (j : ℕ) (hj₁ : scratch + (5 * W + 5) ≤ j) (hj₂ : j < target) :
        b.mem j = x.mem j := by
      rw [hMem, RequestHeaderTape.writeBits_before _ _ _ hj₂,
        writeBits_after _ _ _ ((Nat.add_le_add_left hRaw scratch).trans hj₁)]
      rfl
    have hAfter (j : ℕ) (hj : target + field.length ≤ j) : b.mem j = x.mem j := by
      rw [hMem, writeBits_after _ _ _ hj,
        writeBits_after _ _ _ (hRoom.trans ((Nat.le_add_right ..).trans hj))]
      rfl
    have hReadB (j : Fin 36) :
        b.mem (b.regs sourceBase + j.val) = rawHistoryCutWord cuts j := by
      rw [hBase, hBelow _ (by have := j.isLt; omega)]
      exact hRead j
    change b.regs cutListEndReg = target + field.length at hPos
    have hEndB : Fits W (b.regs cutListEndReg + tail.length) := by
      rw [hPos, Nat.add_assoc, ← List.length_append, ← hBits]
      exact hEnd
    have hTableB : b.regs sourceBase + 36 ≤ b.regs scratchBase := by
      rw [hBase, hScratch']
      exact hTable
    have hScratchB : b.regs scratchBase + (5 * W + 5) ≤ b.regs cutListEndReg := by
      rw [hScratch', hPos]
      exact hScratch.trans (Nat.le_add_right ..)
    obtain ⟨y, hy, hyBase, hyScratch, hyPos, hyBits, hyBelow, hyGap, hyAfter⟩ :=
      ih b hTableB hScratchB hReadB hEndB
    rw [hBase] at hyBase
    rw [hScratch'] at hyScratch hyBelow hyGap
    rw [hPos] at hyPos hyBits hyGap hyAfter
    have hyEnd : y.regs cutListEndReg = target + bits.length := by
      rw [hyPos, Nat.add_assoc, ← List.length_append, ← hBits]
    refine ⟨y, ?_, hyBase, hyScratch, hyEnd, ?_, ?_, ?_, ?_⟩
    · refine ((ha.seq hb).within.seq hy).mono ?_
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · intro j
      by_cases hj : j.val < field.length
      · have h := hyGap (target + j.val) (by omega) (by omega)
        rw [h, hMem, RequestHeaderTape.writeBits_read _ _ _ ⟨j.val, hj⟩]
        congr 1
        exact (List.getElem_append_left hj).symm
      · have jt : j.val - field.length < tail.length := by
          have hLenBits : bits.length = field.length + tail.length := by
            rw [hBits, List.length_append]
          have e := j.isLt.trans_le hLenBits.le
          omega
        let k : Fin tail.length := ⟨j.val - field.length, jt⟩
        rw [show target + j.val = target + field.length + k.val by dsimp [k]; omega, hyBits k]
        congr 1
        exact (List.getElem_append_right (Nat.le_of_not_lt hj)).symm
    · intro j hj
      exact (hyBelow j hj).trans (hBelow j hj)
    · intro j hj₁ hj₂
      exact (hyGap j hj₁ (by omega)).trans (hGap j hj₁ hj₂)
    · intro j hj
      have hj' : target + field.length + tail.length ≤ j := by
        rw [Nat.add_assoc, ← List.length_append, ← hBits]
        exact hj
      exact (hyAfter j hj').trans (hAfter j (by omega))

private noncomputable def cutOrder : List (Fin 9) :=
  List.ofFn (Fintype.equivFin (Fin 9)).symm

/-- The fixed native program uses the index order of the actual finite-family encoding. -/
noncomputable def historyCutListCode : Code .exact 18 := cutSteps cutOrder

/-- Initialize the table address, common raw scratch address and live cut-list destination. -/
@[expose] def historyCutListInput (mem : ℕ → ℕ) (base scratch target : ℕ) : Data 18 :=
  ⟨![0, 0, 0, 0, 0, 0, 0, 0, target, 0, 0, 0, 0, 0, 0, 0, base, scratch], mem⟩

/-- Native serialization of all nine cuts in precisely the order of `encPi`. -/
theorem write_raw_history_cut_list {W : ℕ} (cuts : Fin 9 → RawCut)
    (mem : ℕ → ℕ) (base scratch target : ℕ)
    (hOne : Fits W 1)
    (hFit : ∀ j : Fin 36, Fits W (rawHistoryCutWord cuts j))
    (hTable : base + 36 ≤ scratch) (hScratch : scratch + (5 * W + 5) ≤ target)
    (hRead : ∀ j : Fin 36, mem (base + j.val) = rawHistoryCutWord cuts j) :
    let bits := encPi RawCut.encoding cuts
    Fits W (target + bits.length) →
    ∃ y, ExecWithin W historyCutListCode (historyCutListInput mem base scratch target) y
        (9 * (67 * W + 90) + 1) ∧ y.regs cutListEndReg = target + bits.length ∧
      (∀ j : Fin bits.length, y.mem (target + j.val) = bits[j.val].toNat) ∧
      (∀ j < scratch, y.mem j = mem j) ∧
      (∀ j, scratch + (5 * W + 5) ≤ j → j < target → y.mem j = mem j) ∧
      (∀ j, target + bits.length ≤ j → y.mem j = mem j) := by
  intro bits hEnd
  have he : Cslib.Encoding.encList RawCut.encoding
      (cutOrder.map cuts) = bits := by
    simp only [cutOrder, List.map_ofFn, Function.comp_def, bits, encPi_apply]
  obtain ⟨y, hy, _, _, hp, hr, hl, hg, hh⟩ :=
    cutSteps_exec cuts cutOrder (historyCutListInput mem base scratch target)
      hOne hFit hTable hScratch hRead (he.symm ▸ hEnd)
  simp only [cutOrder, List.map_ofFn, Function.comp_def, ← encPi_apply] at hp hr hh
  have hLen : cutOrder.length = 9 := List.length_ofFn
  exact ⟨y, by simpa only [historyCutListCode, hLen, Nat.mul_comm 9] using hy, hp, hr, hl, hg, hh⟩

/-- Native serialization of all nine cuts in precisely the order of `encPi`. -/
theorem write_history_cut_list {h low r k w hidden W : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ)
    (mem : ℕ → ℕ) (base scratch target : ℕ)
    (hOne : Fits W 1)
    (hExtent : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden))
    (hTable : base + 36 ≤ scratch) (hScratch : scratch + (5 * W + 5) ≤ target)
    (hRead : ∀ j : Fin 36, mem (base + j.val) = historyCutWord cuts literalWords j) :
    let bits := encPi RawCut.encoding (historyRequestCuts cuts literalWords)
    Fits W (target + bits.length) →
    ∃ y, ExecWithin W historyCutListCode (historyCutListInput mem base scratch target) y
        (9 * (67 * W + 90) + 1) ∧ y.regs cutListEndReg = target + bits.length ∧
      (∀ j : Fin bits.length, y.mem (target + j.val) = bits[j.val].toNat) ∧
      (∀ j < scratch, y.mem j = mem j) ∧
      (∀ j, scratch + (5 * W + 5) ≤ j → j < target → y.mem j = mem j) ∧
      (∀ j, target + bits.length ≤ j → y.mem j = mem j) :=
  write_raw_history_cut_list (historyRequestCuts cuts literalWords) mem base scratch target
    hOne (historyCutWord_fits cuts literalWords hOne hExtent) hTable hScratch hRead

private abbrev listBank : Fin 18 ↪ Fin 26 := Fin.castAddEmb 8
private abbrev fieldBank : Fin 8 ↪ Fin 26 := Fin.natAddEmb 18

/-- The live destination after the complete cut field, including its delimiter. -/
abbrev cutFieldEndReg : Fin 26 := 18

/-- Write the nine native list elements, then delimit the exact resulting span. -/
noncomputable def historyCutFieldCode : Code .exact 26 :=
  RequestHeaderTape.wrapWrittenAtCode historyCutListCode cutListEndReg listBank fieldBank

/-- Start the cut-list producer and the outer delimiter pass in disjoint native banks. -/
@[expose] def historyCutFieldInput (mem : ℕ → ℕ) (base scratch listBase target : ℕ) : Data 26 :=
  ⟨Fin.append (historyCutListInput mem base scratch listBase).regs
    (RequestHeaderTape.initial mem target 0 0 listBase 0).regs, mem⟩

/-- The exact cut tape is enough to produce the complete delimited cut field.
The list bank and the wrapping bank communicate through the actual physical endpoint. -/
theorem write_raw_history_cut_field_list {W : ℕ} (cuts : Fin 9 → RawCut)
    (mem : ℕ → ℕ) (base scratch listBase target : ℕ)
    (hOne : Fits W 1)
    (hFit : ∀ j : Fin 36, Fits W (rawHistoryCutWord cuts j))
    (hTable : base + 36 ≤ scratch) (hRaw : scratch + (5 * W + 5) ≤ listBase)
    (hRead : ∀ j : Fin 36, mem (base + j.val) = rawHistoryCutWord cuts j) :
    let bits := encPi RawCut.encoding cuts
    let field := Cslib.Encoding.delimit bits
    listBase + bits.length ≤ target → Fits W (target + field.length) →
    ∃ y, ExecWithin W historyCutFieldCode (historyCutFieldInput mem base scratch listBase target) y
        (9 * (157 * W + 189) + 6) ∧
      y.regs cutFieldEndReg = target + field.length ∧
      (∀ j : Fin field.length, y.mem (target + j.val) = field[j.val].toNat) ∧
      (∀ j < scratch, y.mem j = mem j) ∧
      (∀ j, scratch + (5 * W + 5) ≤ j → j < listBase → y.mem j = mem j) ∧
      (∀ j, listBase + bits.length ≤ j → j < target → y.mem j = mem j) ∧
      (∀ j, target + field.length ≤ j → y.mem j = mem j) := by
  intro bits field hSep hEnd
  let x := historyCutFieldInput mem base scratch listBase target
  have xList : x.comap listBank = historyCutListInput mem base scratch listBase := by
    apply Data.ext
    · funext j
      exact Fin.append_left ..
    · rfl
  have xWrap : x.comap fieldBank = RequestHeaderTape.initial mem target 0 0 listBase 0 := by
    apply Data.ext
    · funext j
      exact Fin.append_right ..
    · rfl
  have hList : Fits W (listBase + bits.length) := hEnd.of_le (by omega)
  obtain ⟨a, ⟨t, ht, hA⟩, hPtr, hBits, hBelow, hGap, hAfter⟩ :=
    write_raw_history_cut_list cuts mem base scratch listBase
      hOne hFit hTable hRaw hRead hList
  obtain ⟨b, hb, hm, hp, _⟩ :=
    RequestHeaderTape.wrapWrittenAtCode_exec historyCutListCode cutListEndReg listBank fieldBank
      (by decide) x a listBase target 0 bits hSep hEnd xWrap (xList.symm ▸ hA) hBits hPtr
  have hBound : bits.length ≤ 9 * (10 * W + 11) := by
    have h := length_encPi_le RawCut.encoding cuts
      (fun i => (raw_cut_field_bounds cuts i hFit).1)
    change bits.length ≤ 9 * (2 * (5 * W + 5) + 1) at h
    omega
  refine ⟨b, hb.within.mono (by omega), hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hm]
    exact RequestHeaderTape.writeBits_read a.mem target field j
  · intro j hj
    rw [hm, RequestHeaderTape.writeBits_before _ _ _ (by omega : j < target)]
    exact hBelow j hj
  · intro j hj₁ hj₂
    rw [hm, RequestHeaderTape.writeBits_before _ _ _ (by omega : j < target)]
    exact hGap j hj₁ hj₂
  · intro j hj₁ hj₂
    rw [hm, RequestHeaderTape.writeBits_before _ _ _ hj₂]
    exact hAfter j hj₁
  · intro j hj
    rw [hm, writeBits_after _ _ _ hj]
    exact hAfter j ((hSep.trans (Nat.le_add_right ..)).trans hj)

/-- The exact cut tape is enough to produce the complete delimited cut field.
The list bank and the wrapping bank communicate through the actual physical endpoint. -/
theorem write_history_cut_field_list {h low r k w hidden W : ℕ}
    (cuts : Fin 4 → Slice hidden (inputPortSize h low r k w)) (literalWords : ℕ)
    (mem : ℕ → ℕ) (base scratch listBase target : ℕ)
    (hOne : Fits W 1)
    (hExtent : Fits W ((r + 2) * k + (w + 1) + literalWords * w + hidden))
    (hTable : base + 36 ≤ scratch) (hRaw : scratch + (5 * W + 5) ≤ listBase)
    (hRead : ∀ j : Fin 36, mem (base + j.val) = historyCutWord cuts literalWords j) :
    let bits := encPi RawCut.encoding (historyRequestCuts cuts literalWords)
    let field := Cslib.Encoding.delimit bits
    listBase + bits.length ≤ target → Fits W (target + field.length) →
    ∃ y, ExecWithin W historyCutFieldCode (historyCutFieldInput mem base scratch listBase target) y
        (9 * (157 * W + 189) + 6) ∧
      y.regs cutFieldEndReg = target + field.length ∧
      (∀ j : Fin field.length, y.mem (target + j.val) = field[j.val].toNat) ∧
      (∀ j < scratch, y.mem j = mem j) ∧
      (∀ j, scratch + (5 * W + 5) ≤ j → j < listBase → y.mem j = mem j) ∧
      (∀ j, listBase + bits.length ≤ j → j < target → y.mem j = mem j) ∧
      (∀ j, target + field.length ≤ j → y.mem j = mem j) :=
  write_raw_history_cut_field_list (historyRequestCuts cuts literalWords) mem base scratch
    listBase target hOne (historyCutWord_fits cuts literalWords hOne hExtent) hTable hRaw hRead

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
