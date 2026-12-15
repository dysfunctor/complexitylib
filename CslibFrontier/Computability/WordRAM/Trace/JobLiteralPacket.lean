/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyDelimitedLiteralIssue
import all CslibFrontier.Computability.WordRAM.Trace.JobIssuance
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Native issue of a complete header and cropped literal packet -/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.LiteralPacket

open BinaryChoice WordEmitter Compiler.Butterfly.LiteralSlices

/-- The word parameters immediately after the bit header, in read order. -/
structure Args where
  /-- Number of active words in the original input. -/
  length : ℕ
  /-- The public word size. -/
  width : ℕ
  /-- Start of the physical bucket in the padded grid. -/
  base : ℕ
  /-- Bucket size in rows. -/
  size : ℕ
  /-- First non-padding position of the full description. -/
  pad : ℕ
  /-- Physical start of the description. -/
  source : ℕ

/-- The caller places these words after the metadata frame. -/
def Args.image (a : Args) : Fin 6 → ℕ :=
  ![a.length, a.width, a.base, a.size, a.pad, a.source]

/-- Registers that start the one-bit-per-cell metadata reader. -/
def initial (mem : ℕ → ℕ) (src header : ℕ) : Data 8 :=
  ⟨![0, 1, src, header, 1, 0, 0, 0], mem⟩

private def loadNext (reg : Fin 8) : Code .exact 8 :=
  .seq (.op (.load reg 2)) (.op (.exactBin .add 2 2 1))

private def readArgs : Code .exact 8 :=
  .seq (loadNext 3) <| .seq (loadNext 4) <| .seq (loadNext 5) <|
  .seq (loadNext 6) <| .seq (loadNext 7) (.op (.load 2 2))

private theorem loadNext_exec {w src : ℕ} (x : Data 8) (reg : Fin 8) (h2 : reg ≠ 2)
    (h1 : reg ≠ 1) (sx : x.regs 2 = src) (one : x.regs 1 = 1) (fit : Fits w (src + 1)) :
    Exec w (loadNext reg) x ((x.set reg (x.mem src)).set 2 (src + 1)) 2 := by
  let a := x.set reg (x.mem src)
  have hl : Exec w (.op (.load reg 2) : Code .exact 8) x a 1 := by
    apply Exec.op
    simp [Op.eval, a, sx]
  have hsrc : a.regs 2 = src := by
    simp only [a, Data.set_regs, Function.update_of_ne h2.symm, sx]
  have hone : a.regs 1 = 1 := by
    simp only [a, Data.set_regs, Function.update_of_ne h1.symm, one]
  have ha : Exec w (.op (.exactBin .add 2 2 1)) a (a.set 2 (src + 1)) 1 := by
    wram_exec [hsrc, hone, fit]
  exact hl.seq ha

private def Args.registers (a : Args) : Fin 8 → ℕ :=
  ![0, 1, a.source, a.length, a.width, a.base, a.size, a.pad]

private theorem readArgs_exec {w src : ℕ} (a : Args) (x : Data 8)
    (hz : x.regs 0 = 0) (ho : x.regs 1 = 1) (hs : x.regs 2 = src)
    (hf : Fits w (src + 5)) (hArgs : ∀ j : Fin 6, x.mem (src + j.val) = a.image j) :
    Exec w readArgs x ⟨a.registers, x.mem⟩ 11 := by
  let y₀ := (x.set 3 a.length).set 2 (src + 1)
  let y₁ := (y₀.set 4 a.width).set 2 (src + 2)
  let y₂ := (y₁.set 5 a.base).set 2 (src + 3)
  let y₃ := (y₂.set 6 a.size).set 2 (src + 4)
  let y₄ := (y₃.set 7 a.pad).set 2 (src + 5)
  let y₅ := y₄.set 2 a.source
  have hm₀ : x.mem src = a.length := by simpa [Args.image] using hArgs 0
  have hm₁ : x.mem (src + 1) = a.width := hArgs 1
  have hm₂ : x.mem (src + 2) = a.base := hArgs 2
  have hm₃ : x.mem (src + 3) = a.size := hArgs 3
  have hm₄ : x.mem (src + 4) = a.pad := hArgs 4
  have hm₅ : x.mem (src + 5) = a.source := hArgs 5
  have e₀ : Exec w (loadNext 3) x y₀ 2 := by
    simpa only [y₀, hm₀] using loadNext_exec x 3 (by decide) (by decide) hs ho
      (hf.of_le (by omega))
  have e₁ : Exec w (loadNext 4) y₀ y₁ 2 := by
    simpa only [y₁, Data.set_mem, y₀, hm₁] using
      loadNext_exec y₀ 4 (by decide) (by decide) (src := src + 1)
        (by simp [y₀]) (by simp [y₀, ho]) (hf.of_le (by omega))
  have e₂ : Exec w (loadNext 5) y₁ y₂ 2 := by
    simpa only [y₂, Data.set_mem, y₁, y₀, hm₂] using
      loadNext_exec y₁ 5 (by decide) (by decide) (src := src + 2)
        (by simp [y₁]) (by simp [y₁, y₀, ho]) (hf.of_le (by omega))
  have e₃ : Exec w (loadNext 6) y₂ y₃ 2 := by
    simpa only [y₃, Data.set_mem, y₂, y₁, y₀, hm₃] using
      loadNext_exec y₂ 6 (by decide) (by decide) (src := src + 3)
        (by simp [y₂]) (by simp [y₂, y₁, y₀, ho]) (hf.of_le (by omega))
  have e₄ : Exec w (loadNext 7) y₃ y₄ 2 := by
    simpa only [y₄, Data.set_mem, y₃, y₂, y₁, y₀, hm₄] using
      loadNext_exec y₃ 7 (by decide) (by decide) (src := src + 4)
        (by simp [y₃]) (by simp [y₃, y₂, y₁, y₀, ho]) hf
  have e₅ : Exec w (.op (.load 2 2) : Code .exact 8) y₄ y₅ 1 := by
    apply Exec.op
    simp [Op.eval, y₅, y₄, y₃, y₂, y₁, y₀, hm₅]
  have he : y₅ = ⟨a.registers, x.mem⟩ := by
    apply Data.ext
    · funext j
      fin_cases j <;> simp [y₅, y₄, y₃, y₂, y₁, y₀, Args.registers, hz, ho]
    · rfl
  rw [← he]
  exact e₀.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))))

private theorem bitPayload {mem : ℕ → ℕ} {src : ℕ} (bits : List Bool)
    (h : ∀ i : Fin bits.length, mem (src + i.val) = bits[i.val].toNat) :
    payload mem src 1 bits.length = bits := by
  have word (i : Fin bits.length) : digits (mem (src + i.val)) 1 = [bits[i.val]] := by
    rw [h i]
    cases bits[i.val] <;> rfl
  simp only [payload, word]
  rw [List.ofFn_getElem_eq_map bits (fun b => [b]), ← List.flatMap_def, List.flatMap_singleton']

private theorem beginIssue {w pc : ℕ} {p : List (Instruction .exact 8)}
    (x : Data 8) (h : p[pc]? = some .beginJob) :
    Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [.beginJob] := by
  apply Emission.tick
  · simp only [emit, h]
  · apply stepRand_jump
    simp only [getElem?_erase, h, Option.map_some, Instruction.erase]

private theorem endIssue {w pc : ℕ} {p : List (Instruction .exact 8)}
    (x : Data 8) (h : p[pc]? = some .endJob) :
    Emission w p ⟨pc, x⟩ ⟨pc + 1, x⟩ 1 [.endJob] := by
  apply Emission.tick
  · simp only [emit, h]
  · apply stepRand_jump
    simp only [getElem?_erase, h, Option.map_some, Instruction.erase]

private def headerCode (pc : ℕ) : List (Instruction .exact 8) :=
  .beginJob :: arrayCode (pc + 1) (pc + 15)

private def closeCode (ret : ℕ) : List (Instruction .exact 8) :=
  [.appendBit 0, .endJob, .native (.jump ret)]

private def literalSize : ℕ := prepare.size + 15

private theorem delimited_length (pc ret : ℕ) :
    (delimitedIssueCode pc ret).length = literalSize := by
  simp only [delimitedIssueCode, List.length_append, List.length_map,
    Code.length_assemble, literalSize]
  rfl

/-- A complete job uses a bit-array header, reads the six clipping fields, and
streams the tagged cropped packed words before its closing commands. -/
def code (pc ret : ℕ) : List (Instruction .exact 8) :=
  let head := headerCode pc
  let args := (readArgs.assemble (pc + head.length)).map Instruction.native
  let next := pc + head.length + args.length
  head ++ args ++ delimitedIssueCode next (next + literalSize) ++ closeCode ret

/-- Opening, raw header issue, field loads, packed literal issue and closing are actual
instructions in one flat program. The header and all source words are left unchanged. -/
theorem emit_packet {w src ret : ℕ} (pre post : List (Instruction .exact 8))
    (mem : ℕ → ℕ) (header : List Bool) (args : Args)
    (hMeta : ∀ j : Fin header.length, mem (src + j.val) = header[j.val].toNat)
    (hArgs : ∀ j : Fin 6, mem (src + header.length + j.val) = args.image j)
    (hHeadFit : Fits w (src + header.length + 5))
    (hBaseFit : Fits w (args.base + args.size))
    (hSource : Fits w (args.source + args.length)) (hWidth : args.width = w)
    (hLiteral : ∀ j < args.length, Fits w (mem (args.source + j))) :
    let entryPC := pre.length
    let p := pre ++ code entryPC ret ++ post
    let scanned := count args.pad args.length args.base args.size
    let first := cut args.pad args.length args.base
    let job := header ++ tagBits (payload mem (args.source + first) w scanned) ++ [false]
    ∃ y ticks, ticks ≤ 14 * header.length + (7 * w + 8) * scanned + 34 ∧
      Emission w p ⟨entryPC, initial mem src header.length⟩ ⟨ret, y⟩ ticks (encode [job]) ∧
      y.mem = mem := by
  intro entryPC p scanned first job
  let preHead := pre ++ [.beginJob]
  let hdr := arrayCode preHead.length (entryPC + 15)
  let preArgs := preHead ++ hdr
  let setup := (readArgs.assemble preArgs.length).map Instruction.native
  let preLit := preArgs ++ setup
  let close := preLit.length + literalSize
  let lit := delimitedIssueCode preLit.length close
  let preClose := preLit ++ lit
  have hHead : preHead.length = entryPC + 1 := by simp [preHead, entryPC]
  have hArgsPC : preArgs.length = entryPC + 15 := by
    rw [List.length_append, hHead]
    rfl
  have hHdr : headerCode entryPC = [.beginJob] ++ hdr := by
    change _ = [.beginJob] ++ arrayCode preHead.length (entryPC + 15)
    rw [hHead]
    rfl
  have hp : p = preLit ++ lit ++ closeCode ret ++ post := by
    simp only [p, code, setup, preLit, preArgs, preHead, lit, hHdr,
      close, List.append_assoc, List.length_append, List.length_map, Code.length_assemble,
      entryPC, Nat.add_assoc]
  have hBegin : p[entryPC]? = some .beginJob := by
    have h : Cslib.Program.Contains p entryPC [.beginJob] := by
      refine ⟨pre, hdr ++ setup ++ lit ++ closeCode ret ++ post, ?_, rfl⟩
      simp only [hp, preLit, preArgs, preHead, List.append_assoc]
    exact h.head
  have hHeaderCode : Installed p preHead.length hdr := by
    have he : p = preHead ++ hdr ++ (setup ++ lit ++ closeCode ret ++ post) := by
      simp only [hp, preLit, preArgs, List.append_assoc]
    rw [he]
    exact installed_append preHead hdr (setup ++ lit ++ closeCode ret ++ post)
  let x := initial mem src header.length
  have hb := beginIssue (w := w) x hBegin
  have hOne : Fits w 1 := hHeadFit.of_le (by omega)
  have hHeaderMem (j : ℕ) (hj : j < header.length) : Fits w (x.mem (src + j)) := by
    change Fits w (mem (src + j))
    rw [hMeta ⟨j, hj⟩]
    exact hOne.of_le (Bool.toNat_le _)
  obtain ⟨a, ha, ham, ha0, ha1, ha2, _, _⟩ := emit_array hHeaderCode header.length 1
    src x rfl rfl rfl rfl rfl hOne (hHeadFit.of_le (by omega)) hHeaderMem
  have ha' : Emission w p ⟨entryPC + 1, x⟩ ⟨preArgs.length, a⟩
      ((6 * 1 + 8) * header.length + 2) (header.map Command.bit) := by
    have hPay : payload x.mem src 1 header.length = header := bitPayload header hMeta
    simpa only [hPay, hHead, hArgsPC] using ha
  have hMetaArgs (j : Fin 6) : a.mem (src + header.length + j.val) = args.image j := by
    rw [ham]
    exact hArgs j
  let b : Data 8 := ⟨args.registers, a.mem⟩
  have hRead := readArgs_exec args a ha0 ha1 ha2 hHeadFit hMetaArgs
  have hPlace : Cslib.Program.Contains p preArgs.length setup := by
    exact ⟨preArgs, lit ++ closeCode ret ++ post,
      by simp only [hp, preLit, List.append_assoc], rfl⟩
  have hSetupPC : preArgs.length + readArgs.size = preLit.length := by
    simp only [preLit, List.length_append, setup, List.length_map, Code.length_assemble]
  have hRead' : Emission w p ⟨preArgs.length, a⟩ ⟨preLit.length, b⟩ 11 [] := by
    rw [← hSetupPC]
    exact Emission.assemble hRead hPlace
  have hRun := issue_delimited (ret := close) preLit (closeCode ret ++ post) b
    rfl rfl rfl rfl hWidth rfl rfl rfl hBaseFit hSource (fun j hj => by
      change Fits w (a.mem (args.source + j))
      rw [ham]
      exact hLiteral j hj)
  have hpp : preLit ++ delimitedIssueCode preLit.length close ++ (closeCode ret ++ post) = p := by
    simp only [hp, lit, List.append_assoc]
  rw [hpp] at hRun
  obtain ⟨y, ticks, hTicks, hy, hMem, _, hZero⟩ := hRun
  change ticks ≤ (7 * w + 8) * scanned + 17 at hTicks
  change Emission w p ⟨preLit.length, b⟩ ⟨close, y⟩ ticks
    ((tagBits (payload b.mem (args.source + first) w scanned)).map Command.bit) at hy
  have hClosePC : preClose.length = close := by
    simp only [preClose, close, lit, List.length_append, delimited_length]
  have hClose : Installed p close (closeCode ret) := by
    rw [← hClosePC, hp]
    exact installed_append preClose (closeCode ret) post
  have hf := Emission.bit (w := w) y 0 false (hClose ⟨0, by simp [closeCode]⟩) hZero
  have he := endIssue (w := w) y (hClose ⟨1, by simp [closeCode]⟩)
  have hj := Emission.jump (w := w) y (hClose ⟨2, by simp [closeCode]⟩)
  have whole := hb.seq (ha'.seq (hRead'.seq (hy.seq (hf.seq (he.seq hj)))))
  refine ⟨y, 1 + (((6 * 1 + 8) * header.length + 2) + (11 + (ticks + (1 + (1 + 1))))),
    by omega, ?_, hMem.trans ham⟩
  have hm : b.mem = mem := ham
  simpa only [job, encode, List.map_append, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.append_nil, List.append_assoc, hm] using whole

end Cslib.WordRAM.RegisterTrace.Jobs.LiteralPacket
