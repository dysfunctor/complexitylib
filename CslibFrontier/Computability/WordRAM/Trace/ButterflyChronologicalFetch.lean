/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Fetching instructions of the fixed public program

The private replay code embeds the instruction list of the fixed public program.
Runtime addresses come from the predecessor state. Large and one-past-end
addresses have the same missing-instruction output. This code has no memory
access, so distributed initialization literals need only reside in their
assigned buckets.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch

private abbrev position : Fin 7 := 0
private abbrev zero : Fin 7 := 1
private abbrev one : Fin 7 := 2

/-- The opcode of the selected instruction. -/
abbrev opcode : Fin 7 := 3

/-- The first operand of the selected instruction. -/
abbrev first : Fin 7 := 4

/-- The second operand of the selected instruction. -/
abbrev second : Fin 7 := 5

/-- The third operand of the selected instruction. -/
abbrev third : Fin 7 := 6

private def emit (f : Uniform.Record) : Code .exact 7 :=
  .seq (.op (.const opcode f.opcode)) <|
    .seq (.op (.const first f.first))
      (.seq (.op (.const second f.second)) (.op (.const third f.third)))

/-- The program is fixed in the private code. The fetch uses a scratch copy of the PC. -/
def code {r : ℕ} : List (Jobs.Instruction .exact r) → Code .exact 7
  | [] => emit (fields (none : Option (Jobs.Instruction .exact r)))
  | i :: p => .branch (.eq position zero) (emit (fields (some i))) <|
      .seq (.op (.exactBin .sub position position one)) (code p)

/-- The argument is the decoded PC of the predecessor word. -/
@[expose] def initial (pc : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![pc, 0, 1, 0, 0, 0, 0], mem⟩

/-- The fetched numeric words, with opcode in the five-bit selector. -/
@[expose] def output (x : Data 7) : Uniform.Record :=
  ⟨x.regs opcode, x.regs first, x.regs second, x.regs third⟩

/-- The instruction fields fit the private word width. -/
def FitsFields (w : ℕ) (f : Uniform.Record) : Prop :=
  Fits w f.opcode ∧ Fits w f.first ∧ Fits w f.second ∧ Fits w f.third

/-- Executable fetch and its two persistent input registers. -/
structure Backend where
  /-- Fixed native lookup in the common seven-register bank. -/
  program : Code .exact 7
  /-- Argument in the first scratch register. -/
  argA : ℕ
  /-- Argument in the second scratch register. -/
  argB : ℕ
  /-- Upper bound per lookup. -/
  ticks : ℕ

/-- The common initial register image for either source of instruction fields. -/
@[expose] def Backend.initial (b : Backend) (pc : ℕ) (mem : ℕ → ℕ) : Data 7 :=
  ⟨![pc, b.argA, b.argB, 0, 0, 0, 0], mem⟩

/-- The lookup agrees with the public instruction list and is read-only on the shared tape. -/
@[expose] def Backend.Sound {r : ℕ} (b : Backend) (m : ℕ)
    (p : List (Jobs.Instruction .exact r)) (mem : ℕ → ℕ) : Prop :=
  ∀ (pc : ℕ) (x : Data 7), x.mem = mem → x.regs 0 = pc →
    x.regs 1 = b.argA → x.regs 2 = b.argB → Fits m pc →
    ∃ y, ExecWithin m b.program x y b.ticks ∧ y.mem = mem ∧
      y.regs opcode = (fields p[pc]?).opcode ∧ output y = fields p[pc]?

/-- Dispatch from instruction literals embedded in the existing native code. -/
@[expose] def Backend.embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Backend :=
  ⟨Fetch.code p, 0, 1, 3 * p.length + 4⟩

namespace FromRow

open Layers Clock

private abbrev readBank : Fin 8 → Fin 15 := Fin.castAdd 7
private abbrev fetchBank : Fin 7 → Fin 15 := Fin.natAdd 8

private def move : Code .exact 15 :=
  .op (.copy (fetchBank position) (readBank PackedFieldScan.value))

/-- Read the PC and execute the selected seven-register lookup. -/
def codeWith (lookup : Code .exact 7) : Code .exact 15 :=
  .seq (PackedFieldScan.code.rename readBank) (.seq move (lookup.rename fetchBank))

/-- Initial image with the selected lookup's persistent arguments. -/
def initialWith (b : Backend) (atPc k : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  BucketLaunch.pair (PackedFieldScan.initial atPc k mem) (b.initial 0 mem)

/-- The two banks start with just the address and width of the physical PC field. -/
def initial (atPc k : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  BucketLaunch.pair (PackedFieldScan.initial atPc k mem) (Fetch.initial 0 mem)

/-- Read back the result of the native instruction lookup. -/
@[expose] def output (x : Data 15) : Uniform.Record := Fetch.output (x.comap (Fin.natAdd 8))

/-- Decoded numeric opcode at the output of the physical lookup. -/
abbrev opcode : Fin 15 := Fin.natAdd 8 Fetch.opcode

/-- Read and fetch with the selected executable lookup, preserving the entire physical memory. -/
theorem exec_readback_with {r m k : ℕ} (b : Backend) (p : List (Jobs.Instruction .exact r))
    (atPc : ℕ) (mem : ℕ → ℕ) (wide : k ≤ m) (room : Fits m (atPc + k)) (sound : b.Sound m p mem) :
    let pc := (BitString.equivFin k (PackedFieldScan.bits mem atPc k)).val
    ∃ y, ExecWithin m (codeWith b.program) (initialWith b atPc k mem) y (11 * k + (b.ticks + 3)) ∧
      y.mem = mem ∧ output y = fields p[pc]? ∧
        y.regs opcode = (fields p[pc]?).opcode := by
  intro pc
  let x := initialWith b atPc k mem
  have hread : x.comap readBank = PackedFieldScan.initial atPc k mem := by
    apply Data.ext
    · funext j
      simp only [x, initialWith, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
    · rfl
  have hi : readBank.Injective := Fin.castAdd_injective _ _
  have hj : fetchBank.Injective := Fin.natAdd_injective _ _
  have disj (i : Fin 8) (j : Fin 7) : readBank i ≠ fetchBank j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = 8 + j.val at he
    have := i.isLt
    omega
  obtain ⟨a, ha, ham, hap, _, _⟩ := PackedFieldScan.exec atPc k mem room wide
  let u := a.extend readBank x
  have runB : ExecWithin m (PackedFieldScan.code.rename readBank) x u (11 * k + 2) :=
    (hread.symm ▸ ha).rename hi
  have hPC : u.regs (readBank PackedFieldScan.value) = pc :=
    (Data.extend_regs_of_eq hi a x _ _ rfl).trans hap
  let c := u.set (fetchBank position) pc
  have runC : ExecWithin m move u c 1 := by
    apply WP.execWithin
    wram_exec [move, hPC]
    rfl
  have hKept (j : Fin 7) : u.regs (fetchBank j) = (b.initial 0 mem).regs j := by
    rw [Data.extend_regs_of_forall_ne a x _ (fun i => disj i j)]
    simp only [x, initialWith, BucketLaunch.pair, Fin.addCases_right]
  have hCmem : (c.comap fetchBank).mem = mem := ham
  have hCpc : (c.comap fetchBank).regs 0 = pc := by
    change c.regs (fetchBank position) = pc
    exact Data.set_regs_self ..
  have hCa : (c.comap fetchBank).regs 1 = b.argA := by
    change c.regs (fetchBank zero) = b.argA
    have ha := hKept zero
    change u.regs (fetchBank zero) = b.argA at ha
    wram_simp [c, ha]
  have hCb : (c.comap fetchBank).regs 2 = b.argB := by
    change c.regs (fetchBank one) = b.argB
    have hb := hKept one
    change u.regs (fetchBank one) = b.argB at hb
    wram_simp [c, hb]
  have hf : Fits m pc := (BitString.equivFin k (PackedFieldScan.bits mem atPc k)).isLt.trans_le
    (Nat.pow_le_pow_right (by decide) wide)
  obtain ⟨d, hd, hdm, htag, hval⟩ := sound pc (c.comap fetchBank) hCmem hCpc hCa hCb hf
  let y := d.extend fetchBank c
  have runY : ExecWithin m (b.program.rename fetchBank) c y b.ticks := hd.rename hj
  refine ⟨y, (runB.seq (runC.seq runY)).mono (by omega), hdm, ?_, ?_⟩
  · change Fetch.output (y.comap fetchBank) = _
    rw [Data.comap_extend hj d c, hval]
  · exact (Data.extend_regs_of_eq hj d c _ _ rfl).trans htag

end FromRow

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch
