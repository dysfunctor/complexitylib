/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeAdviceEventWires
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeAdviceEventWires
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedReadTrace

/-!
# Native physical source-wire queries for writer commands and final reads
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WriterPins

open Circuits Circuits.Boolean Probe
open Compiler.EventOutput
open Compiler.PublicCount

/-- An interval of literal-address rows interleaved with contiguous runs of live input wires. -/
structure Query where
  /-- Number of input wires before the two shared literal gates. -/
  inputs : ℕ
  /-- Number of bits in one probe record. -/
  stride : ℕ
  /-- Width of its address. -/
  addressWidth : ℕ
  /-- First ordinal of a pin in a literal-address row. -/
  first : ℕ
  /-- First ordinal beyond all literal-address rows. -/
  last : ℕ
  /-- First live input wire of the suffix. -/
  suffix : ℕ
  /-- First bit wire claimed by the literal-address rows. -/
  literal : ℕ
  /-- The common write tag of the literal-address rows. -/
  write : Bool
  /-- First physical memory address of the source. -/
  address : ℕ
  /-- Number of consecutive addresses selected from each clock row. -/
  columns : ℕ
  /-- Distance between the first addresses selected from consecutive rows. -/
  pitch : ℕ

/-- The literal source address of each auxiliary record. -/
def Query.addressAt (L : Query) (i : ℕ) : ℕ :=
  L.address + (i / L.columns) * L.pitch + i % L.columns

/-- Return a live input wire or one of the two literal gates. -/
def Query.wire (L : Query) (i : ℕ) : ℕ :=
  if i < L.first then i
  else if L.last ≤ i then L.suffix + (i - L.last)
  else
    let row := (i - L.first) / L.stride
    let bit := (i - L.first) % L.stride
    if bit = 0 then L.inputs + L.write.toNat
    else if bit ≤ L.addressWidth then L.inputs + ((L.addressAt row).testBit
      (L.addressWidth - bit)).toNat
    else if bit + 1 = L.stride then L.literal + row
    else L.inputs

/-- The command template writes exactly the three original action wires in each physical row. -/
def commands (r w t u n : ℕ) : Query :=
  let a := w + 1
  let B := probeWidth w
  let d := t * 3
  ⟨d + (u * B + n), B, a, 0, d * B, d, 0, true,
    commandSource r w t 0, 3, outputWidth w⟩

/-- The late read template reads the contiguous native stream one bit at a time. -/
def reads (w u n base : ℕ) : Query :=
  let a := w + 1
  let B := probeWidth w
  ⟨u * B + n, B, a, u * B, (u + n) * B, 0, u * B, false,
    base, 1, 1⟩

private abbrev pin : Fin 21 := 0
private abbrev input : Fin 21 := 1
private abbrev stride : Fin 21 := 2
private abbrev addressWidth : Fin 21 := 3
private abbrev first : Fin 21 := 4
private abbrev last : Fin 21 := 5
private abbrev suffix : Fin 21 := 6
private abbrev literal : Fin 21 := 7
private abbrev tag : Fin 21 := 8
private abbrev address : Fin 21 := 9
private abbrev columns : Fin 21 := 10
private abbrev pitch : Fin 21 := 11
private abbrev tailBit : Fin 21 := 12
private abbrev zero : Fin 21 := 13
private abbrev two : Fin 21 := 14
/-- The register containing the normalized wire number on return. -/
abbrev output : Fin 21 := 15
private abbrev row : Fin 21 := 16
private abbrev bit : Fin 21 := 17
private abbrev offset : Fin 21 := 18
private abbrev value : Fin 21 := 19
private abbrev shift : Fin 21 := 20

private def arith (op : BinOp) (d a b : Fin 21) : Code .exact 21 := .op (.exactBin op d a b)

private def emitAddressBit : Code .exact 21 :=
  .seq (arith .div value row columns) <|
  .seq (arith .mul value value pitch) <|
  .seq (arith .add value address value) <|
  .seq (arith .mod offset row columns) <|
  .seq (arith .add value value offset) <|
  .seq (arith .sub shift addressWidth bit) <|
  .seq (arith .shiftRight value value shift) <|
  .seq (arith .mod value value two) (arith .add output input value)

/-- One fixed block queries either chronological substitution without changing memory. -/
def code : Code .exact 21 :=
  .branch (.lt pin first) (.op (.copy output pin)) <|
  .branch (.lt pin last)
    (.seq (arith .sub offset pin first) <|
      .seq (arith .div row offset stride) <|
      .seq (arith .mod bit offset stride) <|
      .branch (.eq bit zero) (arith .add output input tag) <|
      .branch (.lt addressWidth bit)
        (.branch (.eq bit tailBit) (arith .add output literal row) (.op (.copy output input)))
        emitAddressBit)
    (.seq (arith .sub offset pin last) (arith .add output suffix offset))

/-- The complete initial query state consists of public dimensions and the requested ordinal. -/
def initial (L : Query) (i : ℕ) (mem : ℕ → ℕ) : Data 21 :=
  ⟨![i, L.inputs, L.stride, L.addressWidth, L.first, L.last, L.suffix, L.literal, L.write.toNat,
    L.address, L.columns, L.pitch, L.stride - 1, 0, 2, 0, 0, 0, 0, 0, 0], mem⟩

/-- Word bound for the selector and all affine physical address arithmetic. -/
def bound (L : Query) (i : ℕ) : ℕ :=
  2 + i + L.addressWidth + L.stride + L.suffix + L.literal + L.inputs +
    L.address + i * L.pitch + i

/-- The write addresses are the actual command indices exposed by the public clock. -/
theorem commandAddress_exact (r w t u n : ℕ) (h : Fits w (writerBase r w t))
    (i : Fin (t * 3)) : (commands r w t u n).addressAt i.val = (writerSource r w t h i).val := by
  let j : Fin t × Fin 3 := finProdFinEquiv.symm i
  have hd : j.1.val = i.val / 3 := rfl
  have hm : j.2.val = i.val % 3 := rfl
  change commandSource r w t 0 + (i.val / 3) * outputWidth w + i.val % 3 =
    (physicalCommandIndex r w t j.1 j.2).val
  rw [physicalCommandIndex_val, hd, hm, commandSource, Nat.zero_add]

/-- The read addresses are exactly the reserved contiguous stream addresses. -/
theorem readAddress_exact (w u n base i : ℕ) : (reads w u n base).addressAt i = base + i := by
  simp [reads, Query.addressAt, Nat.mod_one]

private theorem bitValue (x s : ℕ) : (x >>> s) % 2 = (x.testBit s).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have h : x / 2 ^ s % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases he : x / 2 ^ s % 2 = 1
  · simp [he]
  · have hz : x / 2 ^ s % 2 = 0 := by omega
    simp [hz]

/-- Query one normalized substitution output in at most nineteen native steps. -/
theorem code_exec (W : ℕ) (L : Query) (i : ℕ) (mem : ℕ → ℕ)
    (hStride : 0 < L.stride) (hColumns : 0 < L.columns) (hf : Fits W (bound L i)) :
    ∃ y, ExecWithin W code (initial L i mem) y 19 ∧
      y.mem = mem ∧ y.regs output = L.wire i := by
  let x := initial L i mem
  let q := (i - L.first) / L.stride
  let k := (i - L.first) % L.stride
  let b := L.address + (q / L.columns) * L.pitch
  let c := q % L.columns
  have hq : q ≤ i := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hk : k < L.stride := Nat.mod_lt _ hStride
  have hb : (q / L.columns) * L.pitch ≤ i * L.pitch :=
    Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans hq)
  have hc : c ≤ i := (Nat.mod_le _ _).trans hq
  have hs (s : ℕ) : (b + c) >>> s ≤ b + c := Nat.shiftRight_le _ _
  have hBit (x : ℕ) : x % 2 < 2 := Nat.mod_lt _ (by decide)
  have ht : L.write.toNat ≤ 1 := by cases L.write <;> decide
  have hB : Fits W (2 + i + L.addressWidth + L.stride + L.suffix + L.literal + L.inputs +
      L.address + i * L.pitch + i) := hf
  have hFields : x.regs pin = i ∧ x.regs input = L.inputs ∧ x.regs stride = L.stride ∧
      x.regs addressWidth = L.addressWidth ∧ x.regs first = L.first ∧ x.regs last = L.last ∧
      x.regs suffix = L.suffix ∧ x.regs literal = L.literal ∧ x.regs tag = L.write.toNat ∧
      x.regs address = L.address ∧ x.regs columns = L.columns ∧ x.regs pitch = L.pitch ∧
      x.regs tailBit = L.stride - 1 ∧ x.regs zero = 0 ∧ x.regs two = 2 ∧ x.mem = mem :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hi, hI, hS, hA, hFirst, hLast, hSuffix, hLit, hTag, hAddress, hC, hP, hTail, hZ, hTwo,
    hMem⟩ := hFields
  have hDiv : (i - L.first) / L.stride = q := rfl
  have hMod : (i - L.first) % L.stride = k := rfl
  have hBase : L.address + (q / L.columns) * L.pitch = b := rfl
  have hOffset : q % L.columns = c := rfl
  have hRawAddress : L.addressAt q = b + c := rfl
  have hQBound : b ≤ L.address + i * L.pitch := Nat.add_le_add_left hb _
  suffices h : WP.Exact W code x fun y steps =>
      steps ≤ 19 ∧ y.mem = mem ∧ y.regs output = L.wire i by
    obtain ⟨y, steps, he, hb, hm, ho⟩ := h
    exact ⟨y, ⟨steps, hb, he⟩, hm, ho⟩
  wram_exec (disch := first | omega | assumption | (apply hB.of_le; omega) | fits)
    [code, emitAddressBit, arith, hi, hI, hS, hA, hFirst, hLast, hSuffix, hLit, hTag, hAddress,
      hC, hP, hTail, hZ, hTwo, hMem, hDiv, hMod, hBase, hOffset]
  all_goals
    wram_simp (disch := omega) [hMem, Query.wire, hDiv, hMod, hRawAddress, bitValue]
    split_ifs <;> first | rfl | omega

end Cslib.WordRAM.RegisterTrace.Jobs.WriterPins
