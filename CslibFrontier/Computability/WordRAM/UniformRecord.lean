/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Defs

/-!
# Instruction records of the exact word RAM

An instruction over the exact basis is recorded as four numbers: an opcode and three operands.
The opcodes are 1 to 3 for constants, copies and the word width, 4 to 13 for the binary
operations, 14 and 15 for loads and stores, 16 to 19 for jumps, branches and halts, and 20 for
random sampling. The all-zero record stands for an absent instruction.

## Main definitions

* `Cslib.WordRAM.Uniform.Record`: an opcode followed by three operands.
* `Cslib.WordRAM.Uniform.binaryTag` and `Cslib.WordRAM.Uniform.untag`: the opcode of a binary
  operation and its inverse.
* `Cslib.WordRAM.Uniform.record` and `Cslib.WordRAM.Uniform.encode`: the record of an
  instruction and the records of a program.
* `Cslib.WordRAM.Uniform.noRecord`: the record of an absent instruction.

## Main results

* `Cslib.WordRAM.Uniform.untag_binaryTag`: `untag` inverts `binaryTag`.
-/

@[expose] public section

namespace Cslib.WordRAM.Uniform

/-- An opcode followed by three operands. -/
structure Record where
  /-- Which instruction to execute. -/
  opcode : ℕ
  /-- First operand, interpreted according to the opcode. -/
  first : ℕ
  /-- Second operand, interpreted according to the opcode. -/
  second : ℕ
  /-- Third operand, interpreted according to the opcode. -/
  third : ℕ

/-- The opcode of an exact binary operation. -/
def binaryTag : BinOp → ℕ
  | .add => 4
  | .sub => 5
  | .mul => 6
  | .div => 7
  | .mod => 8
  | .and => 9
  | .or => 10
  | .xor => 11
  | .shiftLeft => 12
  | .shiftRight => 13

/-- The binary operation of an opcode. -/
def untag : ℕ → Option BinOp
  | 4 => some .add
  | 5 => some .sub
  | 6 => some .mul
  | 7 => some .div
  | 8 => some .mod
  | 9 => some .and
  | 10 => some .or
  | 11 => some .xor
  | 12 => some .shiftLeft
  | 13 => some .shiftRight
  | _ => none

/-- Reading back the opcode of a binary operation gives the operation. -/
@[simp] theorem untag_binaryTag (f : BinOp) : untag (binaryTag f) = some f := by
  cases f <;> rfl

/-- The record of an instruction of the exact basis. Random sampling has opcode twenty. -/
def record {r : ℕ} : Instr .exact r → Record
  | .op (.const d v) => ⟨1, d, v, 0⟩
  | .op (.copy d s) => ⟨2, d, s, 0⟩
  | .op (.alu .width d _) => ⟨3, d, 0, 0⟩
  | .op (.alu (.bin f) d args) => ⟨binaryTag f, d, args (0 : Fin 2), args (1 : Fin 2)⟩
  | .op (.load d a) => ⟨14, d, a, 0⟩
  | .op (.store a s) => ⟨15, a, s, 0⟩
  | .jump t => ⟨16, t, 0, 0⟩
  | .branch (.eq i j) t => ⟨17, i, j, t⟩
  | .branch (.lt i j) t => ⟨18, i, j, t⟩
  | .halt i => ⟨19, i, 0, 0⟩
  | .rand d s => ⟨20, d, s, 0⟩

/-- The records of a program, in order. -/
def encode {r : ℕ} (p : Program .exact r) : List Record := p.map record

/-- The record of an absent instruction. Its opcode zero is not an instruction. -/
abbrev noRecord : Record := ⟨0, 0, 0, 0⟩

end Cslib.WordRAM.Uniform
