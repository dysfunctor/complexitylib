/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobIssuance
public import CslibFrontier.Computability.Circuit.Boolean.BatchLookup
public import CslibFrontier.Computability.Circuit.Boolean.Minterms
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateBatch
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Batched instruction fetch and decode for the public exact-word RAM

A fixed-width instruction has five opcode bits and three operand words. All program
counters of a trace read the same program table in one Boolean batch lookup. A
decoder at each returned row exposes the opcode indicators and its operand wires.
The out-of-program row has its own invalid opcode.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Jobs

/-- A five-bit opcode followed by three unsigned fields. Register indices, constants
and target PCs are stored in the operand fields. Opcode zero indicates a missing instruction. -/
structure Fields where
  /-- Compact instruction selector. -/
  opcode : Fin 32
  /-- First operand. -/
  a : ℕ
  /-- Second operand. -/
  b : ℕ
  /-- Third operand. -/
  c : ℕ
  deriving DecidableEq

/-- Five-bit opcode for an exact binary arithmetic operation. -/
@[expose] def binaryTag : BinOp → Fin 32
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

/-- The instruction formats for every operation of the exact basis and all public
control, memory, binary-choice and private job instructions. -/
@[expose] def fields {r : ℕ} : Option (Instruction .exact r) → Fields
  | none => ⟨0, 0, 0, 0⟩
  | some (.native (.op (.const d v))) => ⟨1, d, v, 0⟩
  | some (.native (.op (.copy d s))) => ⟨2, d, s, 0⟩
  | some (.native (.op (.alu .width d _))) => ⟨3, d, 0, 0⟩
  | some (.native (.op (.alu (.bin f) d args))) =>
      ⟨binaryTag f, d, args (0 : Fin 2), args (1 : Fin 2)⟩
  | some (.native (.op (.load d a))) => ⟨14, d, a, 0⟩
  | some (.native (.op (.store a s))) => ⟨15, a, s, 0⟩
  | some (.native (.jump pc)) => ⟨16, pc, 0, 0⟩
  | some (.native (.branch (.eq i j) pc)) => ⟨17, i, j, pc⟩
  | some (.native (.branch (.lt i j) pc)) => ⟨18, i, j, pc⟩
  | some (.native (.halt i)) => ⟨19, i, 0, 0⟩
  | some (.native (.rand d s)) => ⟨20, d, s, 0⟩
  | some .beginJob => ⟨21, 0, 0, 0⟩
  | some (.appendBit i) => ⟨22, i, 0, 0⟩
  | some .endJob => ⟨23, 0, 0, 0⟩

private def reg (r a : ℕ) : Option (Fin r) := if h : a < r then some ⟨a, h⟩ else none

/-- Recover the exact native instruction and reject invalid opcodes or register indices. -/
def decode (r : ℕ) (f : Fields) : Option (Instruction .exact r) := Id.run do
  let a := reg r f.a
  let b := reg r f.b
  let c := reg r f.c
  let bin := fun op => do
    return Instruction.native (.op (Op.exactBin op (← a) (← b) (← c)))
  return match f.opcode.val with
    | 1 => a.map fun d => .native (.op (.const d f.b))
    | 2 => do return .native (.op (.copy (← a) (← b)))
    | 3 => a.map fun d => .native (.op (Op.exactWidth d))
    | 4 => bin .add
    | 5 => bin .sub
    | 6 => bin .mul
    | 7 => bin .div
    | 8 => bin .mod
    | 9 => bin .and
    | 10 => bin .or
    | 11 => bin .xor
    | 12 => bin .shiftLeft
    | 13 => bin .shiftRight
    | 14 => do return .native (.op (.load (← a) (← b)))
    | 15 => do return .native (.op (.store (← a) (← b)))
    | 16 => some (.native (.jump f.a))
    | 17 => do return .native (.branch (.eq (← a) (← b)) f.c)
    | 18 => do return .native (.branch (.lt (← a) (← b)) f.c)
    | 19 => a.map fun i => .native (.halt i)
    | 20 => do return .native (.rand (← a) (← b))
    | 21 => some .beginJob
    | 22 => a.map .appendBit
    | 23 => some .endJob
    | _ => none

/-- Encoding and decoding preserves arbitrary register arity, every exact ALU operation
and missing program-counter slots. -/
theorem decode_fields {r : ℕ} (o : Option (Instruction .exact r)) : decode r (fields o) = o := by
  cases o with
  | none => rfl
  | some i =>
    cases i with
    | beginJob | endJob => rfl
    | appendBit => simp [fields, decode, reg]
    | native i =>
      cases i with
      | jump => rfl
      | halt | rand => simp [fields, decode, reg]
      | branch c pc => cases c <;> simp [fields, decode, reg]
      | op o =>
        cases o with
        | const | copy | load | store => simp [fields, decode, reg]
        | alu f d args =>
          cases f with
          | width =>
            have he : (![] : Fin 0 → Fin r) = args := Subsingleton.elim _ _
            simp [fields, decode, reg, Op.exactWidth, he]
          | bin op =>
            change Fin 2 → Fin r at args
            have he : ![args 0, args 1] = args := by funext j; fin_cases j <;> rfl
            cases op <;> simp [fields, decode, binaryTag, reg, Op.exactBin, he]

/-- Width of the PC bus. It represents every valid address and the fall-through
address immediately after the program. -/
@[expose] def pcBits (length : ℕ) : ℕ := Nat.clog 2 (length + 1)

/-- A natural number on a little-endian operand bus, truncated to its width. -/
@[expose] def word (w v : ℕ) : BitString w := (BitString.equivFin w).symm (Fin.ofNat (2 ^ w) v)

private def arguments (w : ℕ) (f : Fields) : BitString (w + (w + w)) :=
  Fin.append (word w f.a) (Fin.append (word w f.b) (word w f.c))

private def code (w : ℕ) (f : Fields) : BitString (5 + (w + (w + w))) :=
  Fin.append ((BitString.equivFin 5).symm f.opcode) (arguments w f)

/-- One-hot decoded opcode and the three fixed-width operand buses. -/
def decoded (w : ℕ) (f : Fields) : BitString (32 + (w + (w + w))) :=
  Fin.append (fun k => decide (f.opcode = k)) (arguments w f)

/-- Split a decoded row into its opcode indicators and three word buses. -/
theorem decoded_eq (w : ℕ) (f : Fields) :
    decoded w f = Fin.append (fun k => decide (f.opcode = k))
      (Fin.append (word w f.a) (Fin.append (word w f.b) (word w f.c))) := by
  simp [decoded, arguments]

/-- Operand wires of a fetched native addition carry its three register numbers. -/
theorem decoded_add_operands {r : ℕ} (w : ℕ) (dst a b : Fin r) :
    decoded w (fields (some (.native (.op (.exactBin .add dst a b))))) ∘ Fin.natAdd 32 =
      Fin.append ((BitString.equivFin w).symm (Fin.ofNat _ dst.val))
        (Fin.append ((BitString.equivFin w).symm (Fin.ofNat _ a.val))
          ((BitString.equivFin w).symm (Fin.ofNat _ b.val))) := by
  funext i
  simp [decoded, arguments, word, fields, Op.exactBin]

/-- Decode one five-bit opcode while forwarding all operand wires. -/
@[expose] def instructionDecoder (w : ℕ) :
    Circuit signature (5 + (w + (w + w))) (32 + (w + (w + w))) :=
  ((mintermCircuit 5).comp (Circuit.wiring signature (Fin.castAdd (w + (w + w))))).append
    (Circuit.wiring signature (Fin.natAdd 5))

private theorem eval_decoder (w : ℕ) (f : Fields) :
    (instructionDecoder w).eval interpretation (code w f) = decoded w f := by
  simp only [instructionDecoder, code, decoded, circuit_simps]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Function.comp_def]

private def atPC {r : ℕ} (p : List (Instruction .exact r)) (bits : BitString (pcBits p.length)) :
    Fields := fields p[(BitString.equivFin _ bits).val]?

/-- The one shared batched lookup of compact opcode and operand rows. -/
def compactLookup {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) :
    Circuit signature (ticks * pcBits p.length) (ticks * (5 + (w + (w + w)))) :=
  batchLookupCircuit (code w ∘ atPC p) ticks

/-- A bit of the compact opcode and operand record at its physical wire position. -/
@[expose] def instructionBit (w : ℕ) (f : Fields) (j : ℕ) : Bool :=
  if j < 5 then f.opcode.val.testBit j
  else
    let u := j-5
    if u < w then f.a.testBit u
    else if u-w < w then f.b.testBit (u-w) else f.c.testBit (u-w-w)

private theorem code_bit (w : ℕ) (f : Fields) (j : Fin (5 + (w + (w + w)))) :
    code w f j = instructionBit w f j.val := by
  refine Fin.addCases (fun i => ?_) (fun u => ?_) j
  · simpa [code, instructionBit] using BitString.equivFin_symm_apply (n := 5) f.opcode i
  · refine Fin.addCases (fun i => ?_) (fun v => ?_) u
    · simp [code, arguments, word, instructionBit, BitString.equivFin_symm_apply,
        Nat.testBit_mod_two_pow, i.isLt]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) v
      · simp [code, arguments, word, instructionBit, Nat.testBit_mod_two_pow]
      · simp only [code, arguments, Fin.append_right]
        simp [word, instructionBit, Nat.testBit_mod_two_pow]

/-- Every source bit of the shared compact table, including the missing-instruction record. -/
theorem compactLookup_eq_bits {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) :
    compactLookup w ticks p = batchLookupCircuit
      (fun a (b : Fin (5 + (w + (w + w)))) => instructionBit w
        (fields p[(BitString.equivFin (pcBits p.length) a).val]?) b.val) ticks := by
  apply congrArg (fun f => batchLookupCircuit f ticks)
  funext a b
  exact code_bit w _ b

/-- Generate a Boolean circuit fetching and decoding all requested instructions at once. -/
@[expose] def fetch {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) :
    Circuit signature (ticks * pcBits p.length) (ticks * (32 + (w + (w + w)))) :=
  ((instructionDecoder w).replicate ticks).comp (compactLookup w ticks p)

/-- Decompose the native fetch into its one shared lookup and its replicated decoders. -/
theorem fetch_eq_compactLookup {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) :
    fetch w ticks p = ((instructionDecoder w).replicate ticks).comp (compactLookup w ticks p) := rfl

/-- Gate bound for all fetches together, including opcode decode at every returned row. -/
theorem size_fetch {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) :
    let k := pcBits p.length
    (fetch w ticks p).size ≤ ticks * 125 +
      48 * (ticks + 2 ^ k) * (Nat.clog 2 (ticks + 2 ^ k) + 1) ^ 2 *
        (k + (5 + (w + (w + w))) + 1) := by
  have hd : (instructionDecoder w).size ≤ 125 := by
    simpa [instructionDecoder] using (show (mintermCircuit 5).size ≤ 125 by
      have := size_mintermCircuit_add_three_le 5; omega)
  have hr := size_batchLookupCircuit_le (code w ∘ atPC p) ticks
  simp only [fetch, compactLookup, Circuit.size_comp, Circuit.size_replicate]
  have := Nat.mul_le_mul_left ticks hd
  omega

/-- All output bits agree with the directly fetched native instruction, for every row
of every input including repeated PCs and out-of-range addresses. -/
theorem eval_fetch {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r))
    (x : BitString (ticks * pcBits p.length)) (j : Fin ticks) :
    let pc := (BitString.equivFin _ (BitString.block x j)).val
    BitString.block ((fetch w ticks p).eval interpretation x) j = decoded w (fields p[pc]?) := by
  simp [fetch, compactLookup, Circuit.eval_comp, block_blockMap, atPC, eval_decoder]

/-- Packed opcode and operand widths suffice to represent every valid PC and one past
the end, with at most two padded table rows per reserved program address. -/
theorem pc_table_bounds (length : ℕ) :
    length < 2 ^ pcBits length ∧ 2 ^ pcBits length ≤ 2 * (length + 1) :=
  ⟨Nat.le_pow_clog (by decide) _, Nat.pow_clog_le_mul (by decide) (Nat.succ_ne_zero _)⟩

private theorem find_self {α : Type*} [DecidableEq α] (k : α) (xs : List α) (h : k ∈ xs) :
    xs.find? (fun i => decide (k = i)) = some k := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : k = a
    · subst a; simp
    · simp [ha, ih ((List.mem_cons.mp h).resolve_left ha)]

/-- Read the selected opcode and operand buses as a native instruction. A missing
selector or an invalid register index produces a faulting fetch. -/
def readInstruction (r w : ℕ) (x : BitString (32 + (w + (w + w)))) :
    Option (Instruction .exact r) := do
  let tag ← (List.finRange 32).find? (fun i => x (Fin.castAdd _ i))
  let arg := x ∘ Fin.natAdd 32
  let high := arg ∘ Fin.natAdd w
  decode r ⟨tag, BitString.equivFin w (arg ∘ Fin.castAdd _),
    BitString.equivFin w (high ∘ Fin.castAdd w), BitString.equivFin w (high ∘ Fin.natAdd w)⟩

/-- The actual decoded circuit row equals the native instruction lookup when that
row's register indices and immediates are representable in the chosen bus width. -/
theorem readInstruction_fetch {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r))
    (x : BitString (ticks * pcBits p.length)) (j : Fin ticks) :
    let pc := (BitString.equivFin _ (BitString.block x j)).val
    let f := fields p[pc]?
    Fits w f.a → Fits w f.b → Fits w f.c →
      readInstruction r w (BitString.block ((fetch w ticks p).eval interpretation x) j) =
        p[pc]? := by
  intro pc f ha hb hc
  rw [eval_fetch]
  change readInstruction r w (decoded w f) = p[pc]?
  have hfind := find_self f.opcode (List.finRange 32) (by simp)
  have hv (v : ℕ) (h : Fits w v) : (BitString.equivFin w (word w v) : ℕ) = v := by
    simp [word, Fin.ofNat, Nat.mod_eq_of_lt h]
  simp only [readInstruction, decoded, arguments, Fin.append_left, Fin.append_right,
    Function.comp_def, hfind, Option.bind_eq_bind, Option.bind_some, hv _ ha, hv _ hb, hv _ hc]
  exact decode_fields _

end Cslib.WordRAM.RegisterTrace.Compiler
