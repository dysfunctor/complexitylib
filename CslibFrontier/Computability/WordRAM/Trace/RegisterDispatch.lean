/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.DynamicAdd
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Shared opcode dispatch for register-writing operations

The fetched opcode selects immediate, copy, width, addition, bitwise AND, OR or XOR.
Each tick computes two addressed reads, one carry-aware addition and one masked
register write. The opcode indicators choose the word and its fault flag.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean

/-- Native register operations sharing two reads and a single selected writeback. -/
inductive WriteKind where
  | literal | copy | width | add | bitAnd | bitOr | bitXor
  deriving DecidableEq

/-- The instruction executed by this opcode. The immediate is used by literal loads. -/
def WriteKind.native {r : ℕ} (k : WriteKind) (d a b : Fin r) (v : ℕ) : Op .exact r :=
  match k with
  | .literal => .const d v
  | .copy => .copy d a
  | .width => .exactWidth d
  | .add => .exactBin .add d a b
  | .bitAnd => .exactBin .and d a b
  | .bitOr => .exactBin .or d a b
  | .bitXor => .exactBin .xor d a b

private def WriteKind.tag : WriteKind → Fin 32
  | .literal => 1 | .copy => 2 | .width => 3 | .add => 4
  | .bitAnd => 9 | .bitOr => 10 | .bitXor => 11

private def WriteKind.second (k : WriteKind) (a v : ℕ) : ℕ :=
  match k with | .literal => v | .width => 0 | _ => a

private def WriteKind.third (k : WriteKind) (b : ℕ) : ℕ :=
  match k with | .literal | .copy | .width => 0 | _ => b

private theorem fields_native {r : ℕ} (k : WriteKind) (d a b : Fin r) (v : ℕ) :
    fields (some (.native (.op (k.native d a b v)))) =
      ⟨k.tag, d.val, k.second a v, k.third b⟩ := by
  cases k <;> simp [WriteKind.native, WriteKind.tag, WriteKind.second, WriteKind.third,
    fields, binaryTag, Op.exactBin, Op.exactWidth]

/-- Width of the one-hot opcode and three word buses. -/
abbrev aluWidth (w : ℕ) := 32 + (w + (w + w))

private def selectTemplate (val : Bool) : Formula signature 11 :=
  let v := fun i : Fin 11 => Formula.input i
  ((((((v 0).and (v 7)).or ((v 1).and (v 8))).or ((v 2).and (Formula.const val))).or
    ((v 3).and (v 10))).or (((v 4).and ((v 8).and (v 9))).or
      (((v 5).and ((v 8).or (v 9))).or ((v 6).and ((v 8).xor (v 9))))))

private def selectWires (w : ℕ) (i : Fin w) : Fin 11 → Fin (aluWidth w + (w + 1)) :=
  let pin := Fin.castAdd (w + 1)
  let on := fun k : Fin 32 => pin (Fin.castAdd _ k)
  let arg := pin ∘ Fin.natAdd 32
  ![on 1, on 2, on 3, on 4, on 9, on 10, on 11, arg (Fin.castAdd _ i),
    arg (Fin.natAdd w (Fin.castAdd w i)), arg (Fin.natAdd w (Fin.natAdd w i)),
    Fin.natAdd (aluWidth w) i.castSucc]

private def selectBit (w : ℕ) (i : Fin w) : Formula signature (aluWidth w + (w + 1)) :=
  (selectTemplate (word w w i)).rename (selectWires w i)

/-- Opcode-selected word result followed by its overflow flag. -/
def wordALU (w : ℕ) : Circuit signature (aluWidth w) (w + 1) :=
  let args := Fin.natAdd 32 ∘ Fin.natAdd w
  let sum := (addWords w).comp (Circuit.wiring signature args)
  let flag := (Formula.input (Fin.castAdd (w + 1) (Fin.castAdd _ (4 : Fin 32)))).and
    (.input (Fin.natAdd (aluWidth w) (Fin.last w)))
  ((Circuit.pi fun i => (selectBit w i).toCircuit).append flag.toCircuit).comp
    ((Circuit.id signature _).append sum)

private def lowWord {w : ℕ} (x : BitString w) : BitString (w + 1) :=
  Fin.append x (fun _ => false)

private def WriteKind.result {w : ℕ} (k : WriteKind) (imm a b : BitString w) : BitString (w + 1) :=
  match k with
  | .literal => lowWord imm
  | .copy => lowWord a
  | .width => lowWord (word w w)
  | .add => (addWords w).eval interpretation (Fin.append a b)
  | .bitAnd => lowWord (fun i => a i && b i)
  | .bitOr => lowWord (fun i => a i || b i)
  | .bitXor => lowWord (fun i => a i ^^ b i)

private theorem eval_alu {w : ℕ} (k : WriteKind) (imm a b : BitString w) :
    (wordALU w).eval interpretation (Fin.append (fun i => decide (k.tag = i))
      (Fin.append imm (Fin.append a b))) = k.result imm a b := by
  have hr (j : Fin w) : Fin.append a b (j.addNat w) = b j := by
    rw [show j.addNat w = Fin.natAdd w j by apply Fin.ext; exact Nat.add_comm _ _]
    exact Fin.append_right a b j
  have hl (x : BitString (aluWidth w)) (s : BitString (w + 1)) :
      Fin.append x s (Fin.last (aluWidth w + w)) = s (Fin.natAdd w (0 : Fin 1)) := by
    rw [show Fin.last (aluWidth w + w) = Fin.natAdd (aluWidth w) (Fin.last w) from rfl,
      Fin.append_right]
    rfl
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [show Fin.last w = Fin.natAdd w (0 : Fin 1) from rfl]
    cases k <;> simp [wordALU, selectBit, selectTemplate, selectWires, WriteKind.tag,
      WriteKind.result, lowWord, circuit_simps, Function.comp_def, hl]
  | cast j =>
    rw [show j.castSucc = Fin.castAdd 1 j from rfl]
    cases k <;> simp [wordALU, selectBit, selectTemplate, selectWires, WriteKind.tag,
      WriteKind.result, lowWord, circuit_simps, Function.comp_def, hr]; rfl

/-- Read a total register file for the argument lookup, with a zero word out of range. -/
private def readFile {r w : ℕ} (x : BitString (r * w)) (i : ℕ) : BitString w :=
  if h : i < r then BitString.block x ⟨i, h⟩ else fun _ => false

private theorem eval_read {r w : ℕ} (x : BitString (r * w)) (i : ℕ) (hi : Fits w i) :
    (registerRead r w).eval interpretation (Fin.append (word w i) x) = readFile x i := by
  have hv : (BitString.equivFin w (word w i)).val = i := by
    simp [word, Fin.ofNat, Nat.mod_eq_of_lt hi]
  unfold readFile
  split
  · exact eval_registerRead _ _ _ hv
  · apply eval_registerRead_outside; omega

/-- Shared writeback datapath on an entire decoded instruction row followed by the register file. -/
def registerDispatch (r w : ℕ) : Circuit signature (aluWidth w + r * w) (r * w + 1) :=
  let regs := Circuit.wiring signature (Fin.natAdd (aluWidth w))
  let row := Fin.castAdd (r * w)
  let arg := row ∘ Fin.natAdd 32
  let mask := (registerMask r w).comp (Circuit.wiring signature (arg ∘ Fin.castAdd (w + w)))
  let left := Circuit.wiring signature (arg ∘ Fin.natAdd w ∘ Fin.castAdd w)
  let right := Circuit.wiring signature (arg ∘ Fin.natAdd w ∘ Fin.natAdd w)
  let get := fun c => (registerRead r w).comp (c.append regs)
  let ops := (Circuit.wiring signature (row ∘ Fin.castAdd _)).append
    (left.append ((get left).append (get right)))
  (registerWrite r w).comp (mask.append (regs.append ((wordALU w).comp ops)))

private theorem eval_dispatch {r w : ℕ} (k : WriteKind) (d : Fin r) (i j : ℕ)
    (x : BitString (r * w)) (hd : Fits w d.val) (hi : Fits w i) (hj : Fits w j) :
    (registerDispatch r w).eval interpretation (Fin.append (decoded w ⟨k.tag,d.val,i,j⟩) x) =
      (registerWrite r w).eval interpretation (Fin.append (fun q : Fin r => decide (d.val = q.val))
        (Fin.append x (k.result (word w i) (readFile x i) (readFile x j)))) := by
  have hval : (BitString.equivFin w (word w d.val)).val = d.val := by
    simp [word, Fin.ofNat, Nat.mod_eq_of_lt hd]
  simp only [registerDispatch, decoded_eq, Circuit.eval_comp, Circuit.eval_append,
    Circuit.eval_wiring, Function.comp_def, Fin.append_left, Fin.append_right, eval_registerMask,
    hval, eval_read x i hi, eval_read x j hj, eval_alu]


/-- Read a register file and fault flag as the outcome of a sequential writing instruction. -/
@[expose] def writeOutcome {r w : ℕ} (out : BitString (r * w + 1)) (pc : ℕ)
    (mem : ℕ → ℕ) : Outcome r :=
  if out (Fin.last (r * w)) then .fault else .next ⟨pc + 1, regWords (Fin.init out), mem⟩

private theorem outcome_low {r w : ℕ} (dst : Fin r) (x : BitString (r * w)) (bits : BitString w)
    (pc : ℕ) (mem : ℕ → ℕ) :
    writeOutcome ((registerWrite r w).eval interpretation (Fin.append
      (fun i : Fin r => decide (dst.val = i.val)) (Fin.append x (lowWord bits)))) pc mem =
      .next ⟨pc + 1, (Data.mk (regWords x) mem).set dst (BitString.equivFin w bits)⟩ := by
  obtain ⟨hc, hr⟩ := eval_registerWrite dst x (lowWord bits)
  have hlast : lowWord bits (Fin.last w) = false := Fin.append_right _ _ (0 : Fin 1)
  have hlow : Fin.init (lowWord bits) = bits := by
    funext j
    change Fin.append bits (fun _ : Fin 1 => false) (Fin.castAdd 1 j) = bits j
    exact Fin.append_left _ _ j
  simp only [writeOutcome, hc, hlast, Bool.false_eq_true, ↓reduceIte, Data.set]
  congr 3
  funext i
  change (BitString.equivFin _ (BitString.block _ i)).val = _
  rw [hr, hlow]
  by_cases hi : i = dst <;> simp [hi, regWords]

private theorem written_add {r w : ℕ} (dst a b : Fin r) (x : BitString (r * w)) :
    (registerWrite r w).eval interpretation (Fin.append (fun i : Fin r => decide (dst.val = i.val))
      (Fin.append x ((addWords w).eval interpretation
        (Fin.append (BitString.block x a) (BitString.block x b))))) =
      (addRegisters w dst a b).eval interpretation x := by
  obtain ⟨hl, hrs⟩ := eval_registerWrite dst x
    ((addWords w).eval interpretation (Fin.append (BitString.block x a) (BitString.block x b)))
  obtain ⟨hl', hrs'⟩ := eval_registers dst a b x
  funext j
  induction j using Fin.lastCases with
  | last => exact hl.trans hl'.symm
  | cast j =>
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact congrFun ((hrs i).trans (hrs' i).symm) k

private theorem val_bits {w v : ℕ} (x : BitString w) (hv : Fits w v)
    (h : ∀ i : Fin w, v.testBit i.val = x i) : (BitString.equivFin w x).val = v := by
  have he : (BitString.equivFin w).symm ⟨v,hv⟩ = x := by
    funext i; exact (BitString.equivFin_symm_apply _ _).trans (h i)
  rw [← he, Equiv.apply_symm_apply]

private theorem val_and {w : ℕ} (a b : BitString w) :
    (BitString.equivFin w (fun i => a i && b i)).val =
      (BitString.equivFin w a).val &&& (BitString.equivFin w b).val := by
  apply val_bits _ (Nat.and_lt_two_pow _ (BitString.equivFin w b).isLt)
  intro i; simp [BitString.testBit_equivFin]

private theorem val_or {w : ℕ} (a b : BitString w) :
    (BitString.equivFin w (fun i => a i || b i)).val =
      (BitString.equivFin w a).val ||| (BitString.equivFin w b).val := by
  apply val_bits _ (Nat.or_lt_two_pow (BitString.equivFin w a).isLt (BitString.equivFin w b).isLt)
  intro i; simp [BitString.testBit_equivFin]

private theorem val_xor {w : ℕ} (a b : BitString w) :
    (BitString.equivFin w (fun i => a i ^^ b i)).val =
      (BitString.equivFin w a).val ^^^ (BitString.equivFin w b).val := by
  apply val_bits _ (Nat.xor_lt_two_pow (BitString.equivFin w a).isLt (BitString.equivFin w b).isLt)
  intro i; simp [BitString.testBit_equivFin]

private theorem step_dispatch {r w : ℕ} (p : Program .exact r) (pc : ℕ)
    (k : WriteKind) (d a b : Fin r) (v : ℕ) (x : BitString (r * w)) (mem : ℕ → ℕ)
    (hp : p[pc]? = some (.op (k.native d a b v)))
    (hd : Fits w d.val) (hi : Fits w (k.second a v)) (hj : Fits w (k.third b)) :
    step w p ⟨pc, regWords x, mem⟩ = writeOutcome ((registerDispatch r w).eval interpretation
      (Fin.append (decoded w (fields (some (.native (.op (k.native d a b v)))))) x)) pc mem := by
  rw [fields_native, eval_dispatch _ _ _ _ _ hd hi hj]
  have hreg (i : Fin r) : readFile x i = BitString.block x i := by simp [readFile, i.isLt]
  have hval (n : ℕ) (h : Fits w n) : (BitString.equivFin w (word w n)).val = n := by
    simp [word, Fin.ofNat, Nat.mod_eq_of_lt h]
  have hw : Fits w w := Nat.lt_two_pow_self
  have hand := Nat.and_lt_two_pow (regWords x a) (BitString.equivFin w (BitString.block x b)).isLt
  have hor := Nat.or_lt_two_pow (BitString.equivFin w (BitString.block x a)).isLt
    (BitString.equivFin w (BitString.block x b)).isLt
  have hxor := Nat.xor_lt_two_pow (BitString.equivFin w (BitString.block x a)).isLt
    (BitString.equivFin w (BitString.block x b)).isLt
  cases k with
  | add =>
    simp only [WriteKind.second, WriteKind.third, WriteKind.result, hreg, written_add]
    exact step_exactAdd p x d a b pc mem hp
  | literal | copy | width | bitAnd | bitOr | bitXor =>
    simp only [WriteKind.second, WriteKind.third, WriteKind.result, hreg, outcome_low]
    apply step_op hp
    simp_all [WriteKind.native, WriteKind.second, Op.eval, Op.exactWidth, Op.exactBin,
      StandardOp.evalExact, Data.put, Fits, val_and, val_or, val_xor, regWords,
      -BitString.block_apply]


private theorem size_alu (w : ℕ) :
    (wordALU w).size ≤ 20 * (w + 1) ^ 2 + 21 * w + 2 := by
  have h := size_addWords w
  have hcell (i : Fin w) : (selectBit w i).size = 21 := by
    rw [← Formula.cost_one, selectBit, Formula.cost_rename, Formula.cost_one]
    simp [selectTemplate]
  simp only [wordALU, circuit_simps, hcell, Circuit.id]
  nlinarith

/-- One dispatcher shares its two reads, word adder and destination write across the seven
opcode choices. -/
theorem size_registerDispatch (r w : ℕ) :
    (registerDispatch r w).size ≤
      14 * r * w + 3 * r + 23 * w + 20 * (w + 1) ^ 2 + 2 := by
  have hm := size_registerMask r w
  have hr := size_registerRead r w
  have hs := size_alu w
  simp only [registerDispatch, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    size_registerWrite]
  nlinarith

/-- Interleave one fetched row and its auxiliary input block at each time slot. -/
@[expose] def rowPins (q n ticks : ℕ) : Fin (ticks * (q + n)) → Fin (ticks * q + ticks * n) :=
  fun ij =>
    let pair := finProdFinEquiv.symm ij
    Fin.addCases (fun i => Fin.castAdd _ (finProdFinEquiv (pair.1,i)))
      (fun i => Fin.natAdd _ (finProdFinEquiv (pair.1,i))) pair.2

/-- Feed one shared fetched batch and each slot's auxiliary bits into a replicated datapath. -/
@[expose] def afterFetch {a q n m : ℕ} (t : ℕ) (rom : Circuit signature (t * a) (t * q))
    (c : Circuit signature (q + n) m) : Circuit signature (t * a + t * n) (t * m) :=
  (c.replicate t).comp ((Circuit.wiring signature (rowPins q n t)).comp
    ((rom.comp (Circuit.wiring signature (Fin.castAdd _))).append
      (Circuit.wiring signature (Fin.natAdd (t * a)))))

/-- Interleaving slots costs only the shared fetch and the replicated per-row gates. -/
theorem size_afterFetch {a q n m : ℕ} (t : ℕ) (rom : Circuit signature (t * a) (t * q))
    (c : Circuit signature (q + n) m) :
    (afterFetch t rom c).size = rom.size + t * c.size := by simp [afterFetch]

/-- The interleaving feeds each decoded row and the corresponding auxiliary block together. -/
theorem block_afterFetch {a q n m : ℕ} (t : ℕ) (rom : Circuit signature (t * a) (t * q))
    (c : Circuit signature (q + n) m) (pcs : BitString (t * a)) (xs : BitString (t * n))
    (j : Fin t) :
    BitString.block ((afterFetch t rom c).eval interpretation (Fin.append pcs xs)) j =
      c.eval interpretation (Fin.append (BitString.block (rom.eval interpretation pcs) j)
        (BitString.block xs j)) := by
  simp only [afterFetch, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
    Circuit.eval_replicate, block_blockMap, Function.comp_def, Fin.append_left, Fin.append_right]
  apply congrArg (c.eval interpretation)
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    simp only [BitString.block_apply, rowPins, Equiv.symm_apply_apply, Fin.addCases_left,
      Fin.addCases_right, Fin.append_left, Fin.append_right]

/-- Apply a decoded-row datapath at every trace slot, wiring the full decoded opcode and its
operand buses from a single shared fetch alongside each slot's auxiliary inputs. -/
def batchRows {r w n m : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (c : Circuit signature (aluWidth w + n) m) :
    Circuit signature (ticks * pcBits p.length + ticks * n) (ticks * m) :=
  afterFetch ticks (fetch w ticks p) c

/-- Only the per-slot circuit is replicated in the batch. -/
theorem size_batchRows {r w n m : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (c : Circuit signature (aluWidth w + n) m) :
    (batchRows ticks p c).size = (fetch w ticks p).size + ticks * c.size := by
  exact size_afterFetch _ _ _

/-- Each slot receives its own exact decoded instruction fields and auxiliary inputs. -/
theorem block_batchRows {r w n m : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (c : Circuit signature (aluWidth w + n) m) (pcs : BitString (ticks * pcBits p.length))
    (xs : BitString (ticks * n)) (j : Fin ticks) :
    let pc := (BitString.equivFin _ (BitString.block pcs j)).val
    BitString.block ((batchRows ticks p c).eval interpretation (Fin.append pcs xs)) j =
      c.eval interpretation (Fin.append (decoded w (fields p[pc]?)) (BitString.block xs j)) := by
  dsimp only
  rw [← eval_fetch w ticks p pcs j]
  exact block_afterFetch ticks _ c pcs xs j

/-- Apply a register datapath at every trace slot, wiring the full decoded opcode and its
operand buses from a single shared fetch alongside each slot's register bits. -/
def batchRegisterRows {r w m : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (c : Circuit signature (aluWidth w + r * w) m) :
    Circuit signature (ticks * pcBits p.length + ticks * (r * w)) (ticks * m) :=
  batchRows ticks p c

/-- Only the per-slot circuit is replicated in the batch. -/
theorem size_batchRegisterRows {r w m : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (c : Circuit signature (aluWidth w + r * w) m) :
    (batchRegisterRows ticks p c).size = (fetch w ticks p).size + ticks * c.size := by
  exact size_batchRows ticks p c

/-- Each slot receives its own exact decoded instruction fields and register file. -/
theorem block_batchRegisterRows {r w m : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (c : Circuit signature (aluWidth w + r * w) m) (pcs : BitString (ticks * pcBits p.length))
    (xs : BitString (ticks * (r * w))) (j : Fin ticks) :
    let pc := (BitString.equivFin _ (BitString.block pcs j)).val
    BitString.block ((batchRegisterRows ticks p c).eval interpretation (Fin.append pcs xs)) j =
      c.eval interpretation (Fin.append (decoded w (fields p[pc]?)) (BitString.block xs j)) := by
  exact block_batchRows ticks p c pcs xs j

/-- On each of the supported register-writing instructions the same fetched-opcode circuit
implements the actual native step, including register aliasing and addition faults. Only the
three fields used to encode the particular instruction must fit the bus. -/
theorem step_batchRegisterDispatch {r w : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (pcs : BitString (ticks * pcBits p.length)) (xs : BitString (ticks * (r * w))) (j : Fin ticks)
    (k : WriteKind) (d a b : Fin r) (v : ℕ) (mem : ℕ → ℕ) :
    let pc := (BitString.equivFin _ (BitString.block pcs j)).val
    let instr := Jobs.Instruction.native (.op (k.native d a b v))
    let f := fields (some instr)
    Fits w f.a → Fits w f.b → Fits w f.c → p[pc]? = some instr →
    let batch := batchRegisterRows ticks p (registerDispatch r w)
    let out := BitString.block (batch.eval interpretation (Fin.append pcs xs)) j
    step w (Jobs.erase p) ⟨pc, regWords (BitString.block xs j), mem⟩ = writeOutcome out pc mem := by
  intro pc instr f hd hi hj hp
  dsimp only
  rw [block_batchRegisterRows]
  change step w _ _ = writeOutcome ((registerDispatch r w).eval interpretation
    (Fin.append (decoded w (fields p[pc]?)) (BitString.block xs j))) pc mem
  rw [hp]
  have he : (Jobs.erase p)[pc]? = some (.op (k.native d a b v)) := by
    rw [Jobs.getElem?_erase, hp]
    simp [instr]
  change Fits w (fields (some (.native (.op (k.native d a b v))))).a at hd
  change Fits w (fields (some (.native (.op (k.native d a b v))))).b at hi
  change Fits w (fields (some (.native (.op (k.native d a b v))))).c at hj
  rw [fields_native] at hd hi hj
  exact step_dispatch _ pc k d a b v _ mem he hd hi hj


open Turing.MultiTapeTM ComputableInPolyTime

private theorem selectBit_poly {α : Type} {enc : α ↪ List Bool} {w : α → ℕ}
    {j : (v : α) → Fin (w v)}
    (hw : ComputableInPolyTime w enc encUnary)
    (hj : ComputableInPolyTime (fun v => (j v).val) enc encUnary) :
    ComputableInPolyTime (fun v => (selectBit (w v) (j v)).toCircuit.code) enc encCode := by
  have hwb := unary_to_binary.comp hw
  have hjb := unary_to_binary.comp hj
  have hn : ComputableInPolyTime (fun v => aluWidth (w v) + (w v + 1)) enc encNat := by
    unfold aluWidth; fun_prop
  have hbit : ComputableInPolyTime (fun v => word (w v) (w v) (j v)) enc encBool := by
    simpa only [word, BitString.equivFin_symm_apply, Fin.val_ofNat,
      Nat.mod_eq_of_lt Nat.lt_two_pow_self, Function.comp_apply] using binary_testBit hwb hj
  let cell := fun val (v : α) => Boolean.formulaCode (aluWidth (w v) + (w v + 1))
    (selectTemplate val) (fun i => (selectWires (w v) (j v) i).val)
  have hcell (val : Bool) : ComputableInPolyTime (cell val) enc encCode := by
    apply computableInPolyTime_formulaCode _ hn
    intro i
    fin_cases i <;> dsimp [selectWires, aluWidth] <;> fun_prop
  have he (v : α) : (selectBit (w v) (j v)).toCircuit.code =
      if word (w v) (w v) (j v) then cell true v else cell false v := by
    have hc := Boolean.formulaCode_eq_code (selectTemplate (word (w v) (w v) (j v)))
      (selectWires (w v) (j v))
    have h : (selectBit (w v) (j v)).toCircuit.code = cell (word (w v) (w v) (j v)) v := hc.symm
    rw [h]
    cases word (w v) (w v) (j v) <;> rfl
  simp only [he]
  exact ite' (by simpa using hbit) (hcell true) (hcell false)

/-- A native polynomial-time generator emits the seven-opcode ALU's full gate and output code
from its unary width, including the width constant and the shared carry circuit. -/
theorem computableInPolyTime_wordALU :
    ComputableInPolyTime (fun w => (wordALU w).code) encUnary encCode := by
  have hw := id' (encIn := encUnary)
  have hwb := unary_to_binary.comp hw
  have hn : ComputableInPolyTime (fun w => aluWidth w + (w + 1)) encUnary encNat := by
    unfold aluWidth; fun_prop
  have hp : Circuit.ComputableCircuitCode
      (fun w => Circuit.pi fun i => (selectBit w i).toCircuit) encUnary encOp := by
    apply Circuit.computableCircuitCode_pi hn hw
    apply Circuit.computableCircuitCode_of_computableInPolyTime
    apply selectBit_poly
    · exact Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := Circuit.encWithFinUnary
        encUnary (fun w => w)))
    · exact Circuit.computableInPolyTime_withFinUnary_val (id' (encIn := Circuit.encWithFinUnary
        encUnary (fun w => w)))
  have hf : Circuit.ComputableCircuitCode (fun w => ((Formula.input
      (Fin.castAdd (w + 1) (Fin.castAdd (w + (w + w)) (4 : Fin 32)))).and
      (.input (Fin.natAdd (aluWidth w) (Fin.last w)))).toCircuit) encUnary encOp := by
    apply Circuit.computableCircuitCode_of_computableInPolyTime
    apply computableInPolyTime_code_and_toCircuit hn <;>
      apply computableInPolyTime_code_input_toCircuit
    all_goals
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_last, aluWidth]
      fun_prop
  have hs : Circuit.ComputableCircuitCode (fun w => addWords w) encUnary encOp :=
    Circuit.computableCircuitCode_of_computableInPolyTime computableInPolyTime_addWords
  have ha : Circuit.ComputableCircuitCode
      (fun w => Circuit.wiring signature (Fin.natAdd 32 ∘ Fin.natAdd w : Fin (w + w) → _))
      encUnary encOp := by
    apply Circuit.computableCircuitCode_wiring (by fun_prop)
    let encQ := Circuit.encWithFinUnary encUnary (fun w => w + w)
    have hwq := hwb.comp (Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := encQ)))
    have hi := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := encQ))
    simp only [Function.comp_apply, Fin.val_natAdd]
    fun_prop
  have hi : Circuit.ComputableCircuitCode
      (fun w => Circuit.id signature (aluWidth w)) encUnary encOp :=
    Circuit.computableCircuitCode_id (by unfold aluWidth; fun_prop)
  have haN : ComputableInPolyTime aluWidth encUnary encNat := by unfold aluWidth; fun_prop
  exact (Circuit.computableCircuitCode_comp haN (Circuit.computableCircuitCode_append hn hp hf)
    (Circuit.computableCircuitCode_append haN hi
      (Circuit.computableCircuitCode_comp haN hs ha))).computableInPolyTime

end Cslib.WordRAM.RegisterTrace.Compiler
