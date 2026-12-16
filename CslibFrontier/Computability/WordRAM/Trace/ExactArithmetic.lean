/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RegisterDispatch
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.GetD

/-!
# Uniform checked register arithmetic for the public word RAM

A polynomial-time tape evaluator reads an actual one-hot opcode, three word buses and the
register file. It computes an exact result or signals an undefined instruction or overflow.
A shift exponent is capped before constructing a power of two. Generic Boolean compilation
then certifies polynomial-time generation and polynomial size for the complete datapath,
including dynamic operand selection and writeback.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.ExactArithmetic

open Circuits Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime

/-- Compute a result or a number outside the word range. Immediate and source values come
from the fetched operand and register buses. The shift cap preserves success and fault. -/
@[expose] def result (w tag imm a b : ℕ) : ℕ :=
  if tag = 1 then imm else if tag = 2 then a else if tag = 3 then w
  else if tag = 4 then a + b else if tag = 5 then (if b ≤ a then a - b else 2 ^ w)
  else if tag = 6 then a * b else if tag = 7 then (if b = 0 then 2 ^ w else a / b)
  else if tag = 8 then (if b = 0 then 2 ^ w else a % b)
  else if tag = 9 then a &&& b else if tag = 10 then a ||| b else if tag = 11 then a ^^^ b
  else if tag = 12 then a * 2 ^ min w b else if tag = 13 then a >>> b else 2 ^ w

/-- The exact word write succeeds precisely for values representable at this width. -/
def checked (w n : ℕ) : Option ℕ := if Fits w n then some n else none

private theorem capped_shift (w a b : ℕ) :
    checked w (a * 2 ^ min w b) = checked w (a <<< b) := by
  rw [Nat.shiftLeft_eq]
  by_cases hb : b ≤ w
  · rw [Nat.min_eq_right hb]
  rw [Nat.min_eq_left (by omega)]
  by_cases ha : a = 0
  · simp [ha]
  have h1 := Nat.le_mul_of_pos_left (2 ^ w) (by omega : 0 < a)
  have h2 := (Nat.pow_le_pow_right Nat.two_pos (by omega : w ≤ b)).trans
    (Nat.le_mul_of_pos_left (2 ^ b) (by omega : 0 < a))
  simp [checked, Fits, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2]

/-- The numeric check agrees with all ten exact native binary operations, including
underflow, zero divisors and shifts whose exponent is itself a full word. -/
theorem checked_binary (w : ℕ) (op : BinOp) (imm a b : ℕ) :
    checked w (result w (Uniform.binaryTag op) imm a b) =
      (op.evalExact a b).bind (checked w) := by
  cases op <;> simp [result, Uniform.binaryTag, capped_shift]
  all_goals split <;> simp_all [checked, Fits]

/-- Read a little-endian register block, capping the tape index by the register count. -/
@[expose] def readReg (r w i : ℕ) (regs : List Bool) : ℕ :=
  ofBits ((regs.drop (min r i * w)).take w)

private def writeTape (r w d v : ℕ) (regs : List Bool) : List Bool :=
  (List.range (r * w)).map (fun j =>
    if j / w = d then v.testBit (j % w) else regs.getD j false) ++ [decide (2 ^ w ≤ v)]

/-- Read the first asserted opcode, three operand words and the remaining tape.
The arithmetic and control evaluators share this layout on arbitrary inputs. -/
@[expose] def withDecoded (w : ℕ) (u : List Bool)
    (k : ℕ → ℕ → ℕ → ℕ → List Bool → List Bool) : List Bool :=
  let tag := (u.take 32).idxOf true
  let args := u.drop 32
  let d := ofBits (args.take w)
  let rest := args.drop w
  let i := ofBits (rest.take w)
  let high := rest.drop w
  let j := ofBits (high.take w)
  k tag d i j (high.drop w)

/-- Evaluate a decoded instruction row followed by its register bits. The output contains
the complete next register file and a fault bit. It has the same width on malformed inputs. -/
def runTape (r w : ℕ) (u : List Bool) : List Bool :=
  withDecoded w u fun tag d i j regs =>
    writeTape r w d (result w tag i (readReg r w i regs) (readReg r w j regs)) regs

private theorem result_poly {α : Type} {enc : α ↪ List Bool} {w t v a b : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hv : ComputableInPolyTime v enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => result (w x) (t x) (v x) (a x) (b x)) enc encNat := by
  have hwb := unary_to_binary.comp hw
  have hrem := binary_mod' ha hb
  have hpow := binary_two_pow.comp hw
  have hshift := binary_two_pow.comp (binary_min_unary' hw hb)
  unfold result
  fun_prop

/-- Read a computed register address within polynomial time. -/
theorem readReg_poly {α : Type} {enc : α ↪ List Bool} {r w i : α → ℕ}
    {regs : α → List Bool} (hr : ComputableInPolyTime r enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hi : ComputableInPolyTime i enc encNat)
    (hx : ComputableInPolyTime regs enc encBits) :
    ComputableInPolyTime (fun x => readReg (r x) (w x) (i x) (regs x)) enc encNat := by
  exact bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hx
    (unary_mul' (binary_min_unary' hr hi) hw)) hw)

private theorem writeTape_poly {α : Type} {enc : α ↪ List Bool} {r w d v : α → ℕ}
    {regs : α → List Bool} (hr : ComputableInPolyTime r enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) (hd : ComputableInPolyTime d enc encNat)
    (hv : ComputableInPolyTime v enc encNat) (hx : ComputableInPolyTime regs enc encBits) :
    ComputableInPolyTime (fun x => writeTape (r x) (w x) (d x) (v x) (regs x)) enc encBits := by
  unfold writeTape
  apply bitsAppend
  · apply mapToBitsWithInput (range.comp (unary_mul' hr hw))
    have hq := fst enc encUnary
    have hj := snd enc encUnary
    have hwq := hw.comp hq
    have hdq := hd.comp hq
    have hvq := hv.comp hq
    have hxq := hx.comp hq
    have hjd := unary_to_binary.comp (unary_div' hj hwq)
    have hjm := unary_mod' hj hwq
    apply ite_decide (decide_eq' hjd hdq) (binary_testBit hvq hjm)
    exact bitsGetDWithInput hxq hj false
  · have hp := binary_two_pow.comp hw
    apply bitsCons _ (const [])
    fun_prop

/-- A polynomial-time computation on decoded fields runs in polynomial time on raw tape. -/
theorem withDecoded_poly {α : Type} {enc : α ↪ List Bool} {w : α → ℕ} {u : α → List Bool}
    {k : α → ℕ → ℕ → ℕ → ℕ → List Bool → List Bool}
    (hw : ComputableInPolyTime w enc encUnary) (hu : ComputableInPolyTime u enc encBits)
    (hk : ∀ {t a b c : α → ℕ} {rest : α → List Bool},
      ComputableInPolyTime t enc encNat → ComputableInPolyTime a enc encNat →
      ComputableInPolyTime b enc encNat → ComputableInPolyTime c enc encNat →
      ComputableInPolyTime rest enc encBits →
      ComputableInPolyTime (fun x => k x (t x) (a x) (b x) (c x) (rest x)) enc encBits) :
    ComputableInPolyTime (fun x => withDecoded (w x) (u x) (k x)) enc encBits := by
  unfold withDecoded
  apply hk
  · exact unary_to_binary.comp (idxOfWithInput
      (bitsToList.comp (bitsTakeWithInput hu (const 32))) (const true))
  all_goals fun_prop

/-- Native polynomial-time evaluation from unary register count and width, on arbitrary raw
input bits. It bounds the indices and the output before emitting unary work tapes. -/
theorem runTape_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => runTape p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  have hpar := fst (encProd encUnary encUnary) encBits
  have hr := (fst encUnary encUnary).comp hpar
  have hw := (snd encUnary encUnary).comp hpar
  have hu := snd (encProd encUnary encUnary) encBits
  unfold runTape
  apply withDecoded_poly hw hu
  intro t d i j regs ht hd hi hj hx
  exact writeTape_poly hr hw hd (result_poly hw ht hi (readReg_poly hr hw hi hx)
    (readReg_poly hr hw hj hx)) hx


/-- The unique asserted opcode wire is recovered by scanning from the first bit. -/
theorem oneHotIndex {n : ℕ} (h : n < 32) :
    (List.ofFn (fun i : Fin 32 => decide (n = i))).idxOf true = n := by
  let tags := List.ofFn (fun i : Fin 32 => decide (n = i))
  have hm : true ∈ tags := List.mem_ofFn.mpr ⟨⟨n, h⟩, by simp⟩
  have hi := List.idxOf_lt_length_iff.mpr hm
  have hg := List.getElem_idxOf hi
  simp only [tags, List.getElem_ofFn, decide_eq_true_eq] at hg
  exact hg.symm

/-- Reading the packed register file agrees with its word-valued interpretation. -/
theorem readReg_eq {r w : ℕ} (x : BitString (r * w)) (i : Fin r) :
    readReg r w i (List.ofFn x) = regWords x i := by
  have he := BitString.listBlock_ofFn x i
  simp only [readReg, Nat.min_eq_right i.isLt.le]
  rw [← BitString.listBlock, he, ofBits_ofFn]
  rfl

/-- Reading a decoded row recovers its fields and leaves the suffix untouched. -/
theorem withDecoded_append {w : ℕ} {f : Uniform.Record} (ho : f.opcode < 32)
    (ha : Fits w f.first) (hb : Fits w f.second) (hc : Fits w f.third)
    (tail : List Bool) (k : ℕ → ℕ → ℕ → ℕ → List Bool → List Bool) :
    withDecoded w (List.ofFn (decoded w f) ++ tail) k =
      k f.opcode f.first f.second f.third tail := by
  simp (disch := simp) only [withDecoded, decoded_eq, List.ofFn_fin_append, List.append_assoc,
    List.take_left', List.drop_left', oneHotIndex ho, ofBits_ofFn, word, Equiv.apply_symm_apply,
    Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

private def written {r w : ℕ} (d v : ℕ) (x : BitString (r * w)) : BitString (r * w + 1) :=
  Fin.append (fun j => if j.val / w = d then v.testBit (j.val % w) else x j)
    (fun _ => decide (2 ^ w ≤ v))

private theorem writeTape_bits {r w : ℕ} (d v : ℕ) (x : BitString (r * w)) :
    writeTape r w d v (List.ofFn x) = List.ofFn (written d v x) := by
  rw [written, List.ofFn_fin_append, writeTape]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k h₁ h₂
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hk : k < (List.ofFn x).length := by simpa using h₂
    rw [List.getD_eq_getElem _ _ hk, List.getElem_ofFn]

private def after {r w : ℕ} (x : BitString (r * w)) (dst : Fin r) (pc : ℕ)
    (mem : ℕ → ℕ) : Option ℕ → Outcome r
  | none => .fault
  | some v => .next ⟨pc + 1, Function.update (regWords x) dst v, mem⟩

-- The destination may be outside the register bank and the result may overflow.
-- Either way the low bits still describe the actual output wires.
private theorem written_reg {r w : ℕ} (d v : ℕ) (x : BitString (r * w)) (i : Fin r) :
    regWords (Fin.init (written d v x)) i = if i.val = d then v % 2 ^ w else regWords x i := by
  have block : BitString.block (Fin.init (written d v x)) i =
      if i.val = d then word w v else BitString.block x i := by
    funext k
    have hq : (finProdFinEquiv (i,k)).val / w = i.val := by
      simp [finProdFinEquiv_apply_val, Nat.add_mul_div_left, k.pos, Nat.div_eq_of_lt k.isLt]
    have hm : (finProdFinEquiv (i,k)).val % w = k.val := by
      simp [finProdFinEquiv_apply_val, Nat.mod_eq_of_lt k.isLt]
    simp only [BitString.block_apply, Fin.init, written,
      show (finProdFinEquiv (i,k)).castSucc = Fin.castAdd 1 (finProdFinEquiv (i,k)) from rfl,
      Fin.append_left, hq, hm, ite_apply, word, BitString.equivFin_symm_apply, Fin.val_ofNat,
      Nat.testBit_mod_two_pow, k.isLt, decide_true, Bool.true_and]
  simp only [regWords, block, apply_ite (BitString.equivFin w), apply_ite Fin.val,
    word, Equiv.apply_symm_apply, Fin.val_ofNat]

private theorem written_outcome {r w : ℕ} (dst : Fin r) (v : ℕ) (x : BitString (r * w))
    (pc : ℕ) (mem : ℕ → ℕ) :
    writeOutcome (written dst.val v x) pc mem = after x dst pc mem (checked w v) := by
  have hf : written dst.val v x (Fin.last (r * w)) = decide (2 ^ w ≤ v) :=
    Fin.append_right _ _ (0 : Fin 1)
  by_cases hv : Fits w v
  · have hn := Nat.not_le.mpr hv
    simp only [writeOutcome, hf, hn, decide_false, Bool.false_eq_true, ↓reduceIte,
      checked, hv, after]
    congr 3
    funext i
    rw [written_reg, Nat.mod_eq_of_lt hv]
    simp only [Function.update_apply, Fin.ext_iff]
  · have hn : 2 ^ w ≤ v := Nat.le_of_not_gt hv
    simp [writeOutcome, hf, hn, checked, hv, after]

/-- A generated family for any unary register count and width, including full register
addressing. The gate list and output wires have a native polynomial-time constructor. -/
structure Family where
  /-- One multi-output Boolean circuit at each register count and word width. -/
  circuitry : (r w : ℕ) → Circuit signature (aluWidth w + r * w) (r * w + 1)
  /-- Polynomial-time generation of the binary code. -/
  uniform : ComputableInPolyTime (fun q : ℕ × ℕ => (circuitry q.1 q.2).code)
    (encProd encUnary encUnary) encCode
  /-- One size polynomial works at every pair of widths. -/
  bound : Polynomial ℕ
  /-- Gate count charged against the unary parameter encoding. -/
  size_le : ∀ r w, (circuitry r w).size ≤ bound.eval ((encProd encUnary encUnary) (r,w)).length
  /-- The compiled wires produce exactly the tape evaluator's bits. -/
  correct : ∀ r w (x : BitString (aluWidth w + r * w)),
    List.ofFn ((circuitry r w).eval interpretation x) = runTape r w (List.ofFn x)

/-- Compile the certified tape evaluator to a polynomial-size uniform De Morgan family. -/
theorem exists_family : Nonempty Family := by
  let arity := fun q : ℕ × ℕ => aluWidth q.2 + q.1 * q.2
  let outputs := fun q : ℕ × ℕ => q.1 * q.2 + 1
  have hn : ComputableInPolyTime arity (encProd encUnary encUnary) encUnary := by
    unfold arity aluWidth; fun_prop
  have hm : ComputableInPolyTime outputs (encProd encUnary encUnary) encUnary := by
    unfold outputs; fun_prop
  obtain ⟨cs, p, hcode, hbound, he⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hn hm runTape_poly (fun q u _ => by simp [runTape, withDecoded, writeTape, outputs])
  refine ⟨⟨fun r w => cs (r,w), hcode, p, fun r w => hbound (r,w), ?_⟩⟩
  intro r w x
  simpa only [Complexity.evalCircuitOutputs_code] using he (r,w) (List.ofFn x) (by simp [arity])


/-- Each additional slot costs one polynomial-size datapath. All slots share one program
fetch, so increasing the number of slots does not replicate the program table. -/
theorem Family.size_batch (family : Family) {r : ℕ} (w ticks : ℕ)
    (p : List (Jobs.Instruction .exact r)) :
    (batchRegisterRows ticks p (family.circuitry r w)).size ≤ (fetch w ticks p).size +
      ticks * family.bound.eval (2 * r + 1 + w) := by
  rw [size_batchRegisterRows]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simpa [length_encProd, encUnary_apply] using family.size_le r w

private theorem Family.eval_fields (family : Family) {r w : ℕ} (x : BitString (r * w))
    (f : Uniform.Record) (ho : f.opcode < 32) (hd : Fits w f.first) (hi : Fits w f.second)
    (hj : Fits w f.third) :
    (family.circuitry r w).eval interpretation (Fin.append (decoded w f) x) =
      written f.first (result w f.opcode f.second (readReg r w f.second (List.ofFn x))
        (readReg r w f.third (List.ofFn x))) x := by
  apply List.ofFn_inj.mp
  rw [family.correct, runTape, List.ofFn_fin_append, withDecoded_append ho hd hi hj,
    writeTape_bits]

/-- The low output words and overflow wire of a decoded arithmetic row, even when the
destination lies outside the register file or the computed value does not fit. -/
theorem Family.writeback (family : Family) {r w : ℕ} (x : BitString (r * w))
    (f : Uniform.Record) (ho : f.opcode < 32) (hd : Fits w f.first) (hi : Fits w f.second)
    (hj : Fits w f.third) :
    let v := result w f.opcode f.second (readReg r w f.second (List.ofFn x))
      (readReg r w f.third (List.ofFn x))
    let out := (family.circuitry r w).eval interpretation (Fin.append (decoded w f) x)
    out (Fin.last (r * w)) = decide (2 ^ w ≤ v) ∧
      ∀ i, regWords (Fin.init out) i = if i.val = f.first then v % 2 ^ w else regWords x i := by
  dsimp only
  rw [family.eval_fields x f ho hd hi hj]
  exact ⟨Fin.append_right _ _ (0 : Fin 1), written_reg _ _ x⟩

private theorem step_binary {r w : ℕ} (p : Program .exact r) (pc : ℕ) (x : BitString (r * w))
    (mem : ℕ → ℕ) (op : BinOp) (dst a b : Fin r) (hp : p[pc]? = some (.op (.exactBin op dst a b))) :
    step w p ⟨pc, regWords x, mem⟩ = after x dst pc mem
      ((op.evalExact (regWords x a) (regWords x b)).bind (checked w)) := by
  rw [step]
  simp only [hp, Op.exactBin, Op.eval, StandardOp.evalExact]
  change (match (op.evalExact (regWords x a) (regWords x b)).bind
    (fun v => (Data.mk (regWords x) mem).put w dst v) with
    | some y => Outcome.next ⟨pc + 1,y⟩ | none => Outcome.fault) = _
  cases he : op.evalExact (regWords x a) (regWords x b) with
  | none => rfl
  | some v =>
    by_cases hv : Fits w v <;> simp [hv, checked, after, Data.put, Data.set]

/-- The register-writing instructions with no memory, control or private-job effect. -/
inductive Writes {r : ℕ} : Op .exact r → Prop where
  /-- An immediate literal. -/
  | literal (dst : Fin r) (v : ℕ) : Writes (.const dst v)
  /-- Copy one register to another. -/
  | copy (dst src : Fin r) : Writes (.copy dst src)
  /-- Read the current word width. -/
  | width (dst : Fin r) : Writes (.exactWidth dst)
  /-- Any binary exact-basis arithmetic, bitwise or shift operation. -/
  | binary (op : BinOp) (dst a b : Fin r) : Writes (.exactBin op dst a b)

/-- On a native register-writing instruction, the generated state wires give its exact step. -/
theorem Family.step_row (family : Family) {r w : ℕ} (p : Program .exact r) (pc : ℕ)
    (x : BitString (r * w)) (mem : ℕ → ℕ) (o : Op .exact r) (ho : Writes o)
    (hp : p[pc]? = some (.op o)) :
    let f := fields (some (.native (.op o)))
    Fits w f.first → Fits w f.second → Fits w f.third →
    step w p ⟨pc,regWords x,mem⟩ = writeOutcome
      ((family.circuitry r w).eval interpretation (Fin.append (decoded w f) x)) pc mem := by
  intro f hd hi hj
  rw [family.eval_fields x f (fields_opcode_lt _) hd hi hj]
  cases ho with
  | binary op dst a b =>
    have h : f = ⟨Uniform.binaryTag op,dst.val,a.val,b.val⟩ := by
      simp [f, fields, Uniform.record, Op.exactBin]
    rw [h]
    simp only [readReg_eq, written_outcome, checked_binary]
    exact step_binary p pc x mem op dst a b hp
  | literal dst v =>
    have h : f = ⟨1,dst.val,v,0⟩ := by simp [f,fields,Uniform.record]
    rw [h] at hi ⊢
    simp only [written_outcome]
    simp [step, hp, result, checked, hi, after, Data.put, Data.set]
  | copy dst a =>
    have h : f = ⟨2,dst.val,a.val,0⟩ := by simp [f,fields,Uniform.record]
    rw [h]
    have hv : Fits w (regWords x a) := (BitString.equivFin w (BitString.block x a)).isLt
    simp [written_outcome, step, hp, result, readReg_eq, checked, hv, after, Data.set]
  | width dst =>
    have h : f = ⟨3,dst.val,0,0⟩ := by simp [f,fields,Uniform.record,Op.exactWidth]
    rw [h]
    have hv : Fits w w := Nat.lt_two_pow_self
    simp [written_outcome, step, hp, result, checked, hv, after, Op.exactWidth, Op.eval,
      StandardOp.evalExact, Data.put, Data.set]

/-- Every fetched register-only instruction uses the same generated datapath and produces
exactly the native public outcome. All ten binary opcodes are covered at their actual
addresses, including faults and all alias patterns. -/
theorem Family.step_batch (family : Family) {r w : ℕ} (ticks : ℕ)
    (p : List (Jobs.Instruction .exact r)) (pcs : BitString (ticks * pcBits p.length))
    (xs : BitString (ticks * (r * w))) (j : Fin ticks) (mem : ℕ → ℕ) (o : Op .exact r)
    (ho : Writes o) :
    let pc := (BitString.equivFin _ (BitString.block pcs j)).val
    let instr := Jobs.Instruction.native (.op o)
    let f := fields (some instr)
    Fits w f.first → Fits w f.second → Fits w f.third → p[pc]? = some instr →
    let c := batchRegisterRows ticks p (family.circuitry r w)
    let out := BitString.block (c.eval interpretation (Fin.append pcs xs)) j
    step w (Jobs.erase p) ⟨pc,regWords (BitString.block xs j),mem⟩ = writeOutcome out pc mem := by
  intro pc instr f hd hi hj hp
  dsimp only
  rw [block_batchRegisterRows]
  change step w _ _ = writeOutcome ((family.circuitry r w).eval interpretation
    (Fin.append (decoded w (fields p[pc]?)) (BitString.block xs j))) pc mem
  rw [hp]
  apply family.step_row _ pc _ mem o ho _ hd hi hj
  rw [Jobs.getElem?_erase, hp]
  simp [instr]

end Cslib.WordRAM.RegisterTrace.Compiler.ExactArithmetic
