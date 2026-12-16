/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
public import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Uniform checked addition for a native public RAM instruction

The adder reads two named register words, updates the destination and emits an overflow
flag. The complete binary code of this Boolean register transition can be generated in
polynomial time. The flag selects the native fault outcome on a sum outside the word range.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean

private def inputs {r : ℕ} (w : ℕ) (a b : Fin r) : Fin (w + w) → Fin (r * w) :=
  Fin.addCases (fun i => finProdFinEquiv (a, i)) (fun i => finProdFinEquiv (b, i))

private def outputIndex (r w dst pos : ℕ) : ℕ :=
  if pos < r * w then (if pos / w = dst then r * w + pos % w else pos) else r * w + w

private def outputs {r : ℕ} (w : ℕ) (dst : Fin r) (i : Fin (r * w + 1)) :
    Fin (r * w + (w + 1)) :=
  ⟨outputIndex r w dst i, by
    unfold outputIndex
    split
    · rename_i hi
      have hw : 0 < w := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hi
      have hm := Nat.mod_lt i.val hw
      split <;> omega
    · omega⟩

/-- Add two word buses with zero carry-in and retain the overflow bit. -/
def addWords (w : ℕ) : Circuit signature (w + w) (w + 1) :=
  (carryLookahead w).comp
    ((Circuit.id signature (w + w)).append (Circuit.oneGate (.const false) Fin.elim0))

/-- Boolean gates for checked native addition: all output register words are provided,
followed by one overflow bit. The two input registers and destination may coincide. -/
def addRegisters {r : ℕ} (w : ℕ) (dst a b : Fin r) : Circuit signature (r * w) (r * w + 1) :=
  (Circuit.wiring signature (outputs w dst)).comp ((Circuit.id signature (r * w)).append
    ((addWords w).comp (Circuit.wiring signature (inputs w a b))))

/-- Gate count for a single shared word addition, including the carry-in constant. -/
theorem size_addWords (w : ℕ) : (addWords w).size ≤ 20 * (w + 1) ^ 2 + 1 := by
  have := size_carryLookahead_le w
  simp only [addWords, Circuit.size_comp, Circuit.size_append, Circuit.id, Circuit.size_wiring,
    Circuit.size_oneGate, Nat.zero_add]
  omega

/-- All routing of named operands and unaffected registers is gate-free. -/
theorem size_addRegisters {r : ℕ} (w : ℕ) (dst a b : Fin r) :
    (addRegisters w dst a b).size ≤ 20 * (w + 1) ^ 2 + 1 := by
  simpa [addRegisters] using size_addWords w

/-- Read the little-endian word of a register from a flattened Boolean register file. -/
@[expose] def regWords {r w : ℕ} (x : BitString (r * w)) (i : Fin r) : ℕ :=
  BitString.equivFin w (BitString.block x i)

private theorem eval_inputs {r w : ℕ} (a b : Fin r) (x : BitString (r * w)) :
    x ∘ inputs w a b = Fin.append (BitString.block x a) (BitString.block x b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_apply, inputs, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
      Fin.append_right, BitString.block_apply]

private theorem eval_words (w : ℕ) (a b : BitString w) :
    (BitString.equivFin (w + 1) ((addWords w).eval interpretation (Fin.append a b)) : ℕ) =
      BitString.equivFin w a + (BitString.equivFin w b : ℕ) := by
  have hc : (Circuit.oneGate (σ := signature) (.const false) Fin.elim0).eval interpretation
      (Fin.append a b) = fun _ => false := by funext i; fin_cases i; rfl
  simpa only [addWords, circuit_simps, hc, Function.comp_id, Bool.toNat_false, Nat.add_zero]
    using val_eval_carryLookahead a b false

private theorem outputs_bit {r w : ℕ} (dst i : Fin r) (j : Fin w) :
    outputs w dst (Fin.castSucc (finProdFinEquiv (i, j))) =
      if i = dst then Fin.natAdd (r * w) j.castSucc
      else Fin.castAdd (w + 1) (finProdFinEquiv (i, j)) := by
  have hidx := (finProdFinEquiv (i, j)).isLt
  have hw := j.pos
  have he : ((finProdFinEquiv (i, j)).val / w) = i.val := by
    simp [finProdFinEquiv_apply_val, Nat.add_mul_div_left, hw, Nat.div_eq_of_lt j.isLt]
  have hm : ((finProdFinEquiv (i, j)).val % w) = j.val := by
    simp [finProdFinEquiv_apply_val, Nat.mod_eq_of_lt j.isLt]
  by_cases hd : i = dst
  · subst i; apply Fin.ext
    simp only [outputs, outputIndex, Fin.val_castSucc, ite_eq_left hidx, he, ite_true, hm,
      Fin.val_natAdd]
  · have hn := (Fin.val_ne_iff.mpr hd)
    apply Fin.ext
    simp only [outputs, outputIndex, Fin.val_castSucc, ite_eq_left hidx, he, ite_eq_right hn,
      ite_eq_right hd, Fin.val_castAdd]

private theorem outputs_last {r : ℕ} (w : ℕ) (dst : Fin r) :
    outputs w dst (Fin.last (r * w)) = Fin.natAdd (r * w) (Fin.last w) := by
  apply Fin.ext; simp [outputs, outputIndex]

/-- The fixed-address circuit writes only its destination and retains the full carry. -/
theorem eval_registers {r w : ℕ} (dst a b : Fin r) (x : BitString (r * w)) :
    let out := (addRegisters w dst a b).eval interpretation x
    let sum := (addWords w).eval interpretation
      (Fin.append (BitString.block x a) (BitString.block x b))
    out (Fin.last (r * w)) = sum (Fin.last w) ∧
      ∀ i : Fin r, BitString.block (Fin.init out) i =
        if i = dst then Fin.init sum else BitString.block x i := by
  dsimp only
  simp only [addRegisters, circuit_simps, eval_inputs, Function.comp_apply, outputs_last,
    Fin.append_right, true_and]
  intro i
  funext j
  simp only [BitString.block_apply, Fin.init, Function.comp_apply, outputs_bit]
  by_cases hi : i = dst <;> simp [hi, BitString.block, Fin.init]

/-- Interpret the overflow flag and output buses exactly as a native RAM outcome.
On success the program counter advances one instruction and memory is preserved. -/
@[expose] def addOutcome {r : ℕ} (w : ℕ) (dst a b : Fin r) (x : BitString (r * w)) (pc : ℕ)
    (mem : ℕ → ℕ) : Outcome r :=
  let out := (addRegisters w dst a b).eval interpretation x
  if out (Fin.last (r * w)) then .fault
  else .next ⟨pc + 1, regWords (Fin.init out), mem⟩

/-- The checked Boolean register transition agrees with the actual native interpreter,
including overflow, zero-width words and aliasing of source and destination registers. -/
theorem step_exactAdd {r w : ℕ} (p : Program .exact r) (x : BitString (r * w))
    (dst a b : Fin r) (pc : ℕ) (mem : ℕ → ℕ) (hp : p[pc]? = some (.op (.exactBin .add dst a b))) :
    step w p ⟨pc, regWords x, mem⟩ = addOutcome w dst a b x pc mem := by
  let sum := (addWords w).eval interpretation
    (Fin.append (BitString.block x a) (BitString.block x b))
  let out := (addRegisters w dst a b).eval interpretation x
  obtain ⟨hcarry, hregs⟩ := eval_registers dst a b x
  have he : (BitString.equivFin w (Fin.init sum) : ℕ) + (sum (Fin.last w)).toNat * 2 ^ w =
      regWords x a + regWords x b :=
    (BitString.val_equivFin_succ sum).symm.trans (eval_words w _ _)
  have hlo := (BitString.equivFin w (Fin.init sum)).isLt
  have hnative : (.exactBin .add dst a b : Op .exact r).eval w ⟨regWords x, mem⟩ =
      (Data.mk (regWords x) mem).put w dst (regWords x a + regWords x b) := by
    simp [Op.exactBin, Op.eval, StandardOp.evalExact]
  rw [step]
  simp only [hp, hnative, addOutcome, hcarry]
  change (match (Data.mk (regWords x) mem).put w dst _ with
    | some y => Outcome.next ⟨pc + 1, y⟩ | none => Outcome.fault) =
    if sum (Fin.last w) then Outcome.fault else Outcome.next ⟨pc + 1, regWords (Fin.init out), mem⟩
  cases hb : sum (Fin.last w) with
  | true =>
    have hf : ¬ Fits w (regWords x a + regWords x b) := by
      simp only [hb, Bool.toNat_true, one_mul] at he; unfold Fits; omega
    simp [Data.put, hf]
  | false =>
    have hlow : (BitString.equivFin w (Fin.init sum) : ℕ) = regWords x a + regWords x b := by
      simpa only [hb, Bool.toNat_false, zero_mul, Nat.add_zero] using he
    have hf : Fits w (regWords x a + regWords x b) := hlow ▸ hlo
    have hr : regWords (Fin.init out) =
        Function.update (regWords x) dst (regWords x a + regWords x b) := by
      funext i
      change (BitString.equivFin _ (BitString.block (Fin.init out) i) : ℕ) = _
      rw [hregs]
      by_cases hi : i = dst <;> simp [hi, hlow, sum, regWords]
    simp only [Data.put_of_fits hf, Data.set, Bool.false_eq_true, ↓reduceIte, hr]

/-- A selected exact-add row of the batched instruction circuit dispatches to the
checked register adder, with the same outcome as stepping the extended public program. -/
theorem step_fetchedAdd {r w : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (pcs : BitString (ticks * pcBits p.length)) (j : Fin ticks)
    (x : BitString (r * w)) (dst a b : Fin r) (mem : ℕ → ℕ) :
    let pc := (BitString.equivFin _ (BitString.block pcs j)).val
    let f := fields p[pc]?
    Fits w f.first → Fits w f.second → Fits w f.third →
    readInstruction r w (BitString.block ((fetch w ticks p).eval interpretation pcs) j) =
      some (.native (.op (.exactBin .add dst a b))) →
    step w (Jobs.erase p) ⟨pc, regWords x, mem⟩ = addOutcome w dst a b x pc mem := by
  intro pc f ha hb hc h
  rw [readInstruction_fetch w ticks p pcs j ha hb hc] at h
  apply step_exactAdd
  rw [Jobs.getElem?_erase]
  rw [show p[pc]? = _ from h]
  simp

open Turing.MultiTapeTM ComputableInPolyTime

private theorem val_inputs {r w : ℕ} (a b : Fin r) (i : Fin (w + w)) :
    (inputs w a b i).val = if i.val < w then i.val + w * a.val else (i.val - w) + w * b.val := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [inputs, j.isLt]
  · simp only [inputs, Fin.addCases_right, Fin.val_natAdd, finProdFinEquiv_apply_val]
    rw [ite_eq_right (by omega)]
    omega

/-- Generate the full checked word-adder code in polynomial time from its unary width. -/
theorem computableInPolyTime_addWords :
    ComputableInPolyTime (fun w => (addWords w).code) encUnary encCode := by
  have hn : ComputableInPolyTime (fun w : ℕ => w + w) encUnary encUnary := by fun_prop
  have hn' := unary_to_binary.comp hn
  have hi := Circuit.computableInPolyTime_code_id (σ := signature) (encOp := encOp) hn
  have hz : ComputableInPolyTime
      (fun w => (Circuit.oneGate (σ := signature) (n := w + w) (.const false) Fin.elim0).code)
      encUnary encCode := by
    exact (const [(Boolean.Op.const false, [])]).prod (hn'.cons' (const []))
  simpa only [addWords, compCode_code, appendCode_code] using
    computableInPolyTime_compCode hn' computableInPolyTime_carryLookahead
      (computableInPolyTime_appendCode hn' hi hz)

/-- Native polynomial-time generation of the register adder's complete gate-and-output code.
The arity and width are given in unary; the three register addresses are given in binary. -/
theorem computableInPolyTime_addRegisters {α : Type} {enc : α ↪ List Bool}
    {r w : α → ℕ} {dst a b : (v : α) → Fin (r v)}
    (hr : ComputableInPolyTime r enc encUnary) (hw : ComputableInPolyTime w enc encUnary)
    (hd : ComputableInPolyTime (fun v => (dst v).val) enc encNat)
    (ha : ComputableInPolyTime (fun v => (a v).val) enc encNat)
    (hb : ComputableInPolyTime (fun v => (b v).val) enc encNat) :
    ComputableInPolyTime (fun v => (addRegisters (w v) (dst v) (a v) (b v)).code) enc encCode := by
  have hrb := unary_to_binary.comp hr
  have hwb := unary_to_binary.comp hw
  have hadder : Circuit.ComputableCircuitCode (fun v => addWords (w v)) enc encOp :=
    Circuit.computableCircuitCode_of_computableInPolyTime (computableInPolyTime_addWords.comp hw)
  have hread : Circuit.ComputableCircuitCode
      (fun v => Circuit.wiring signature (inputs (w v) (a v) (b v))) enc encOp := by
    apply Circuit.computableCircuitCode_wiring (by fun_prop)
    let encQ := Circuit.encWithFinUnary enc (fun v => w v + w v)
    have hv := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := encQ))
    have hi := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := encQ))
    have hwq := hwb.comp hv
    have haq := ha.comp hv
    have hbq := hb.comp hv
    simp only [val_inputs]
    fun_prop
  have hwrite : Circuit.ComputableCircuitCode
      (fun v => Circuit.wiring signature (outputs (w v) (dst v))) enc encOp := by
    apply Circuit.computableCircuitCode_wiring (by fun_prop)
    let encQ := Circuit.encWithFinUnary enc (fun v => r v * w v + 1)
    have hv := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := encQ))
    have hi := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := encQ))
    have hrq := hrb.comp hv
    have hwq := hwb.comp hv
    have hdq := hd.comp hv
    have hmod := binary_mod' hi hwq
    simp only [outputs, outputIndex]
    fun_prop
  unfold addRegisters
  fun_prop

end Cslib.WordRAM.RegisterTrace.Compiler
