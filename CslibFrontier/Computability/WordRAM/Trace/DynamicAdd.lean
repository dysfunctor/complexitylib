/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckedAdd
import CslibFrontier.Computability.Circuit.Boolean.Simps

/-!
# Public register selection and writeback from instruction wires

The three register addresses arrive on word buses. Each address is compared with the
representable register numbers, sharing its comparison results across all data bits.
One checked adder serves every possible pair of sources and every destination.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean

private def matchAddress (w i : ℕ) : Formula signature w :=
  if h : i < 2 ^ w then Formula.minterm ((BitString.equivFin w).symm ⟨i, h⟩)
  else Formula.const false

/-- Decode exactly the register numbers present. Registers beyond the bus range are disabled. -/
def registerMask (r w : ℕ) : Circuit signature w r :=
  Circuit.pi fun i => (matchAddress w i).toCircuit

@[simp] theorem eval_registerMask (r w : ℕ) (addr : BitString w) :
    (registerMask r w).eval interpretation addr =
      fun i => decide ((BitString.equivFin w addr).val = i.val) := by
  funext i
  simp only [registerMask, circuit_simps, matchAddress]
  split
  · rename_i h
    simp [← Equiv.apply_eq_iff_eq (BitString.equivFin w), Fin.ext_iff]
  · rename_i h
    have hn : (BitString.equivFin w addr).val ≠ i.val := by
      have := (BitString.equivFin w addr).isLt
      omega
    simp [hn]

private def maskedBit (r w : ℕ) (j : Fin w) : Formula signature (r + r * w) :=
  Formula.orList ((List.finRange r).map fun i =>
    (Formula.input (Fin.castAdd _ i)).and (.input (Fin.natAdd r (finProdFinEquiv (i, j)))))

/-- Read a register with an address bus followed by the complete register file. -/
def registerRead (r w : ℕ) : Circuit signature (w + r * w) w :=
  (Circuit.pi fun j => (maskedBit r w j).toCircuit).comp
    (((registerMask r w).comp (Circuit.wiring signature (Fin.castAdd _))).append
      (Circuit.wiring signature (Fin.natAdd w)))

/-- The selected bus reads its complete register word, including when the address width is zero. -/
theorem eval_registerRead {r w : ℕ} (addr : BitString w) (x : BitString (r * w)) (i : Fin r)
    (hi : (BitString.equivFin w addr).val = i.val) :
    (registerRead r w).eval interpretation (Fin.append addr x) = BitString.block x i := by
  funext j
  simp only [registerRead, maskedBit, circuit_simps, Function.comp_def, Fin.append_left,
    Fin.append_right, eval_registerMask, Formula.eval_orList, List.any_map, hi]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, Fin.ext_iff.symm]

/-- A bus outside the register file selects no bits. -/
theorem eval_registerRead_outside {r w : ℕ} (addr : BitString w) (x : BitString (r * w))
    (hout : r ≤ (BitString.equivFin w addr).val) :
    (registerRead r w).eval interpretation (Fin.append addr x) = fun _ => false := by
  have hn (i : Fin r) : (BitString.equivFin w addr).val ≠ i.val := by
    have := i.isLt
    omega
  funext j
  simp [registerRead, maskedBit, circuit_simps, Function.comp_def, List.any_map, hn]

private def writeBit {r w : ℕ} (ij : Fin (r * w)) : Formula signature (r + (r * w + (w + 1))) :=
  let pair := finProdFinEquiv.symm ij
  let hit := Formula.input (Fin.castAdd _ pair.1)
  let newBit := Formula.input (Fin.natAdd r (Fin.natAdd (r * w) pair.2.castSucc))
  let oldBit := Formula.input (Fin.natAdd r (Fin.castAdd _ ij))
  (hit.and newBit).or (hit.not.and oldBit)

/-- Update the selected register from a result word and pass its fault bit through. -/
def registerWrite (r w : ℕ) : Circuit signature (r + (r * w + (w + 1))) (r * w + 1) :=
  (Circuit.pi fun ij => (writeBit ij).toCircuit).append
    (Circuit.wiring signature fun _ => Fin.natAdd r (Fin.natAdd (r * w) (Fin.last w)))

/-- The destination alone changes when the mask selects a single register. -/
theorem eval_registerWrite {r w : ℕ} (dst : Fin r) (x : BitString (r * w))
    (sum : BitString (w + 1)) :
    let mask := fun i : Fin r => decide (dst.val = i.val)
    let out := (registerWrite r w).eval interpretation (Fin.append mask (Fin.append x sum))
    out (Fin.last (r * w)) = sum (Fin.last w) ∧
      ∀ i : Fin r, BitString.block (Fin.init out) i =
        if i = dst then Fin.init sum else BitString.block x i := by
  dsimp only
  constructor
  · rw [show Fin.last (r * w) = Fin.natAdd (r * w) (0 : Fin 1) from rfl]
    simp only [registerWrite, circuit_simps, Function.comp_apply]
  · intro i
    funext j
    simp only [BitString.block_apply, Fin.init, registerWrite, Circuit.eval_append,
      show (finProdFinEquiv (i, j)).castSucc = Fin.castAdd 1 (finProdFinEquiv (i, j)) from rfl,
      Fin.append_left, circuit_simps, writeBit, Equiv.symm_apply_apply, Fin.append_right]
    by_cases hi : i = dst
    · subst i; simp [Fin.init]
    · have hne : dst.val ≠ i.val := Fin.val_ne_iff.mpr (Ne.symm hi)
      simp [hi, hne]

private def readAt {r w n : ℕ} (addr : Fin w → Fin n) (regs : Fin (r * w) → Fin n) :
    Circuit signature n w :=
  (registerRead r w).comp ((Circuit.wiring signature addr).append (Circuit.wiring signature regs))

/-- The three operand buses are followed by the register file. The output is the next register
file followed by its overflow bit. Register names are selected by circuit inputs. -/
def dynamicAdd (r w : ℕ) : Circuit signature ((w + (w + w)) + r * w) (r * w + 1) :=
  let regs := Fin.natAdd (w + (w + w))
  let pin := Fin.castAdd (r * w)
  let d := (registerMask r w).comp (Circuit.wiring signature (pin ∘ Fin.castAdd (w + w)))
  let a := readAt (r := r) (pin ∘ Fin.natAdd w ∘ Fin.castAdd w) regs
  let b := readAt (r := r) (pin ∘ Fin.natAdd w ∘ Fin.natAdd w) regs
  (registerWrite r w).comp (d.append ((Circuit.wiring signature regs).append
    ((addWords w).comp (a.append b))))

/-- Raw addresses from the word inputs determine the same full register and overflow output
as the specialized compiler with those three register names hardwired. -/
theorem eval_dynamicAdd {r w : ℕ} (d a b : BitString w) (x : BitString (r * w))
    (dst ra rb : Fin r) (hd : (BitString.equivFin w d).val = dst.val)
    (ha : (BitString.equivFin w a).val = ra.val) (hb : (BitString.equivFin w b).val = rb.val) :
    (dynamicAdd r w).eval interpretation (Fin.append (Fin.append d (Fin.append a b)) x) =
      (addRegisters w dst ra rb).eval interpretation x := by
  simp only [dynamicAdd, readAt, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
    Function.comp_def, Fin.append_left, Fin.append_right, eval_registerMask, hd,
    eval_registerRead a x ra ha, eval_registerRead b x rb hb]
  let sum := (addWords w).eval interpretation
    (Fin.append (BitString.block x ra) (BitString.block x rb))
  obtain ⟨hl, hrs⟩ := eval_registerWrite dst x sum
  obtain ⟨hl', hrs'⟩ := eval_registers dst ra rb x
  funext j
  induction j using Fin.lastCases with
  | last => exact hl.trans hl'.symm
  | cast j =>
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
    exact congrFun ((hrs i).trans (hrs' i).symm) k

private theorem size_matchAddress (w i : ℕ) : (matchAddress w i).size ≤ 2 * w + 1 := by
  unfold matchAddress
  split
  · rename_i hi
    let z := (BitString.equivFin w).symm ⟨i, hi⟩
    change (Formula.andList ((List.finRange w).map (Formula.literal z))).size ≤ _
    by_cases hz : w = 0
    · subst w; simp
    · have he := Formula.size_andList_add_one
          (l := (List.finRange w).map (Formula.literal z)) (by simpa using hz)
      have hl : ∀ j : Fin w, (Formula.literal z j).size ≤ 1 := by
        intro j; unfold Formula.literal; split <;> simp
      have hsum := Cslib.Tactic.CircuitBound.sum_map_le_length_mul
        (l := List.finRange w) (f := fun j => (Formula.literal z j).size) (fun j _ => hl j)
      simp only [List.map_map, Function.comp_def, List.length_map, List.length_finRange] at he
      simp only [List.length_finRange, Nat.mul_one] at hsum
      omega
  · simp

private theorem size_maskedBit (r w : ℕ) (j : Fin w) : (maskedBit r w j).size ≤ 2 * r + 1 := by
  unfold maskedBit
  cases r with
  | zero => simp
  | succ r =>
    have h := Formula.size_orList_add_one
      (l := (List.finRange (r + 1)).map fun i =>
        (Formula.input (Fin.castAdd ((r + 1) * w) i)).and
          (.input (Fin.natAdd (r + 1) (finProdFinEquiv (i, j))))) (by simp)
    simp only [List.map_map, Function.comp_def, circuit_simps, List.map_const', List.sum_replicate,
      List.length_map, List.length_finRange, smul_eq_mul] at h
    omega

/-- The address compares only with the actual registers, even when the word bus is very wide. -/
theorem size_registerMask (r w : ℕ) : (registerMask r w).size ≤ r * (2 * w + 1) := by
  simp only [registerMask, Circuit.size_pi, Formula.size_toCircuit]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin r) _ => size_matchAddress w i)

/-- Shared address decoding and one masked disjunction per bit have linear gate count in the
size of the register file. -/
theorem size_registerRead (r w : ℕ) :
    (registerRead r w).size ≤ r * (2 * w + 1) + w * (2 * r + 1) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin w) _ => size_maskedBit r w j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have := size_registerMask r w
  simp only [registerRead, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_pi, Formula.size_toCircuit]
  omega

/-- Per-bit writeback uses four De Morgan gates. -/
theorem size_registerWrite (r w : ℕ) : (registerWrite r w).size = r * w * 4 := by
  simp [registerWrite, writeBit]

/-- The dynamic gate count pays for three shared address decoders, two reads, a masked
writeback and one word addition. -/
theorem size_dynamicAdd (r w : ℕ) :
    (dynamicAdd r w).size ≤ 14 * r * w + 3 * r + 2 * w + 20 * (w + 1) ^ 2 + 1 := by
  have hm := size_registerMask r w
  have hr := size_registerRead r w
  have hs := size_addWords w
  simp only [dynamicAdd, readAt, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    size_registerWrite]
  nlinarith

/-- Wire a selected batched fetch row directly to the three address ports of the dynamic
adder. The input is the full list of PC buses followed by this tick's register file. -/
def fetchedDynamicAdd {r : ℕ} (w ticks : ℕ) (p : List (Jobs.Instruction .exact r)) (j : Fin ticks) :
    Circuit signature (ticks * pcBits p.length + r * w) (r * w + 1) :=
  let row := (Circuit.wiring signature fun k => finProdFinEquiv (j, Fin.natAdd 32 k)).comp
    ((fetch w ticks p).comp (Circuit.wiring signature (Fin.castAdd (r * w))))
  (dynamicAdd r w).comp
    (row.append (Circuit.wiring signature (Fin.natAdd (ticks * pcBits p.length))))

/-- Operand wires of a fetched native addition carry its three register numbers. -/
private theorem decoded_add_operands {r : ℕ} (w : ℕ) (dst a b : Fin r) :
    decoded w (fields (some (.native (.op (.exactBin .add dst a b))))) ∘ Fin.natAdd 32 =
      Fin.append ((BitString.equivFin w).symm (Fin.ofNat _ dst.val))
        (Fin.append ((BitString.equivFin w).symm (Fin.ofNat _ a.val))
          ((BitString.equivFin w).symm (Fin.ofNat _ b.val))) := by
  funext i
  simp [decoded_eq, word, fields, Uniform.record, Op.exactBin]

/-- Dispatch from program memory to the arithmetic and writeback wires agrees with one
actual native step. The three register names enter the circuit solely through the fetched row. -/
theorem step_fetchedDynamicAdd {r w : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (pcs : BitString (ticks * pcBits p.length)) (j : Fin ticks) (x : BitString (r * w))
    (dst a b : Fin r) (mem : ℕ → ℕ) (hd : Fits w dst.val) (ha : Fits w a.val) (hb : Fits w b.val) :
    let pc := (BitString.equivFin _ (BitString.block pcs j)).val
    p[pc]? = some (.native (.op (.exactBin .add dst a b))) →
    let out := (fetchedDynamicAdd w ticks p j).eval interpretation (Fin.append pcs x)
    step w (Jobs.erase p) ⟨pc, regWords x, mem⟩ =
      if out (Fin.last (r * w)) then .fault else .next ⟨pc + 1, regWords (Fin.init out), mem⟩ := by
  intro pc hp
  dsimp only
  have hf := eval_fetch w ticks p pcs j
  change BitString.block _ j = decoded w (fields p[pc]?) at hf
  rw [hp] at hf
  have hrow := congrArg (fun t : BitString (32 + (w + (w + w))) => t ∘ Fin.natAdd 32) hf
  rw [decoded_add_operands] at hrow
  simp only [fetchedDynamicAdd, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
    Function.comp_def, Fin.append_left, Fin.append_right]
  change step w _ _ = if ((dynamicAdd r w).eval interpretation (Fin.append _ x)) _ then _ else _
  rw [show (fun k => (fetch w ticks p).eval interpretation pcs
      (finProdFinEquiv (j, Fin.natAdd 32 k))) = _ from hrow]
  rw [eval_dynamicAdd (dst := dst) (ra := a) (rb := b) _ _ _ _
    (by simp [Fin.ofNat, Nat.mod_eq_of_lt hd])
    (by simp [Fin.ofNat, Nat.mod_eq_of_lt ha]) (by simp [Fin.ofNat, Nat.mod_eq_of_lt hb])]
  apply step_exactAdd
  rw [Jobs.getElem?_erase, hp]
  simp

private def tickInputs (r w ticks : ℕ) :
    Fin (ticks * ((w + (w + w)) + r * w)) →
      Fin (ticks * (32 + (w + (w + w))) + ticks * (r * w)) := fun ij =>
  let pair := finProdFinEquiv.symm ij
  Fin.addCases
    (fun i => Fin.castAdd _ (finProdFinEquiv (pair.1, Fin.natAdd 32 i)))
    (fun i => Fin.natAdd _ (finProdFinEquiv (pair.1, i))) pair.2

/-- Compute the add candidate for all trace slots from a single program table. Each slot has
its own input register file and its own output file and carry. -/
def batchDynamicAdd {r : ℕ} (w ticks : ℕ) (p : List (Jobs.Instruction .exact r)) :
    Circuit signature (ticks * pcBits p.length + ticks * (r * w)) (ticks * (r * w + 1)) :=
  ((dynamicAdd r w).replicate ticks).comp ((Circuit.wiring signature (tickInputs r w ticks)).comp
    (((fetch w ticks p).comp (Circuit.wiring signature (Fin.castAdd _))).append
      (Circuit.wiring signature (Fin.natAdd (ticks * pcBits p.length)))))

/-- The shared fetch is paid once. Each additional time slot uses one dynamic register adder. -/
theorem size_batchDynamicAdd {r : ℕ} (w ticks : ℕ) (p : List (Jobs.Instruction .exact r)) :
    (batchDynamicAdd w ticks p).size ≤ (fetch w ticks p).size +
      ticks * (14 * r * w + 3 * r + 2 * w + 20 * (w + 1) ^ 2 + 1) := by
  have h := Nat.mul_le_mul_left ticks (size_dynamicAdd r w)
  simp only [batchDynamicAdd, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_replicate, Nat.zero_add, Nat.add_zero]
  omega

/-- A shared computation returns exactly the same bits as the single-slot arithmetic circuit
for each individual input register file. -/
theorem block_batchDynamicAdd {r w : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (pcs : BitString (ticks * pcBits p.length)) (xs : BitString (ticks * (r * w))) (j : Fin ticks) :
    BitString.block ((batchDynamicAdd w ticks p).eval interpretation (Fin.append pcs xs)) j =
      (fetchedDynamicAdd w ticks p j).eval interpretation
        (Fin.append pcs (BitString.block xs j)) := by
  simp only [batchDynamicAdd, fetchedDynamicAdd, Circuit.eval_comp, Circuit.eval_append,
    Circuit.eval_wiring, Circuit.eval_replicate, block_blockMap,
    Function.comp_def, Fin.append_left, Fin.append_right]
  apply congrArg ((dynamicAdd r w).eval interpretation)
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    simp only [BitString.block_apply, tickInputs, Equiv.symm_apply_apply, Fin.addCases_left,
      Fin.addCases_right, Fin.append_left, Fin.append_right]

/-- Every addition slot in the single shared computation has the native PC, register file,
memory and overflow outcome for that slot's actual instruction and input state. -/
theorem step_batchDynamicAdd {r w : ℕ} (ticks : ℕ) (p : List (Jobs.Instruction .exact r))
    (pcs : BitString (ticks * pcBits p.length)) (j : Fin ticks) (xs : BitString (ticks * (r * w)))
    (dst a b : Fin r) (mem : ℕ → ℕ) (hd : Fits w dst.val) (ha : Fits w a.val) (hb : Fits w b.val) :
    let pc := (BitString.equivFin _ (BitString.block pcs j)).val
    p[pc]? = some (.native (.op (.exactBin .add dst a b))) →
    let out := BitString.block
      ((batchDynamicAdd w ticks p).eval interpretation (Fin.append pcs xs)) j
    step w (Jobs.erase p) ⟨pc, regWords (BitString.block xs j), mem⟩ =
      if out (Fin.last (r * w)) then .fault else .next ⟨pc + 1, regWords (Fin.init out), mem⟩ := by
  intro pc hp
  dsimp only
  rw [block_batchDynamicAdd]
  exact step_fetchedDynamicAdd ticks p pcs j (BitString.block xs j) dst a b mem hd ha hb hp

end Cslib.WordRAM.RegisterTrace.Compiler
