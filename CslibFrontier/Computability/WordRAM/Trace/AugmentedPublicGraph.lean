/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterGraph
public import CslibFrontier.Computability.WordRAM.Trace.PublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicStream
import all CslibFrontier.Computability.WordRAM.Trace.PublicSlotTape
import all CslibFrontier.Computability.WordRAM.Trace.PublicStreamPipeline
import all CslibFrontier.Computability.WordRAM.Trace.SlotInstaller
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import all CslibFrontier.Computability.WordRAM.Trace.StreamWriterBatch
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeBounds
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeVerdict
import all CslibFrontier.Computability.WordRAM.Trace.StreamFinalRead
import CslibFrontier.Computability.WordRAM.Compile

/-!
# The augmented Section 14 public circuit

The auxiliary clock runs the actual fixed native writer. Its finite source tape is
filled by the original clock's physical command wires. The reserved outputs of the
combined circuit are the checked late reads that feed the private processors.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer BinaryChoice PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe

/-- The input tag/payload tape starts after the public command source. -/
def writerInput (r w t : ℕ) : ℕ := commandSource r w t 0 + t * outputWidth w

/-- The output stream starts after the input tag/payload tape. -/
def writerBase (r w t : ℕ) : ℕ := writerInput r w t + 2 * t

/-- A clock for the fixed installer, writer, final readback loop and the final halt. -/
def writerTicks (w n t : ℕ) : ℕ := (16 * w + 54) * t + 5 * (n / 8) + 11

/-- The instruction stream of the fixed writer contains the actual native assembly. -/
def writerProgram (dst : Fin 23) : Program .exact 40 :=
  (StreamPipeline.code dst).program (StreamPipeline.writeBank dst)

/-- The writer uses no job instructions. Its program is embedded unchanged into the public clock. -/
def writerInstructions (dst : Fin 23) : List (Instruction .exact 40) :=
  (writerProgram dst).map Instruction.native

/-- Erasing the public wrapper leaves the exact native writer assembly. -/
@[simp] theorem erase_writerInstructions (dst : Fin 23) :
    Jobs.erase (writerInstructions dst) = writerProgram dst := by
  apply List.ext_getElem?
  intro i
  simp [getElem?_erase, writerInstructions, List.getElem?_map, Option.map_map, Function.comp_def]

/-- The fixed assembly enters at PC zero with the three structured register banks initialized. -/
abbrev writerInitial (r w n t : ℕ) : Registers 40 :=
  ⟨0, (StreamPipeline.initial w n (commandSource r w t 0) (outputWidth w)
    (writerInput r w t) (writerBase r w t) t (fun _ => 0)).regs⟩

/-- The physical command source uses three actual designated outputs of each original tick. -/
def writerSourceIndex (r w t : ℕ) (i : Fin (t * 3)) :
    Fin (t * ((r + 2) * 1) + t * outputWidth w + 1) :=
  let pair := finProdFinEquiv.symm i
  physicalCommandIndex r w t pair.1 pair.2

private theorem writerSourceIndex_injective (r w t : ℕ) :
    Function.Injective (writerSourceIndex r w t) := by
  intro i j h
  apply finProdFinEquiv.symm.injective
  simp only [writerSourceIndex, physicalCommandIndex] at h
  have hp := finProdFinEquiv.injective (Fin.natAdd_injective _ _ (Fin.castSucc_injective _ h))
  have hi := congrArg Prod.fst hp
  have hj := congrArg Prod.snd hp
  exact Prod.ext hi (Fin.natAdd_injective _ _ hj)

private theorem writerSourceIndex_lt_input (r w t : ℕ) (i : Fin (t * 3)) :
    (writerSourceIndex r w t i).val < writerInput r w t := by
  let j := finProdFinEquiv.symm i
  have hj : j.1.val * outputWidth w + j.2.val < t * outputWidth w := by
    have hm := Nat.mul_le_mul_right (outputWidth w) (show j.1.val + 1 ≤ t from j.1.isLt)
    rw [Nat.add_mul] at hm
    have hs : 3 ≤ outputWidth w := by simp [outputWidth]
    have := j.2.isLt
    omega
  simpa only [writerSourceIndex, j, physicalCommandIndex_val, writerInput, commandSource,
    Nat.zero_add, Nat.add_assoc] using Nat.add_lt_add_left hj
      (t * ((r + 2) * 1) + probeWidth w)

/-- Source addresses are exactly the flat indices seen by the fixed native installer. -/
def writerSource (r w t : ℕ) (h : Fits w (writerBase r w t)) :
    Fin (t * 3) → Fin (2 ^ (w + 1)) := fun i =>
  ⟨writerSourceIndex r w t i, (writerSourceIndex_lt_input r w t i).trans_le
    (le_trans (Nat.le_add_right _ _) (h.le.trans (by rw [pow_succ]; omega)))⟩

private theorem writerSource_val_injective (r w t : ℕ) (h : Fits w (writerBase r w t)) :
    Function.Injective (Fin.val ∘ writerSource r w t h) := by
  intro i j hij
  exact writerSourceIndex_injective r w t (Fin.ext hij)

/-- The source tape starts from blank memory and uses the actual public command wires. -/
def writerMemory (r w t : ℕ) (h : Fits w (writerBase r w t)) (commands : BitString (t * 3)) :
    ℕ → ℕ :=
  commandMemory (writerSource r w t h) commands (fun _ => 0)

private theorem writerMemory_eq_extend (r w t : ℕ) (h : Fits w (writerBase r w t))
    (commands : BitString (t * 3)) :
    writerMemory r w t h commands =
      Function.extend (Fin.val ∘ writerSource r w t h) (Bool.toNat ∘ commands) (fun _ => 0) :=
  commandMemory_eq_extend _ (fun _ _ e => writerSource_val_injective r w t h
    (congrArg Fin.val e)) _ _

/-- The memory seen by the native installer is blank from the first input slot onward. -/
theorem writerMemory_zero_at {r w t : ℕ} (h : Fits w (writerBase r w t))
    (commands : BitString (t * 3)) (a : ℕ) (ha : writerInput r w t ≤ a) :
    writerMemory r w t h commands a = 0 := by
  rw [writerMemory_eq_extend, Function.extend_apply']
  rintro ⟨i, hi⟩
  exact (not_lt_of_ge ha) (hi ▸ writerSourceIndex_lt_input r w t i)

/-- Each source cell is a word-sized Boolean before the first native step. -/
theorem writerMemory_fits {r w t : ℕ} (h : Fits w (writerBase r w t))
    (commands : BitString (t * 3)) (hw : Fits w 1) (a : ℕ) :
    Fits w (writerMemory r w t h commands a) := by
  rw [writerMemory_eq_extend]
  by_cases ha : ∃ i, (Fin.val ∘ writerSource r w t h) i = a
  · obtain ⟨i, rfl⟩ := ha
    rw [(writerSource_val_injective r w t h).extend_apply]
    apply hw.of_le
    change (commands i).toNat ≤ 1
    cases commands i <;> decide
  · rw [Function.extend_apply' _ _ _ ha]
    exact hw.of_le (by decide)

/-- The writer's fixed clock has the same compiled event interface as the original clock. -/
def writerClock (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (w n t : ℕ) (dst : Fin 23) :
    let u := writerTicks w n t
    Circuit signature (clockWidth (rowWidth 40 (busWidth 40 w 0 u)) (w + 1) u)
      (u * ((40 + 2) * 1) + u * outputWidth w) :=
  let u := writerTicks w n t
  EventOutput.circuitry emit addr sel cmp family alu w (busWidth 40 w 0 u) u
    (word_le_busWidth _ _ _ _) (writerInstructions dst)

/-- The word bound ensures that the chosen layout, maximum temporary writer address,
and reserved final output read range all fit the concrete native machine. -/
abbrev WriterFits (r w n t : ℕ) : Prop :=
  Fits w (writerBase r w t + max ((t + 2) * (n / 8) + 1) (StreamPipeline.bitCount w n t))

private def writerReadAddress (r w n t : ℕ) (h : WriterFits r w n t)
    (i : Fin (StreamPipeline.bitCount w n t)) : Fin (2 ^ (w + 1)) :=
  ⟨writerBase r w t + i.val, by
    have hf := h.of_le (Nat.add_le_add_left (le_max_right ..) (writerBase r w t))
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ w)
    exact (Nat.add_lt_add_left i.isLt _).trans (hf.trans_le he)⟩

/-- Combine both actual public clocks with the single writer sorter and fixed output pins. -/
def augmentedGraphCircuit (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) :=
  let W := w + 1
  let hbase := h.of_le (Nat.le_add_right _ _)
  attachWriter (graphCircuit emit addr sel cmp family alu W p t s advice)
    (writerClock emit addr sel cmp family alu W n t dst) []
    (writerSourceIndex r W t) (writerSource r W t hbase) (writerReadAddress r W n t h)

/-- Each final read has one fixed output index independent of both trace witnesses. -/
def augmentedReadOutputIndex (r w n t : ℕ) (i : Fin (StreamPipeline.bitCount w n t)) :
    Fin (((t * ((r + 2) * 1) + t * outputWidth w + 1) +
      (writerTicks w n t * ((40 + 2) * 1) + writerTicks w n t * outputWidth w)) +
        StreamPipeline.bitCount w n t + 1) :=
  Fin.castSucc (Fin.natAdd _ i)

/-- The augmented graph's late read pins are pairwise distinct and in flat stream order. -/
theorem augmentedReadOutputIndex_injective (r w n t : ℕ) :
    Function.Injective (augmentedReadOutputIndex r w n t) :=
  (Fin.castSucc_injective _).comp (Fin.natAdd_injective _ _)

/-- The designated read outputs reproduce the bit claims checked by the augmented verdict. -/
theorem eval_augmentedGraphCircuit_read (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (xs : BitString (clockWidth (rowWidth r (busWidth r (w + 1) s.pc t)) ((w + 1) + 1) t))
    (ys : BitString (clockWidth (rowWidth 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)))
      ((w + 1) + 1) (writerTicks (w + 1) n t)))
    (bs : BitString (StreamPipeline.bitCount (w + 1) n t))
    (i : Fin (StreamPipeline.bitCount (w + 1) n t)) :
    (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).eval
      interpretation (Fin.append (Fin.append xs ys) bs)
      (augmentedReadOutputIndex r (w + 1) n t i) = bs i := by
  unfold augmentedGraphCircuit augmentedReadOutputIndex
  dsimp only
  have ho := eval_attachWriter_outputs
    (graphCircuit emit addr sel cmp family alu (w + 1) p t s advice)
    (writerClock emit addr sel cmp family alu (w + 1) n t dst) []
    (writerSourceIndex r (w + 1) t) (writerSource r (w + 1) t (h.of_le (Nat.le_add_right _ _)))
    (writerReadAddress r (w + 1) n t h) xs ys bs
  simpa only [Function.comp_apply, Fin.append_right] using
    congrFun ho (Fin.natAdd _ i)

/-- The two real clock circuits and one augmented memory sorter account for every gate. -/
theorem size_augmentedGraphCircuit (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) :
    let W := w + 1
    let rows := t * 3 + writerTicks W n t + StreamPipeline.bitCount W n t
    (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).size =
      (graphCircuit emit addr sel cmp family alu W p t s advice).size +
      (writerClock emit addr sel cmp family alu W n t dst).size +
      (traceCheck (Nat.clog 2 rows) (W + 1) W).size + 6 := by
  dsimp only [augmentedGraphCircuit]
  rw [size_attachWriter, List.length_nil, Nat.zero_add]

/-- The largest native writer address is bounded by the source, command slots, one
scratch chunk past each possible job, and the reserved readback region. -/
theorem writer_address_le (r w n t : ℕ) :
    writerBase r w t + max ((t + 2) * (n / 8) + 1) (StreamPipeline.bitCount w n t) ≤
      writerBase r w t + ((t + 2) * (n / 8) + 1 + (2 * (w + 1) * t + n / 8)) := by
  have hc : StreamPipeline.bitCount w n t ≤ 2 * (w + 1) * t + n / 8 := by
    unfold StreamPipeline.bitCount processorCount
    exact Nat.div_mul_le_self _ _
  apply Nat.add_le_add_left
  exact max_le (by omega) (by omega)

private theorem writerMemory_command (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (h : Fits w (writerBase r w t)) (i : Fin t) (j : Fin 3) :
    let commands := (graphCircuit emit addr sel cmp family alu w p t s advice).eval interpretation
      (graphInput s xs y) ∘ writerSourceIndex r w t
    writerMemory r w t h commands (0 + (physicalCommandIndex r w t i j).val) =
      (physicalOutputs emit addr sel cmp family alu w p t s advice xs y
        (physicalCommandIndex r w t i j)).toNat := by
  intro commands
  rw [Nat.zero_add, writerMemory_eq_extend, physicalOutputs_eq_graphCircuit]
  let k : Fin (t * 3) := finProdFinEquiv (i, j)
  have hk : writerSourceIndex r w t k = physicalCommandIndex r w t i j := by
    simp only [writerSourceIndex, k, Equiv.symm_apply_apply]
  have hv : (Fin.val ∘ writerSource r w t h) k = (physicalCommandIndex r w t i j).val :=
    congrArg Fin.val hk
  rw [← hv, (writerSource_val_injective r w t h).extend_apply]
  simp only [Function.comp_apply, commands, hk]

/-- Through the source cells selected by the circuit, the actual native installer, writer and
final readback halt within the announced auxiliary clock and expose the literal reserved stream. -/
theorem native_writer_of_graph (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z)
    (dst : Fin 23) (js : List (List Bool)) (hn : 4096 ≤ n) (hwidth : Fits w n.sqrt)
    (h : WriterFits r w n t) (ha : z.accepted n.sqrt = some js) :
    let commands := (graphCircuit emit addr sel cmp family alu w p t s advice).eval interpretation
      (graphInput s xs y) ∘ writerSourceIndex r w t
    let mem := writerMemory r w t (h.of_le (Nat.le_add_right _ _)) commands
    ∃ result steps,
      Runs w (writerProgram dst) ((writerInitial r w n t).attach mem)
        ⟨(StreamPipeline.code dst).size, result⟩ steps ∧
      steps + 1 ≤ writerTicks w n t ∧ result.regs (StreamPipeline.writeBank dst) = 1 ∧
      ∀ i : Fin (StreamPipeline.bitCount w n t),
        result.mem (writerBase r w t + i.val) = (writer w n t js i).toNat := by
  intro commands mem
  have hb := h.of_le (Nat.le_add_right (writerBase r w t) _)
  have hbits := writerMemory_command emit addr sel cmp family alu w t p s advice xs y hb
  have hzero (a : ℕ) (ha : writerBase r w t ≤ a) : mem a = 0 :=
    writerMemory_zero_at hb commands a ((Nat.le_add_right _ _).trans ha)
  obtain ⟨result, ⟨steps, hsteps, he⟩, hv, ho⟩ :=
    observed_pipeline emit addr sel cmp family alu w p t s advice xs y z hz n 0
      (writerInput r w t) (writerBase r w t) mem dst js hn hwidth
      (le_refl _) (le_refl _) h hbits hzero ha
  exact ⟨result, steps, by
    simpa only [writerProgram, writerInitial, Registers.attach, StreamPipeline.initial,
      SlotInstaller.initial, initialTape, initialWriter, FinalRead.initial, Nat.zero_add] using
      he.runs (p := writerProgram dst) (pc := 0) (Program.Contains.self _).append_left,
    by unfold writerTicks; omega, hv, fun i => (ho i).1⟩

/-- The good native writer run has one deterministic outcome at the auxiliary clock,
including the full memory that the fixed final read positions expose. -/
theorem native_writer_halted (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z)
    (dst : Fin 23) (js : List (List Bool)) (hn : 4096 ≤ n) (hwidth : Fits w n.sqrt)
    (h : WriterFits r w n t) (ha : z.accepted n.sqrt = some js) :
    let commands := (graphCircuit emit addr sel cmp family alu w p t s advice).eval interpretation
      (graphInput s xs y) ∘ writerSourceIndex r w t
    let mem := writerMemory r w t (h.of_le (Nat.le_add_right _ _)) commands
    ∃ result : Data 40,
      runRand w (erase (writerInstructions dst)) (writerTicks w n t)
        (.running ((writerInitial r w n t).attach mem)) = pure (.halted 1 result) ∧
      ∀ i : Fin (StreamPipeline.bitCount w n t),
        result.mem (writerBase r w t + i.val) = (writer w n t js i).toNat := by
  intro commands mem
  obtain ⟨result, steps, hr, ht, hv, hout⟩ :=
    native_writer_of_graph emit addr sel cmp family alu w n t p s advice xs y z hz
      dst js hn hwidth h ha
  refine ⟨result, ?_, hout⟩
  rw [erase_writerInstructions]
  apply runRand_eq_pure_halted_of_runs_halt hr _ ht
  rw [← hv]
  apply step_halt
  simp [writerProgram, Code.program]

/-- The same native writer always halts on the original physical command tape. Its halt
word is the parser verdict, including rejection of an unfinished or malformed stream. -/
theorem native_writer_verdict (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z)
    (dst : Fin 23) (hn : 4096 ≤ n) (hwidth : Fits w n.sqrt) (h : WriterFits r w n t) :
    let commands := (graphCircuit emit addr sel cmp family alu w p t s advice).eval interpretation
      (graphInput s xs y) ∘ writerSourceIndex r w t
    let mem := writerMemory r w t (h.of_le (Nat.le_add_right _ _)) commands
    ∃ result : Data 40,
      runRand w (erase (writerInstructions dst)) (writerTicks w n t)
        (.running ((writerInitial r w n t).attach mem)) =
        pure (.halted (Jobs.decode n.sqrt z.commands).isSome.toNat result) := by
  intro commands mem
  have hbase := h.of_le (Nat.le_add_right (writerBase r w t) _)
  have hthree : Fits w 3 := hwidth.of_le (Nat.le_sqrt.mpr (by omega))
  have hw : w ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Fits 0 3) hthree
  let input := writerInput r w t
  let base := writerBase r w t
  obtain ⟨tape, htape, hlit, _⟩ := observed_install emit addr sel cmp family alu
    w p t s advice xs y 0 input mem hthree (le_refl _) hbase
    (writerMemory_command emit addr sel cmp family alu w t p s advice xs y hbase)
  let slots := physicalSlots emit addr sel cmp family alu w p t s advice xs y
  have hlen : slots.length = t :=
    physicalSlots_length emit addr sel cmp family alu w p t s advice xs y
  have hstream := initialTape_verdict n base input slots tape.mem hn
    (by rw [hlen]; exact le_rfl) (by simpa only [hlen] using hlit)
  rw [hlen, ← observed_commands_of_slots emit addr sel cmp family alu w p t s advice xs y z hz]
    at hstream
  let written := tapeData t (initialTape n base input t tape.mem)
  have hwrite := writeTapeCode_initialized w n base input t tape.mem dst hn hw (le_refl _)
    (by rw [Nat.add_assoc]; exact h.of_le (Nat.add_le_add_left (le_max_left ..) _))
  obtain ⟨result, ⟨steps, ht, he⟩, hv, _⟩ := StreamPipeline.exec_of_phases w n
    (commandSource r w t 0) (outputWidth w) input base t mem dst tape
    (written.set dst (tapeVerdict written)) htape hwrite
    (h.of_le (Nat.add_le_add_left (le_max_right ..) _))
  have hr : Runs w (writerProgram dst) ((writerInitial r w n t).attach mem)
      ⟨(StreamPipeline.code dst).size, result⟩ steps := by
    simpa only [writerProgram, writerInitial, Registers.attach, StreamPipeline.initial,
      SlotInstaller.initial, initialTape, initialWriter, FinalRead.initial, Nat.zero_add] using
      he.runs (p := writerProgram dst) (pc := 0) (Program.Contains.self _).append_left
  have hf : step w (writerProgram dst) ⟨(StreamPipeline.code dst).size, result⟩ =
      .halt (Jobs.decode n.sqrt z.commands).isSome.toNat := by
    rw [← hstream]
    rw [Data.set_regs, Function.update_self] at hv
    rw [← hv]
    apply step_halt
    simp [writerProgram, Code.program]
  refine ⟨result, ?_⟩
  rw [erase_writerInstructions]
  have hc := StreamPipeline.clock_le w n t hwidth
  exact runRand_eq_pure_halted_of_runs_halt hr hf (by unfold writerTicks; omega)

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
