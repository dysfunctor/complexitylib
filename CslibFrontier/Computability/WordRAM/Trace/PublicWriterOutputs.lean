/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PhysicalWriterCount
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterBounds
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PhysicalWriterCount
import all CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
import all CslibFrontier.Computability.WordRAM.Trace.BinaryChoice
import CslibFrontier.Computability.WordRAM.Trace.WriterTraceReplay

/-!
# The augmented public graph counts through its fixed read outputs
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer BinaryChoice PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe

/-- Flattened successive rows of the fixed auxiliary clock. -/
abbrev WriterRows (w n t : ℕ) :=
  BitString (writerTicks w n t * rowWidth 40 (busWidth 40 w 0 (writerTicks w n t)))

/-- The auxiliary check uses the clock comparison pins, the terminal halt row, and the
augmented memory verdict. The final read inputs are checked in that same memory verdict. -/
def WriterAccepts (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (slots : Fin (writerTicks (w + 1) n t) → Slot (w + 1)) (ys : WriterRows (w + 1) n t)
    (bs : BitString (StreamPipeline.bitCount (w + 1) n t)) : Prop :=
  let W := w + 1
  let u := writerTicks W n t
  let start := writerInitial r W n t
  let k := busWidth 40 W 0 u
  let circuit := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
  let inputs := Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs
  PublicClock.Accepts addr sel cmp family alu W (writerInstructions dst) u start slots ys ∧
    readRow (terminalRow (initialRow k start) (rowBits 40 k u ys)) = some (.halt 1) ∧
    circuit.eval interpretation inputs (Fin.last _) = true

private theorem writerAccepts_iff (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (slots : Fin (writerTicks (w + 1) n t) → Slot (w + 1)) (ys : WriterRows (w + 1) n t)
    (bs : BitString (StreamPipeline.bitCount (w + 1) n t)) :
    let W := w + 1
    let u := writerTicks W n t
    let start := writerInitial r W n t
    let commands := (graphCircuit emit addr sel cmp family alu W p t s advice).eval interpretation
      (graphInput s xs y) ∘ writerSourceIndex r W t
    let mem := writerMemory r W t (h.of_le (Nat.le_add_right _ _)) commands
    WriterAccepts emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs ↔
      ∃ m, clockHaltMemory emit addr sel cmp family alu W (writerInstructions dst) u start
        slots ys mem = some (1, m) ∧ ∀ i, m (writerBase r W t + i.val) = (bs i).toNat := by
  classical
  intro W u start commands mem
  have hfit := h.of_le (Nat.add_le_add_left (le_max_right ..) (writerBase r W t))
  have hr := eval_attachWriter_verdict (graphCircuit emit addr sel cmp family alu W p t s advice)
    (writerClock emit addr sel cmp family alu W n t dst) [] (writerSourceIndex r W t)
    (writerSource r W t (h.of_le (Nat.le_add_right _ _)))
    (hfit.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ W)))
    (graphInput s xs y) (graphInput start slots ys) bs
  dsimp only at hr
  unfold WriterAccepts clockHaltMemory
  dsimp only
  rw [show (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).eval
    interpretation (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs)
      (Fin.last _) = true ↔ _ from hr]
  constructor
  · rintro ⟨hc, hl, a, ha, hbits⟩
    refine ⟨a, ?_, hbits⟩
    rw [ite_eq_left hc, show readRow _ = some (.halt 1) from hl, Option.map_eq_some_iff]
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, hbits⟩
    split at ha
    · split at ha
      · obtain ⟨_, hm, he⟩ := Option.map_eq_some_iff.mp ha
        cases he
        exact ⟨‹_›, ‹_›, a, hm, hbits⟩
      · contradiction
    · contradiction

private theorem writerEmit (dst : Fin 23) (s : Registers 40) :
    Jobs.emit (writerInstructions dst) s = some [] := by
  rw [Jobs.emit, writerInstructions, List.getElem?_map]
  cases (writerProgram dst)[s.pc]? <;> rfl

/-- Summing all auxiliary witness rows and fixed final read claims transfers the
processor weight determined by the native writer's final memory, exactly once
for each native halt with word one. -/
theorem sum_augmented_writer {M : Type*} [AddCommMonoid M]
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (hp : ∀ pc : ℕ, let f := fields (writerInstructions dst)[pc]?
      Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third)
    (hs : ∀ i, Fits (w + 1) ((writerInitial r (w + 1) n t).regs i))
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → M) :
    let W := w + 1
    let u := writerTicks W n t
    let start := writerInitial r W n t
    let L := StreamPipeline.bitCount W n t
    let commands := (graphCircuit emit addr sel cmp family alu W p t s advice).eval interpretation
      (graphInput s xs y) ∘ writerSourceIndex r W t
    let mem := writerMemory r W t (h.of_le (Nat.le_add_right _ _)) commands
    let value := fun (q : ℕ × (ℕ → ℕ)) =>
      if q.1 = 1 then
        ∑ bs : BitString L, @ite M (∀ i : Fin L, q.2 (writerBase r W t + i.val) = (bs i).toNat)
          (Classical.propDecidable _) (f bs) 0
      else 0
    (∑ slots : Fin u → Slot W, ∑ ys : WriterRows W n t, ∑ bs : BitString L,
      @ite M (WriterAccepts emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs)
        (Classical.propDecidable _)
        (f (fun i =>
          (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).eval
            interpretation (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys))
              bs) (augmentedReadOutputIndex r W n t i))) 0) =
    ((paths W (erase (writerInstructions dst)) u (.running (start.attach mem))).map
      (fun c => (haltedMemory c).elim 0 value)).sum := by
  classical
  intro W u start L commands mem value
  have hb := h.of_le (Nat.le_add_right (writerBase r W t) _)
  have hm : (start.attach mem).data.Bounded W :=
    ⟨hs, writerMemory_fits hb commands (Nat.one_lt_two_pow (Nat.succ_ne_zero w))⟩
  have hblank : mem (2 ^ W) = 0 :=
    writerMemory_zero_at hb commands _ ((Nat.le_add_right _ _).trans hb.le)
  rw [← sum_clockHaltMemory emit addr sel cmp family alu W (writerInstructions dst)
    hp (writerEmit dst) u start mem hm hblank value]
  refine Finset.sum_congr rfl fun slots _ => Finset.sum_congr rfl fun ys _ => ?_
  have houtputs (bs : BitString L) :
      (fun i =>
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).eval
          interpretation (Fin.append (Fin.append (graphInput s xs y)
            (graphInput start slots ys)) bs) (augmentedReadOutputIndex r W n t i)) = bs :=
    funext fun i => eval_augmentedGraphCircuit_read emit addr sel cmp family alu w n t p s advice
      dst h (graphInput s xs y) (graphInput start slots ys) bs i
  trans ∑ bs : BitString L,
      if ∃ m, clockHaltMemory emit addr sel cmp family alu W (writerInstructions dst) u start
        slots ys mem = some (1, m) ∧ ∀ i : Fin L, m (writerBase r W t + i.val) = (bs i).toNat
      then f bs else 0
  · exact Finset.sum_congr rfl fun bs _ => if_congr
      (writerAccepts_iff emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs)
      (congrArg f (houtputs bs)) rfl
  generalize clockHaltMemory emit addr sel cmp family alu W (writerInstructions dst) u start
    slots ys mem = q
  rcases q with _ | ⟨v, mem'⟩
  · simp
  · by_cases hv : v = 1
    · subst v
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', Option.elim_some,
        value, ↓reduceIte]
      exact Finset.sum_congr rfl fun bs _ => by convert rfl
    · simp [value, hv]

/-- The original checked halt and the auxiliary writer's pins gate the weights
on the fixed private-stream outputs of the augmented graph. -/
noncomputable def augmentedOutputCount {M : Type*} [AddCommMonoid M]
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → M) : M := by
  classical
  let W := w + 1
  let start := writerInitial r W n t
  let u := writerTicks W n t
  exact if ∃ z, observed emit addr sel cmp family alu W p t s advice xs y = some z ∧
    z.result = .halt 1 then
    ∑ slots : Fin u → Slot W, ∑ ys : WriterRows W n t,
      ∑ bs : BitString (StreamPipeline.bitCount W n t),
        if WriterAccepts emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs then
          f (fun i =>
            (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h).eval
              interpretation
                (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs)
                (augmentedReadOutputIndex r W n t i)) else 0
  else 0

/-- The augmented public graph passes each successful native job stream to its fixed output
pins with multiplicity one. A malformed writer stream contributes zero. -/
theorem augmentedOutputCount_eq {M : Type*} [AddCommMonoid M]
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (hp : ∀ pc : ℕ, let f := fields (writerInstructions dst)[pc]?
      Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third)
    (hs : ∀ i, Fits (w + 1) ((writerInitial r (w + 1) n t).regs i))
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → M)
    (hn : 4096 ≤ n) (hwidth : Fits (w + 1) n.sqrt) :
    augmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h xs y f =
      (observed emit addr sel cmp family alu (w + 1) p t s advice xs y).elim 0 (fun z =>
        (z.accepted n.sqrt).elim 0 fun js => f (writer (w + 1) n t js)) := by
  classical
  unfold augmentedOutputCount
  dsimp only
  cases hobs : observed emit addr sel cmp family alu (w + 1) p t s advice xs y with
  | none => simp
  | some z =>
    simp only [Option.some.injEq, Option.elim_some, exists_eq_left']
    by_cases hz : z.result = .halt 1
    · rw [ite_eq_left hz, JobPath.accepted, hz]
      have hsum := sum_augmented_writer emit addr sel cmp family alu w n t p s advice dst h
        hp hs xs y f
      dsimp only at hsum
      rw [hsum]
      unfold paths
      cases hd : Jobs.decode n.sqrt z.commands with
      | none =>
        obtain ⟨result, hr⟩ :=
          native_writer_verdict emit addr sel cmp family alu (w + 1) n t p s advice xs y z
            hobs dst hn hwidth h
        rw [hr]
        simp [hd, haltedMemory]
      | some js =>
        obtain ⟨result, hr, hread⟩ :=
          native_writer_halted emit addr sel cmp family alu (w + 1) n t p s advice xs y z hobs
            dst js hn hwidth h (by simp [JobPath.accepted, hz, hd])
        rw [hr]
        simp only [OracleComp.interpret_pure, haltedMemory, Option.elim_some]
        have hmatch (bs : BitString (StreamPipeline.bitCount (w + 1) n t)) :
            (∀ i : Fin (StreamPipeline.bitCount (w + 1) n t),
              result.mem (writerBase r (w + 1) t + i.val) = (bs i).toNat) ↔
                bs = writer (w + 1) n t js := by
          refine ⟨fun hb => funext fun i => ?_, fun h => h ▸ hread⟩
          have he := (hb i).symm.trans (hread i)
          cases hi : bs i <;> cases hj : writer (w + 1) n t js i <;> simp [hi, hj] at he ⊢
        simp [hmatch]
    · rw [ite_eq_right hz]
      have hf : z.accepted n.sqrt = none := by
        unfold JobPath.accepted
        split <;> simp_all
      rw [hf, Option.elim_none]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
