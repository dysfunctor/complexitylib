/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifInput
public import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegisterHandoff
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
import all CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.GhostLoop

/-! # Unique padding for a fixed paid history reservation -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativePaidPadding

open WordRAM

/-- Extend the charged literal to a fixed public capacity with zero bits. -/
def pad {used capacity : ℕ} (tape : BitString used) : BitString capacity :=
  fun i => if h : i.val < used then tape ⟨i.val, h⟩ else false

/-- Testing the unused suffix gives exactly one extension of each charged literal. -/
theorem eq_pad_iff {used capacity : ℕ} (fits : used ≤ capacity)
    (tape : BitString used) (candidate : BitString capacity) :
    candidate = pad tape ↔
      (∀ i : Fin used, candidate (Fin.castLE fits i) = tape i) ∧
      ∀ i : Fin capacity, used ≤ i.val → candidate i = false := by
  constructor
  · rintro rfl
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · change (if h : i.val < used then tape ⟨i.val, h⟩ else false) = tape i
      rw [dite_eq_left i.isLt]
    · exact dite_eq_right (Nat.not_lt_of_ge hi)
  · rintro ⟨front, suffix⟩
    funext i
    unfold pad
    split
    · rename_i hi
      have index : Fin.castLE fits ⟨i.val, hi⟩ = i := Fin.ext rfl
      simpa only [index] using front ⟨i.val, hi⟩
    · exact suffix i (Nat.le_of_not_gt ‹_›)

/-- Canonical zero padding preserves the exact set of charged guesses up to equivalence. -/
def paddedEquiv {used capacity : ℕ} (fits : used ≤ capacity) :
    BitString used ≃ {candidate : BitString capacity //
      ∀ i : Fin capacity, used ≤ i.val → candidate i = false} where
  toFun tape := ⟨pad tape, ((eq_pad_iff fits tape (pad tape)).mp rfl).2⟩
  invFun tape i := tape.val (Fin.castLE fits i)
  left_inv tape := funext (((eq_pad_iff fits tape (pad tape)).mp rfl).1)
  right_inv tape := Subtype.ext ((eq_pad_iff fits (fun i => tape.val (Fin.castLE fits i))
    tape.val).mpr ⟨fun _ => rfl, tape.property⟩).symm

private abbrev cursor : Fin 6 := 0
private abbrev limit : Fin 6 := 1
private abbrev one : Fin 6 := 2
private abbrev zero : Fin 6 := 3
private abbrev word : Fin 6 := 5

/-- The padding scan returns one precisely for the zero-filled suffix. -/
abbrev verdict : Fin 6 := 4

private def choose : Code .exact 6 :=
  .branch (.eq word zero) (.op (.copy verdict verdict)) (.op (.copy verdict zero))

private def step : Code .exact 6 :=
  .seq (.op (.load word cursor)) (.seq choose (.op (.exactBin .add cursor cursor one)))

/-- Check the complete unused tail without modifying the paid reservation. -/
def code : Code .exact 6 := .loop (.lt cursor limit) step

private def state (start stop i bit scratch : ℕ) (mem : ℕ → ℕ) : Data 6 :=
  ⟨![start + i, stop, 1, 0, bit, scratch], mem⟩

/-- The two ends of the unused interval are the only address inputs. -/
def initial (first end_ : ℕ) (mem : ℕ → ℕ) : Data 6 :=
  state first end_ 0 1 0 mem

private theorem step_exec {w start stop i bit scratch : ℕ} (mem : ℕ → ℕ)
    (room : Fits w (start + i + 1)) :
    ExecWithin w step (state start stop i bit scratch mem)
      (state start stop (i + 1) (if mem (start + i) = 0 then bit else 0)
        (mem (start + i)) mem) 6 := by
  wram_exec [step, choose, state, Matrix.cons_val, cursor, word, one, zero, room]
  all_goals
    simp only [hc, ↓reduceIte, Nat.add_assoc]
    refine Data.ext (funext fun j => ?_) rfl
    fin_cases j <;> rfl

/-- The scan's verdict is equivalent to zero padding at every unused paid address. -/
theorem exec {w first length : ℕ} (mem : ℕ → ℕ) (room : Fits w (first + length)) :
    ∃ y, ExecWithin w code (initial first (first + length) mem) y (8 * length + 2) ∧
      (y.regs verdict = 1 ↔ ∀ j : Fin length, mem (first + j.val) = 0) ∧
      y.regs verdict ≤ 1 ∧ y.mem = mem := by
  classical
  let clean (i : ℕ) := ∀ j < i, mem (first + j) = 0
  let I (i : ℕ) (x : Data 6) :=
    i ≤ length ∧ ∃ temp, x = state first (first + length) i (if clean i then 1 else 0) temp mem
  have start : I 0 (initial first (first + length) mem) := by
    have empty : clean 0 := fun j hj => (Nat.not_lt_zero j hj).elim
    exact ⟨Nat.zero_le _, 0, by simp [initial, empty]⟩
  have next (i : ℕ) (x : Data 6) (valid : I i x) (active : (Cond.lt cursor limit).Holds x) :
      ∃ j y, ExecWithin w step x y 6 ∧ I j y ∧ length - j < length - i := by
    obtain ⟨_, temp, rfl⟩ := valid
    change first + i < first + length at active
    have room' : Fits w (first + i + 1) := room.of_le (by omega)
    have cleanNext : clean (i + 1) ↔ clean i ∧ mem (first + i) = 0 :=
      Nat.forall_lt_succ_right
    have bit : (if mem (first + i) = 0 then (if clean i then 1 else 0) else 0) =
        (if clean (i + 1) then 1 else 0) := by
      simp only [cleanNext]
      by_cases hclean : clean i <;> by_cases hbit : mem (first + i) = 0 <;> simp [hclean, hbit]
    refine ⟨i + 1, _, step_exec mem room', ?_, by omega⟩
    exact ⟨by omega, mem (first + i), by rw [bit]⟩
  obtain ⟨i, y, ran, ⟨inside, temp, equal⟩, halt⟩ :=
    ExecWithin.loop_invariant_state I (fun i => length - i) next start
  subst y
  change ¬ first + i < first + length at halt
  have done : i = length := by omega
  subst i
  have read : (state first (first + length) length (if clean length then 1 else 0) temp mem).regs
      verdict = if clean length then 1 else 0 := rfl
  refine ⟨_, ran.mono (by omega), ?_, ?_, rfl⟩
  · rw [read]
    have complete : clean length ↔ ∀ j : Fin length, mem (first + j.val) = 0 :=
      ⟨fun all j => all j.val j.isLt, fun all j hj => all ⟨j, hj⟩⟩
    simp [complete]
  · rw [read]
    split <;> decide

open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

/-- Read the measured endpoint from the preceding run and scan up to the public cap. -/
def after {r : ℕ} (front : Code .exact r) (endpoint : Fin r) : Code .exact (r + 6) :=
  .seq (front.rename (Fin.castAdd 6)) (.seq
    (.op (.copy (Fin.natAdd r cursor) (endpoint.castAdd 6)))
    (code.rename (Fin.natAdd r)))

/-- The public stop address is loaded before the candidate is read. -/
def afterInitial {r : ℕ} (x : Data r) (stop : ℕ) : Data (r + 6) :=
  NativeOrdered.banks x (initial 0 stop x.mem).regs

/-- The scan uses the actual endpoint from the preceding run and keeps its memory and registers. -/
theorem after_exec {w r time base used cap : ℕ} {front : Code .exact r}
    (endpoint : Fin r) {x y : Data r} (run : ExecWithin w front x y time)
    (measured : y.regs endpoint = base + used) (leCap : used ≤ cap)
    (room : Fits w (base + cap)) :
    ∃ z, ExecWithin w (after front endpoint) (afterInitial x (base + cap)) z
        (time + 8 * cap + 3) ∧
      (z.regs (Fin.natAdd r verdict) = 1 ↔
        ∀ i : Fin cap, used ≤ i.val → y.mem (base + i.val) = 0) ∧
      z.regs (Fin.natAdd r verdict) ≤ 1 ∧
      (z.comap (Fin.castAdd 6)).regs = y.regs ∧ z.mem = y.mem := by
  let stop := base + cap
  let args := (initial 0 stop x.mem).regs
  let mid := NativeOrdered.banks y args
  let into : Fin 6 ↪ Fin (r + 6) := Fin.natAddEmb r
  let outOf : Fin r ↪ Fin (r + 6) := Fin.castAddEmb 6
  have disjoint (i : Fin 6) (j : Fin r) : into i ≠ outOf j := by
    intro equal
    have h : r + i.val = j.val := congrArg Fin.val equal
    omega
  have copy : ExecWithin (B := .exact) w (.op (.copy (into cursor) (outOf endpoint)))
      mid (mid.set (into cursor) (base + used)) 1 := by
    have read : mid.regs (outOf endpoint) = base + used :=
      (Fin.append_left _ _ endpoint).trans measured
    rw [← read]
    exact ExecWithin.copy
  let next := mid.set (into cursor) (base + used)
  have view : next.comap into = initial (base + used) stop y.mem := by
    apply Data.ext
    · funext i
      change Function.update mid.regs (into cursor) (base + used) (into i) =
        (initial (base + used) stop y.mem).regs i
      by_cases hi : i = cursor
      · subst i
        simp only [Function.update_self]
        exact (Nat.add_zero _).symm
      · rw [Function.update_of_ne (fun eq => hi (into.injective eq))]
        change Fin.append y.regs args (Fin.natAdd r i) = _
        rw [Fin.append_right]
        fin_cases i
        · exact (hi rfl).elim
        all_goals rfl
    · rfl
  have stopEq : base + used + (cap - used) = stop := by dsimp only [stop]; omega
  obtain ⟨checked, scan, iffZero, small, memory⟩ :=
    exec y.mem (w := w) (first := base + used) (length := cap - used) (stopEq ▸ room)
  rw [stopEq] at scan
  let z := checked.extend into next
  have runScan : ExecWithin w (code.rename into) next z (8 * (cap - used) + 2) :=
    (view.symm ▸ scan).rename into.injective
  have right : z.comap into = checked := Data.comap_extend into.injective ..
  have left : (z.comap outOf).regs = y.regs := by
    funext i
    change (checked.extend into next).regs (outOf i) = y.regs i
    rw [Data.extend_regs_of_forall_ne checked next _ (fun j => disjoint j i)]
    change Function.update mid.regs (into cursor) (base + used) (outOf i) = _
    rw [Function.update_of_ne (disjoint cursor i).symm]
    exact Fin.append_left ..
  have read : z.regs (Fin.natAdd r verdict) = checked.regs verdict :=
    congrFun (congrArg Data.regs right) verdict
  have runAll := (NativeOrdered.banks_exec run args).seq (copy.seq runScan)
  refine ⟨z, runAll.mono (by omega), ?_, read ▸ small, left, memory⟩
  rw [read, iffZero]
  constructor
  · intro zero i low
    have hi : i.val - used < cap - used := by omega
    simpa only [Nat.add_assoc, Nat.add_sub_of_le low] using zero ⟨i.val - used, hi⟩
  · intro zero j
    have hj : used + j.val < cap := by have := j.isLt; omega
    simpa only [Nat.add_assoc] using zero ⟨used + j.val, hj⟩ (Nat.le_add_right ..)

open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane in
/-- For a bit-valued reservation, the native zero test is exactly canonical padding. -/
theorem suffix_iff_eq_pad {base used cap : ℕ} (leCap : used ≤ cap)
    (candidate : BitString cap) {mem : ℕ → ℕ}
    (image : ShrinkVertexStep.ChoiceTapeAt candidate base mem) :
    (∀ i : Fin cap, used ≤ i.val → mem (base + i.val) = 0) ↔
      candidate = pad (fun i => candidate (Fin.castLE leCap i)) := by
  rw [eq_pad_iff leCap]
  refine ⟨fun zero => ⟨fun _ => rfl, fun i hi => ?_⟩, fun ⟨_, zero⟩ i hi => ?_⟩
  · simpa using (image i).symm.trans (zero i hi)
  · exact (image i).trans (congrArg Bool.toNat (zero i hi))

end Cslib.Circuits.Arithmetic.ParseTable.NativePaidPadding
