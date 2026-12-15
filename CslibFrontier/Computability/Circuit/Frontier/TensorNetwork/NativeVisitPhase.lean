/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitArguments
public import CslibFrontier.Computability.WordRAM.LayoutExpressionPhase
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCompleteFrame
import all CslibFrontier.Computability.WordRAM.LayoutExpressionRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# One complete native visit from compact public registers

A linked call writes the row and leaves the next fourteen words in the same low registers.
The final call writes the terminal row. Both can reuse arbitrary prior scratch contents.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {K D : Type} [Fintype D]

def current (T : BlockTables K D) (linked : Bool) (s : State) :=
  layout T s (if linked then s.remaining + 1 else 0)

def nextNodes (T : BlockTables K D) (linked : Bool) (s : State) :=
  if linked then T.nextBases s.n else 0

def nextSuffix (T : BlockTables K D) (linked : Bool) (s : State) :=
  if linked then T.inputLanes s.suffix s.remaining else 0

def successor (T : BlockTables K D) (i t : Params) (linked : Bool) (s : State) :=
  if linked then advance T i t s else s

def row (T : BlockTables K D) (i t : Params) (linked : Bool) (s : State) : InputWords :=
  let x := current T linked s
  let n := nextNodes T linked s
  .mk (rowSize i t T)
    (if n = 0 then x.lastWords T i t else x.linkWords T i t n (nextSuffix T linked s))

/-- Capacity charged by a visit, in terms of its actual arguments, outputs and graph workspace. -/
def phaseBound (T : BlockTables K D) (i t : Params) (scratch : ℕ) (linked : Bool)
    (s : State) : ℕ :=
  let x := current T linked s
  let n := nextNodes T linked s
  let j := T.degrees.headD T.port
  let r := laneBits T.port (nextSuffix T linked s) T.degrees.tail
  let args := (CompleteFrame.initial T i t scratch x n (nextSuffix T linked s)
    s.address (fun _ => 0)).regs
  let prep := Finset.univ.sup (Fin.append (inputs (successor T i t linked s)) args)
  let limit := Finset.univ.sup (x.shrinkWords T i t)
  let tail := if n = 0 then 0 else x.frontier T + 5 * (n * 2 ^ j) + n + n + 2 ^ shrinkBits j r
  prep + limit + 2 ^ (T.port + x.suffix) + x.frontier T + r + (s.address + rowSize i t T) + tail

private theorem sup_append_words {a b : ℕ} (f : Fin a → ℕ) (g : Fin b → ℕ) :
    Finset.univ.sup (Fin.append f g) = max (Finset.univ.sup f) (Finset.univ.sup g) := by
  apply Nat.le_antisymm
  · refine Finset.sup_le (fun i _ => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (Finset.le_sup (f := f) (Finset.mem_univ j)).trans (le_max_left ..)
    · rw [Fin.append_right]
      exact (Finset.le_sup (f := g) (Finset.mem_univ j)).trans (le_max_right ..)
  · refine max_le (Finset.sup_le (fun j _ => ?_)) (Finset.sup_le (fun j _ => ?_))
    · exact (Fin.append_left f g j).symm.trans_le
        (Finset.le_sup (f := Fin.append f g) (Finset.mem_univ _))
    · exact (Fin.append_right f g j).symm.trans_le
        (Finset.le_sup (f := Fin.append f g) (Finset.mem_univ _))

/-- Inserting zero-initialized temporary registers leaves the capacity unchanged. -/
theorem phaseBound_eq (T : BlockTables K D) (i t : Params) (scratch : ℕ) (linked : Bool)
    (s : State) : phaseBound T i t scratch linked s = phaseBound T i t 0 linked s := by
  have zeros (k : ℕ) : Finset.univ.sup (fun _ : Fin k => (0 : ℕ)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le (fun _ _ => le_rfl))
  simp only [phaseBound, CompleteFrame.initial, NativeOrdered.banks, Row.initial, sup_append_words,
    zeros]

/-- Fixed-clock linked and final calls. Each writes the complete physical row and returns
the compact successor in the same registers used at entry. -/
theorem phase_with_capacity (T : BlockTables K D) (i t : Params) (linked : Bool) :
    ∃ (extra ticks : ℕ) (p : Code .exact (14 + extra)),
      ∀ s (x : Data (14 + extra)) w, (∀ a, x.regs (a.castAdd extra) = inputs s a) →
        Fits w (phaseBound T i t 0 linked s) →
        ∃ y, ExecWithin w p x y ticks ∧ (row T i t linked s).At s.address y.mem ∧
          (∀ a, a < s.address ∨ s.address + rowSize i t T ≤ a → y.mem a = x.mem a) ∧
          ∀ a, y.regs (a.castAdd extra) = inputs (successor T i t linked s) a := by
  obtain ⟨scratch, time, body, run⟩ := CompleteFrame.writer_for_outputs T i t
  let args (s : State) := (CompleteFrame.initial T i t scratch (current T linked s)
    (nextNodes T linked s) (nextSuffix T linked s) s.address (fun _ => 0)).regs
  have forms : Bank inputs (fun s => Fin.append (inputs (successor T i t linked s)) (args s)) := by
    cases linked with
    | true => exact linkedBank T i t scratch
    | false => exact Bank.append (fun a => Scalar.input a) (finalBank T i t scratch)
  obtain ⟨extra, overhead, p, advance⟩ := Assignments.phase_for_outputs forms body
  let j := T.degrees.headD T.port
  let prep (s : State) := Finset.univ.sup (Fin.append (inputs (successor T i t linked s)) (args s))
  let limit (x : FrameLayout) := Finset.univ.sup (x.shrinkWords T i t)
  refine ⟨extra, overhead + time, p, ?_⟩
  intro s x w reads fits
  rw [← phaseBound_eq T i t scratch linked s] at fits
  let cur := current T linked s
  let n := nextNodes T linked s
  let r := laneBits T.port (nextSuffix T linked s) T.degrees.tail
  have cap : Fits w (prep s + limit cur + 2 ^ (T.port + cur.suffix) + cur.frontier T + r +
      (s.address + rowSize i t T) +
      (if n = 0 then 0 else cur.frontier T + 5 * (n * 2 ^ j) + n + n + 2 ^ shrinkBits j r)) := fits
  have spanPos := Nat.two_pow_pos (T.port + cur.suffix)
  have tailPos := Nat.two_pow_pos (shrinkBits j r)
  have after (pos : 0 < n) : Fits w (cur.frontier T + 5 * (n * 2 ^ j) + n + n) ∧
      Fits w (2 ^ shrinkBits j r) := by
    simp only [Nat.ne_of_gt pos, ↓reduceIte] at cap
    constructor <;> apply cap.of_le <;> omega
  obtain ⟨u, execute, written, outside⟩ := run cur n (nextSuffix T linked s) s.address x.mem w
    (fun a => (cap.of_le (show limit cur ≤ _ by omega)).of_le
      (Finset.le_sup (f := cur.shrinkWords T i t) (Finset.mem_univ a)))
    (cap.of_le (by omega)) (cap.of_le (by omega))
    (cap.of_le (by omega)) (cap.of_le (by omega)) after
  rw [initial_mem] at execute
  obtain ⟨y, ticks, mem, regs⟩ := advance s x w u time reads
    (fun a => (cap.of_le (show prep s ≤ _ by omega)).of_le
      (Finset.le_sup (f := Fin.append (inputs (successor T i t linked s)) (args s))
        (Finset.mem_univ a))) execute
  exact ⟨y, ticks, mem.symm ▸ written, fun a ha => (congrFun mem a).trans (outside a ha), regs⟩

/-- Package the visit capacity together with the fixed program. -/
theorem exists_phase (T : BlockTables K D) (i t : Params) (linked : Bool) :
    ∃ (extra ticks : ℕ) (p : Code .exact (14 + extra)) (bound : State → ℕ),
      ∀ s (x : Data (14 + extra)) w, (∀ a, x.regs (a.castAdd extra) = inputs s a) →
        Fits w (bound s) →
        ∃ y, ExecWithin w p x y ticks ∧ (row T i t linked s).At s.address y.mem ∧
          (∀ a, a < s.address ∨ s.address + rowSize i t T ≤ a → y.mem a = x.mem a) ∧
          ∀ a, y.regs (a.castAdd extra) = inputs (successor T i t linked s) a := by
  obtain ⟨extra, ticks, p, run⟩ := phase_with_capacity T i t linked
  exact ⟨extra, ticks, p, phaseBound T i t 0 linked, run⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit
