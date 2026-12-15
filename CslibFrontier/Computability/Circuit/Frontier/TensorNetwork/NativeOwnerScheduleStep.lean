/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshOwnerMask
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOwnerMasks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshOwnerMask
import all CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape

/-!
# The native backwards owner schedule has two numbered step kinds

A shrinking step reads its existing owner rows. A refresh step computes the
permutation of its numbered positions arithmetically. The same native code
selects either case from the public operation tag.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open WordRAM PortRefresh
open ShrinkVertexStep.NativePreparedOwnerMasks

/-- One physical shrinking or refresh transition in a selected history. -/
inductive Step : ℕ → ℕ → Type 1
  | shrink {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (rows : ℕ) :
      Step (n * 2 ^ shrinkBits j r) ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r)
  | refresh {n p r d₀ pad : ℕ} {D : Type} (A : Level n (2 ^ p) (p + r))
      (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
      (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) :
      Step (n * 2 ^ (p + r)) ((n * 2 ^ p) * 2 ^ r)

namespace Step

variable {old new : ℕ}

/-- The next numbered owner of the old vertex, in flat physical ordinals. -/
def owner : Step old new → Fin old → Fin new
  | .shrink step _ => step.ownerKey
  | @refresh n p r _ _ _ A ports hn nl slots =>
    fun i => positionNumber (n * 2 ^ p) r
      (RefreshNumbering.vertices A ports hn nl slots ((positionNumber n (p + r)).symm i))

/-- A shrinking step sends each physical position to the owner in its placement row. -/
theorem owner_shrink {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (rows : ℕ) :
    (shrink step rows).owner = step.ownerKey := by
  rw [owner]

/-- A refresh step carries the position through the vertex equivalence in numbered order. -/
theorem owner_refresh {n p r d₀ pad : ℕ} {D : Type} (A : Level n (2 ^ p) (p + r))
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) :
    (refresh A ports hn nl slots).owner = fun i => positionNumber (n * 2 ^ p) r
      (RefreshNumbering.vertices A ports hn nl slots ((positionNumber n (p + r)).symm i)) := by
  rw [owner]

/-- The immutable placement rows below the mask arena, when the step is shrinking. -/
def Inputs (step : Step old new) (bound : ℕ) (mem : ℕ → ℕ) : Prop :=
  match step with
  | @shrink n j r _ _ _ s rows =>
    rows + 2 * (n * 2 ^ shrinkBits j r) ≤ bound ∧
      ∀ i : Fin (n * 2 ^ shrinkBits j r), mem (rows + 2 * i.val) = (s.ownerKey i).val
  | .refresh .. => True

/-- The native backwards mask contains the truth value of the eventual owner at each vertex. -/
def Mask (select : Fin old → Bool) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin old, mem (base + i.val) = (select i).toNat

/-- Predicate and source data transported unchanged under an arena prefix frame. -/
theorem Inputs.congr_prefix {step : Step old new} {bound : ℕ} {mem next : ℕ → ℕ}
    (input : step.Inputs bound mem) (frame : ∀ a < bound, next a = mem a) :
    step.Inputs bound next := by
  cases step with
  | shrink s rows =>
    obtain ⟨before, words⟩ := input
    exact ⟨before, fun i => (frame _ (by have := i.isLt; omega)).trans (words i)⟩
  | refresh => trivial

private abbrev banks (n : ℕ) := n + 2
private abbrev side (n : ℕ) : Fin (banks n) := Fin.natAdd n 0
private abbrev zero (n : ℕ) : Fin (banks n) := Fin.natAdd n 1
private abbrev shrinkBank : Fin 32 → Fin 34 := Fin.castAdd 2
private abbrev refreshBank : Fin 22 → Fin 34 := Fin.castAdd 12

/-- Two fixed kernels share registers and choose the branch from a public selector. -/
def code : Code .exact 34 :=
  .branch (.eq (side 32) (zero 32)) (projectCode.rename shrinkBank)
    (NativeRefreshOwnerMask.code.rename refreshBank)

/-- Public dimensions and addresses used by a single backwards mask kernel. -/
inductive Visit where
  | shrink (old rows : ℕ)
  | refresh (old ports lanes : ℕ)

def Visit.positions : Visit → ℕ
  | .shrink n _ | .refresh n _ _ => n

def visit : Step old new → Visit
  | .shrink _ rows => .shrink old rows
  | @refresh _ p r _ _ _ _ _ _ _ _ => .refresh old (2 ^ p) (2 ^ r)

/-- Load either the numbered row projection or the refresh permutation radices. -/
def Visit.registers (v : Visit) (source dest : ℕ) : Fin 34 → ℕ :=
  match v with
  | .shrink n rows => Fin.append
    (projectInitial (oldProjection 1) rows source dest n (fun _ => 0)).regs ![0, 0]
  | .refresh n ports lanes => Fin.append (Fin.append
    (NativeRefreshOwnerMask.initial source dest ports lanes n (fun _ => 0)).regs
    (fun _ : Fin 10 => 0)) ![1, 0]

def registers (step : Step old new) (source dest : ℕ) : Fin 34 → ℕ :=
  step.visit.registers source dest

/-- Every mask writer's clock includes its native query and fixed branch overhead. -/
def ticks (step : Step old new) : ℕ :=
  match step with
  | .shrink .. => 32 * old + 4
  | .refresh .. => 25 * old + 4

/-- Which numerical arguments a step needs to fit in a word. -/
def FitsRadices (step : Step old new) (w : ℕ) : Prop :=
  match step with
  | .shrink .. => Fits w 32
  | @refresh _ p r _ _ _ _ _ _ _ _ => Fits w (2 ^ p) ∧ Fits w (2 ^ r)

/-- Run the shared-register dispatch and write only the predecessor mask interval. -/
theorem exec (step : Step old new) {w bound source dest : ℕ} (select : Fin new → Bool)
    (mem : ℕ → ℕ) (input : step.Inputs bound mem) (boundBefore : bound ≤ dest)
    (sourceBefore : source + new ≤ dest) (fits : Fits w (dest + old))
    (radices : step.FitsRadices w) (suffix : Mask select source mem) :
    ∃ y, ExecWithin w code ⟨step.registers source dest, mem⟩ y (step.ticks) ∧
      Mask (select ∘ step.owner) dest y.mem ∧
      ∀ a, a < dest ∨ dest + old ≤ a → y.mem a = mem a := by
  cases step with
  | @shrink n j r out A B s rows =>
    let x : Data 34 := ⟨(Step.shrink s rows).registers source dest, mem⟩
    obtain ⟨rm, image⟩ := input
    have rowAtId (i : ℕ) : rowAt (oldProjection 1) i = i := by
      simp [rowAt, oldProjection]
    have read (i : Fin (n * 2 ^ shrinkBits j r)) :
        mem (rows + 2 * rowAt (oldProjection 1) i.val) = (s.ownerKey i).val := by
      rw [rowAtId]
      exact image i
    obtain ⟨z, run, output, frame⟩ := project_exec (oldProjection 1) mem s.ownerKey select
      (fun i => by rw [rowAtId]; exact i.isLt) read suffix (rm.trans boundBefore)
      sourceBefore fits radices (fits_zero w) (by decide)
    have view : x.comap shrinkBank = projectInitial (oldProjection 1) rows source
        dest (n * 2 ^ shrinkBits j r) mem := by
      apply Data.ext
      · funext i
        exact Fin.append_left _ _ i
      · rfl
    have go : (Cond.eq (side 32) (zero 32)).Holds x := by
      rw [Cond.holds_eq]
      let shr := projectInitial (oldProjection 1) rows source dest (n * 2 ^ shrinkBits j r) mem
      change Fin.append shr.regs ![0, 0] (Fin.natAdd 32 0) =
        Fin.append shr.regs ![0, 0] (Fin.natAdd 32 1)
      rw [Fin.append_right, Fin.append_right]
      rfl
    have body := (view.symm ▸ run).rename (Fin.castAdd_injective 32 2)
    refine ⟨z.extend shrinkBank x, (ExecWithin.branch_pos go body).mono ?_, output, frame⟩
    simp only [ticks]
    omega
  | @refresh n p r d₀ pad D A ports hn nl slots =>
    let step := Step.refresh A ports hn nl slots
    let encode := positionNumber (n * 2 ^ p) r
    let eligible (u : Fin (n * 2 ^ p) × BitString r) := select (encode u) = true
    let x : Data 34 := ⟨step.registers source dest, mem⟩
    have bEq (b : Bool) : decide (b = true) = b := by cases b <;> rfl
    have mask : ChildMask (n * 2 ^ p) r eligible source mem := by
      unfold ChildMask
      intro i
      simpa only [eligible, encode, Equiv.apply_symm_apply, bEq] using suffix i
    obtain ⟨z, run, output, frame⟩ := NativeRefreshOwnerMask.exec A ports hn nl slots
      eligible mem mask sourceBefore fits radices.1 radices.2
    have view : x.comap refreshBank = NativeRefreshOwnerMask.initial source dest
        (2 ^ p) (2 ^ r) (n * 2 ^ (p + r)) mem := by
      apply Data.ext
      · funext i
        change Fin.append (Fin.append _ _) ![1, 0] (Fin.castAdd 2 (Fin.castAdd 10 i)) = _
        rw [Fin.append_left, Fin.append_left]
        rfl
      · rfl
    have no : ¬(Cond.eq (side 32) (zero 32)).Holds x := by
      rw [Cond.holds_eq]
      let start := NativeRefreshOwnerMask.initial source dest (2 ^ p) (2 ^ r)
        (n * 2 ^ (p + r)) mem
      let args := Fin.append start.regs (fun _ : Fin 10 => 0)
      change ¬Fin.append args ![1, 0] (Fin.natAdd 32 0) =
        Fin.append args ![1, 0] (Fin.natAdd 32 1)
      rw [Fin.append_right, Fin.append_right]
      decide
    have body := (view.symm ▸ run).rename (Fin.castAdd_injective 22 12)
    unfold ChildMask at output
    refine ⟨z.extend refreshBank x, ExecWithin.branch_neg no body, ?_, frame⟩
    intro i
    change z.mem (dest + i.val) = _
    simpa only [Step.owner, Function.comp_apply, eligible, encode, bEq] using output i

end Step

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
