/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeOccurrenceReplay
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Static dispatch of a mixed compressor job tape

A tag selects one of two fixed native row actors, each with its own
register allocation. The row retains its actual selected labels and
adds only the cost of the branch and the admission-bit copy.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay.Dispatch

open Cslib.WordRAM

variable {left right k : ℕ}

/-- One exact register bank for each actor and three dispatch registers. -/
abbrev registers (left right : ℕ) := left + (right + 3)

private abbrev leftBank : Fin left → Fin (registers left right) := Fin.castAdd (right + 3)

private abbrev rightBank (i : Fin right) : Fin (registers left right) :=
  Fin.natAdd left (Fin.castAdd 3 i)

private abbrev control (i : Fin 3) : Fin (registers left right) :=
  Fin.natAdd left (Fin.natAdd right i)

private abbrev tag : Fin (registers left right) := control 0
private abbrev zero : Fin (registers left right) := control 1
private abbrev accepted : Fin (registers left right) := control 2

private def test (left right : ℕ) : Cond (registers left right) := .eq tag zero

private def leftCode (A : Actor left) : Code .exact (registers left right) :=
  .seq (A.code.rename leftBank) (.op (.copy accepted (leftBank A.verdict)))

private def rightCode (B : Actor right) : Code .exact (registers left right) :=
  .seq (B.code.rename rightBank) (.op (.copy accepted (rightBank B.verdict)))

/-- The fixed dispatch actor reports the selected row's actual verdict. -/
def actor (A : Actor left) (B : Actor right) : Actor (registers left right) where
  code := .branch (test left right) (leftCode A) (rightCode B)
  verdict := accepted

/-- Put a shrinking actor's exact register row into the left dispatch branch. -/
def leftRow (right : ℕ) (row : Row left k) : Row (registers left right) k where
  words i := Fin.addCases row.words (Fin.addCases (fun _ : Fin right => 0) ![0, 0, 0]) i
  clock := row.clock + 3
  copies := row.copies
  selected := row.selected

/-- Put a refresh actor's exact register row into the right dispatch branch. -/
def rightRow (left : ℕ) (row : Row right k) : Row (registers left right) k where
  words i := Fin.addCases (fun _ : Fin left => 0) (Fin.addCases row.words ![1, 0, 0]) i
  clock := row.clock + 3
  copies := row.copies
  selected := row.selected

/-- On a left row the dispatcher runs the left physical actor and retains its exact labels. -/
theorem left_runs (A : Actor left) (B : Actor right) (L : Layout) {w : ℕ} (row : Row left k)
    (mem : ℕ → ℕ) (runs : Runs A L w row mem) :
    Runs (actor A B) L w (leftRow right row) mem := by
  obtain ⟨a, ha, bit, counts, frame⟩ := runs
  let x : Data (registers left right) := ⟨(leftRow right row).words, mem⟩
  have inj := Fin.castAdd_injective left (right + 3)
  have view : x.comap leftBank = ⟨row.words, mem⟩ := by
    apply Data.ext
    · funext i
      simp only [x, leftRow, Data.comap_regs, Fin.addCases_left]
    · rfl
  let z := a.extend leftBank x
  have run := ExecWithin.rename inj (view.symm ▸ ha)
  have hBit : z.regs (leftBank A.verdict) = row.selected.isSome.toNat :=
    (Data.extend_regs_of_eq inj a x _ _ rfl).trans bit
  let y := z.set accepted row.selected.isSome.toNat
  have finish : ExecWithin (B := .exact) w (.op (.copy accepted (leftBank A.verdict))) z y 1 := by
    dsimp only [y]
    rw [← hBit]
    exact ExecWithin.copy
  have chooseLeft : (test left right).Holds x := by
    change x.regs tag = x.regs zero
    simp only [x, leftRow, tag, zero, control, Fin.addCases_right]
    rfl
  refine ⟨y, (ExecWithin.branch_pos (neg := rightCode B) chooseLeft (run.seq finish)).mono
    (by change row.clock + 1 + 1 ≤ row.clock + 3; omega), ?_, counts, frame⟩
  change (Function.update z.regs accepted row.selected.isSome.toNat) accepted = _
  rw [Function.update_self]
  rfl

/-- On a right row the dispatcher runs the right physical actor and retains its exact labels. -/
theorem right_runs (A : Actor left) (B : Actor right) (L : Layout) {w : ℕ} (row : Row right k)
    (mem : ℕ → ℕ) (runs : Runs B L w row mem) :
    Runs (actor A B) L w (rightRow left row) mem := by
  obtain ⟨a, ha, bit, counts, frame⟩ := runs
  let x : Data (registers left right) := ⟨(rightRow left row).words, mem⟩
  have inj : (rightBank (left := left) (right := right)).Injective :=
    (Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)
  have view : x.comap rightBank = ⟨row.words, mem⟩ := by
    apply Data.ext
    · funext i
      simp only [x, rightRow, Data.comap_regs, rightBank, Fin.addCases_right, Fin.addCases_left]
    · rfl
  let z := a.extend rightBank x
  have run := ExecWithin.rename inj (view.symm ▸ ha)
  have hBit : z.regs (rightBank B.verdict) = row.selected.isSome.toNat :=
    (Data.extend_regs_of_eq inj a x _ _ rfl).trans bit
  let y := z.set accepted row.selected.isSome.toNat
  have finish : ExecWithin (B := .exact) w (.op (.copy accepted (rightBank B.verdict))) z y 1 := by
    dsimp only [y]
    rw [← hBit]
    exact ExecWithin.copy
  have chooseRight : ¬ (test left right).Holds x := by
    change x.regs tag ≠ x.regs zero
    simp only [x, rightRow, tag, zero, control, Fin.addCases_right]
    exact Nat.one_ne_zero
  refine ⟨y, ExecWithin.branch_neg (pos := leftCode A) chooseRight (run.seq finish),
    ?_, counts, frame⟩
  change (Function.update z.regs accepted row.selected.isSome.toNat) accepted = _
  rw [Function.update_self]
  rfl

end Cslib.Circuits.Frontier.SixPartyLayout.NativeOccurrenceReplay.Dispatch
