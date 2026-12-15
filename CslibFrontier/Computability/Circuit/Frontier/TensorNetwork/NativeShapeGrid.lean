/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGridAdmission
public import CslibFrontier.Computability.WordRAM.ScratchInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables

/-!
# Write the public shape grid for shrinking

The fixed grid of shape bounds is part of the program. Its starting address is supplied at run
time. A single copy serves every stage of the shrinking iteration.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativeShapeGrid

open WordRAM SixPartyLayout BinaryLane.RefreshNumbering.NativePortTables

variable {R : ℕ}

private def direction (ab cd : Fin (R + 1)) : Demand → Fin (R + 1)
  | .ab => ab
  | .cd => cd

private def words (bound : (Demand → Fin (R + 1)) → ℕ) :=
  tableWords fun ab cd => bound (direction ab cd)

def code (bound : (Demand → Fin (R + 1)) → ℕ) : Code .exact 3 := putWords (words bound)

def initial (base : ℕ) (mem : ℕ → ℕ) : Data 3 := writerInput base mem

def install (bound : (Demand → Fin (R + 1)) → ℕ) (base : ℕ) (mem : ℕ → ℕ) :=
  ScratchInput.installPrefix mem ((words bound).getD · 0) base ((R + 1) * (R + 1))

theorem holds (bound : (Demand → Fin (R + 1)) → ℕ) (base : ℕ) (mem : ℕ → ℕ) :
    NativeGridAdmission.Holds R bound base (install bound base mem) := by
  intro z
  let i := finProdFinEquiv (z .ab, z .cd)
  have hi : (z .ab).val * (R + 1) + (z .cd).val < (R + 1) * (R + 1) := by
    have atI : i.val = (z .ab).val * (R + 1) + (z .cd).val := by
      change (z .cd).val + (R + 1) * (z .ab).val = _
      ac_rfl
    exact atI ▸ i.isLt
  rw [install, ScratchInput.installPrefix_read hi]
  change (tableWords _).getD _ 0 = _
  rw [tableWords_at]
  exact congrArg bound (funext fun d => by cases d <;> rfl)

theorem outside (bound : (Demand → Fin (R + 1)) → ℕ) (base : ℕ) (mem : ℕ → ℕ)
    (a : ℕ) (ha : a < base ∨ base + (R + 1) * (R + 1) ≤ a) :
    install bound base mem a = mem a := ScratchInput.installPrefix_outside ha

/-- Reinstalling the grid after restoring the old suffix recovers the selected memory. -/
theorem restore (bound : (Demand → Fin (R + 1)) → ℕ) (base : ℕ) (mem old : ℕ → ℕ)
    (above : ∀ a, base ≤ a → mem a = install bound base old a) :
    install bound base (fun a => if a < base then mem a else old a) = mem := by
  funext a
  by_cases low : a < base
  · rw [outside _ _ _ _ (.inl low)]
    simp [low]
  · rw [above a (Nat.le_of_not_gt low)]
    simp only [install, ScratchInput.installPrefix]
    split
    · rfl
    · simp

theorem install_fits (bound : (Demand → Fin (R + 1)) → ℕ) (base : ℕ) (mem : ℕ → ℕ)
    {w : ℕ} (cells : ∀ a, Fits w (mem a)) (values : ∀ z, Fits w (bound z)) :
    ∀ a, Fits w (install bound base mem a) := by
  intro a
  unfold install ScratchInput.installPrefix
  split
  · next h =>
      have lt : a - base < (words bound).length := by
        rw [show (words bound).length = (R + 1) * (R + 1) from tableWords_length _]
        omega
      change Fits w ((words bound).getD (a - base) 0)
      rw [List.getD_eq_getElem _ _ lt]
      exact tableWords_fits _ (fun i j => values (direction i j)) _ (List.getElem_mem lt)
  · exact cells a

theorem exec (bound : (Demand → Fin (R + 1)) → ℕ) (base : ℕ) (mem : ℕ → ℕ)
    {w : ℕ} (room : Fits w (base + (R + 1) * (R + 1))) (values : ∀ z, Fits w (bound z)) :
    ∃ y, ExecWithin w (code bound) (initial base mem) y (3 * ((R + 1) * (R + 1)) + 1) ∧
      y.mem = install bound base mem := by
  have len : (words bound).length = (R + 1) * (R + 1) := tableWords_length _
  obtain ⟨y, run, contents⟩ := putWords_exec (words bound) (writerInput base mem) rfl
    (by change Fits w (base + (words bound).length); rwa [len])
    (tableWords_fits _ (fun a b => values (direction a b)))
  rw [len] at run contents
  exact ⟨y, run, contents⟩

end Cslib.Circuits.Frontier.ShrinkPacking.NativeShapeGrid
