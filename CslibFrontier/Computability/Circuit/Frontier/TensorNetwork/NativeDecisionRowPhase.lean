/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRowWriter
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitSchedule
import all CslibFrontier.Computability.WordRAM.LayoutExpressionRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition

/-!
# Advancing the public decision-row writer

Each phase writes the actual row and retains the fourteen public words needed for its successor.
The destination advances by the deciding register count, including its guards and graph link.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock LayoutExpression
open Visit.Control
open NativeOrdered (fits_append)

variable {K D : Type} [Fintype D] (T : BlockTables K D)

def advanceRow (i t : Params) (s : Visit.State) : Visit.State :=
  { Visit.advance T i t s with address := s.address + rowSize T i t }

def phaseNext (i t : Params) (link : Bool) (s : Visit.State) : Visit.State :=
  if link then advanceRow T i t s else s

private theorem inputs_address (s : Visit.State) (dst : ℕ) :
    Visit.inputs { s with address := dst } = Function.update (Visit.inputs s) 12 dst := by
  funext j
  fin_cases j <;> simp [Visit.inputs, Fin.isValue]

private theorem next_forms (i t : Params) (link : Bool) :
    Bank Visit.inputs (fun s => Visit.inputs (phaseNext T i t link s)) := by
  cases link with
  | false => exact fun a => Scalar.input a
  | true =>
    have eq (s : Visit.State) : Visit.inputs (advanceRow T i t s) =
        Function.update (Visit.inputs (Visit.advance T i t s)) 12 (s.address + rowSize T i t) :=
      inputs_address ..
    change Bank Visit.inputs (fun s => Visit.inputs (advanceRow T i t s))
    simp_rw [eq]
    exact Bank.update 12 (Visit.advanceBank T i t)
      ((Scalar.input (env := Visit.inputs) 12).add (Scalar.literal _))

def phaseRow (i t : Params) (link : Bool) (s : Visit.State) : InputWords :=
  ⟨rowSize T i t, visitWords T i t link s⟩

def rowBound (i t : Params) (link : Bool) (s : Visit.State) : ℕ :=
  Finset.univ.sup (Visit.inputs s) + Finset.univ.sup (Visit.inputs (phaseNext T i t link s)) +
    Finset.univ.sup (visitWords T i t link s) + (s.address + rowSize T i t) + 1

private theorem phase_exec (i t : Params) (link : Bool) :
    ∃ (extra ticks : ℕ) (p : Code .exact (14 + extra)), ∀ s x w,
      (∀ a, x.regs (a.castAdd extra) = Visit.inputs s a) → Fits w (rowBound T i t link s) →
      ∃ y, ExecWithin w p x y ticks ∧ (phaseRow T i t link s).Writes s.address x.mem y.mem ∧
        ∀ a, y.regs (a.castAdd extra) = Visit.inputs (phaseNext T i t link s) a := by
  obtain ⟨scratch, time, body, build⟩ := row_writer T i t link
  let args (s : Visit.State) := (Row.initial (Visit.inputs s) scratch s.address (fun _ => 0)).regs
  have regs : Bank Visit.inputs args := by
    have reads : Bank Visit.inputs Visit.inputs := fun a => Scalar.input a
    have dest : Scalar Visit.inputs Visit.State.address := Scalar.input 12
    dsimp only [args, Row.initial]
    layout_forms
  obtain ⟨extra, overhead, p, work⟩ := Assignments.phase_for_outputs
    (Bank.append (next_forms T i t link) regs) body
  refine ⟨extra, overhead + time, p, ?_⟩
  intro s x w reads fit
  unfold rowBound at fit
  have small {m : ℕ} {f : Fin m → ℕ} (h : Fits w (Finset.univ.sup f)) (a : Fin m) :
      Fits w (f a) := h.of_le (Finset.le_sup (f := f) (Finset.mem_univ a))
  have fw := small (f := visitWords T i t link s) (fit.of_le (by omega))
  have dest : Fits w (s.address + rowSize T i t) := fit.of_le (by omega)
  obtain ⟨u, exec, bytes, frame⟩ := build s s.address x.mem w fw dest
  have good : ∀ j, Fits w (Fin.append (Visit.inputs (phaseNext T i t link s)) (args s) j) := by
    apply fits_append (small (fit.of_le (by omega)))
    apply fits_append (fits_append (small (fit.of_le (by omega))) (fun _ => fits_zero _))
    intro j
    fin_cases j
    · exact dest.of_le (Nat.le_add_right ..)
    · exact fit.of_le (show 1 ≤ _ by omega)
  obtain ⟨y, go, same, state⟩ := work s x w u time reads good exec
  exact ⟨y, go, ⟨same.symm ▸ bytes, fun a ha => (congrFun same a).trans (frame a ha)⟩, state⟩

/-- Both phases share a fixed register count and preserve the countdown controls. -/
theorem phase_programs (i t : Params) :
    ∃ (e : ℕ) (ticks : Bool → ℕ) (p : Bool → Code .exact (regs e)),
      ∀ link s x w, Live s x → Fits w (rowBound T i t link s) →
        ∃ y, ExecWithin w (p link) x y (ticks link) ∧
          (phaseRow T i t link s).Writes s.address x.mem y.mem ∧
          Live (phaseNext T i t link s) y := by
  choose need cost body run using phase_exec T i t
  let e := max (need true) (need false)
  have bound (b : Bool) : need b ≤ e := by
    cases b <;> first | exact le_max_left .. | exact le_max_right ..
  choose p work using fun b => embed_phase (run b) e (bound b)
  exact ⟨e, cost, p, work⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
