/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.OwnedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalEvaluator

/-!
# Evaluate a selected shrinking term through its numbered ownership fiber

The evaluator reconstructs the original numbered arguments from their half-wires.
It passes the original factor read through the actual relocation fiber and
evaluates the installed party maps on their chosen shared and private arguments.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {K : Type} {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (N : A.Network K)

/-- Present the old numbered network on the physical darts of the selected term. -/
def inputNetwork : step.geometry.InputNetwork K :=
  (inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).network N

variable [CommSemiring K]
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

/-- Arguments of an original coefficient on the numbered darts before this step. -/
def originalArguments
    (u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v})
    (a : step.geometry.OldArgs (step.inputNetwork N).width u.val) :
    (e : Arc n (2 ^ j) (shrinkBits j r)) → BitString (N.width e) :=
  let input := inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute
  (Equiv.piCongrLeft' _ input.edges).symm
    (step.geometry.oldAssignment (step.inputNetwork N).width u.val a)

variable {N} in
/-- The incident numbered arguments used at one position in a packed term. -/
def packedArguments
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (e : step.geometry.IncidentSlots (first := step.layout) (out := out)
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))) (step.outputNumbering.nodes.symm v)) :
    BitString (step.geometry.paddedWidth term.width e.val) :=
  ((Equiv.piCongrLeft' (fun e => BitString (term.network.width e))
    step.outputNumbering.edges).symm bits) e.val

/-- Evaluate the selected numbered term with callbacks to its actual old owners. -/
noncomputable def termEvaluation :
    OwnedEvaluation N (step.outputNumbering.network term.network) step.place where
  read v old bits := term.evaluateWith (step.outputNumbering.nodes.symm v)
    (fun a _ u => old ((step.fiberEquiv v).symm u) (step.originalArguments N v u (a u)))
    (fun a y m => partyMaps term.order (step.inputNetwork N).width term.degree_pos term.width
      term.entry (extendArgs a) m.motif m.party
        (step.geometry.localMapInput term.width term.kept_pos
          (cyclicTag (tagNumbers (tagBits (2 ^ j)))) _
          (step.packedArguments term v bits) y m))
  correct v bits := by
    let physical := step.outputNumbering.nodes.symm v
    let args := step.packedArguments term v bits
    let old (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout physical)
        (_ : step.geometry.LocalPrivateFields step.layout term.width physical)
        (u : {u // step.geometry.relocate step.layout u = physical}) :=
      N.tensor ((step.fiberEquiv v).symm u).val (step.originalArguments N v u (a u))
    let maps (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout physical)
        (y : step.geometry.LocalPrivateFields step.layout term.width physical)
        (m : step.geometry.LocalMap step.layout physical) :=
      partyMaps term.order (step.inputNetwork N).width term.degree_pos term.width term.entry
        (extendArgs a) m.motif m.party
        (step.geometry.localMapInput term.width term.kept_pos
          (cyclicTag (tagNumbers (tagBits (2 ^ j)))) physical args y m)
    have hOld (a y u) : (step.geometry.inputTensor (step.inputNetwork N) u.val) (a u) =
        old a y u := rfl
    have physicalTensor : (step.outputNumbering.network term.network).tensor v bits =
        packedTensor term.order (step.inputNetwork N).width term.degree_pos term.width
          term.kept_pos _ (step.geometry.inputTensor (step.inputNetwork N)) term.entry
          physical args := rfl
    have hEval := term.packedTensor_eq_evaluateWith physical args old maps hOld (fun _ _ _ => rfl)
    change term.evaluateWith physical old maps = _
    exact hEval.symm.trans physicalTensor.symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
