/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifFrame
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifSlice
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalExpansion
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds

/-!
# Prepare and share the actual absorbed half-wire

Both incident map supplies read the one selected internal word at its owner.
The physical copy keeps the source field and every other row unchanged.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))

variable (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (e : Incident m.party)

/-- The actual private argument of an incident absorbed wire at this party. -/
abbrev absorbedArgument (absorbed : firstGroup e.val = step.layout) :
    Private step.layout (Prod.snd (Subtype.val (Sigma.fst m))) :=
  ⟨e.val, absorbed, (internal_at e absorbed).trans (Sigma.snd m).property⟩

/-- The full supply tuple reads the same hidden word, regardless of the incident end. -/
theorem preparedMapSupply_absorbed (absorbed : firstGroup e.val = step.layout) :
    step.preparedMapSupply N term v h bits m e =
      h.2 m.fst (step.absorbedArgument v m e absorbed) := by
  obtain ⟨⟨⟨motif, atSite⟩, owner⟩, ⟨p, here⟩⟩ := m
  change SixPartyLayout.site step.layout p = atSite at here
  subst atSite
  simp only [preparedMapSupply, localMapInput, readFields]
  rw [dite_eq_left absorbed]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
