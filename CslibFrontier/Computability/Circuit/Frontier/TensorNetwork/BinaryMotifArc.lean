/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBundleWidths
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBundleWidths

/-!
# Original CD arcs of the numbered motif rows

The CD ordinal in the four-word physical descriptor addresses the same original arc for
either possible child layout and every weighted term.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Original outgoing numbered arc of the physical CD motif. -/
def motifArc (m : step.geometry.Motif) : Arc n (2 ^ j) (shrinkBits j r) :=
  (inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).edges.symm m.val

/-- The ordinal stored in the CD column of a paired demand descriptor is the source
of the very same motif used for the three role addresses. -/
theorem motifArc_ordinal (b) (i : Fin (3 * quarter (2 ^ j))) :
    let q := quarter (2 ^ j)
    let O := relativeBundleOrder step.geometry
    (step.orderedAt (bundleNumber n j r b)
      ⟨q + i.val, by have := i.isLt; unfold bundleStride; omega⟩).val =
      arcNumber n _ _ (step.motifArc (O.motifOrder (b, i))) := by
  intro q O
  let z : Fin (q + 3 * q) := finSumFinEquiv (.inr i)
  have order := step.orderedAt_val b z
  have right := (step.ordered_right b i).trans (step.ordinal_right _)
  exact order.trans right

/-- The descriptor may be built before a payload or its layout has been selected. -/
theorem motifArc_at_eq {out' : ℕ} {B' : Level (n * 2 ^ tagBits (2 ^ j)) out' r}
    (other : ShrinkVertexStep A B')
    (t : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) :
    step.motifArc (step.motifAt t) = other.motifArc (other.motifAt t) := by
  obtain ⟨G, canon, comm, old, first, route⟩ := step
  obtain ⟨H, same, comm', old', first', route'⟩ := other
  subst G
  subst H
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
