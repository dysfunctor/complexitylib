/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmittedChildSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner

/-!
# Terminal shrink from the selected history tape

Before a port refresh, the last shrinking level has a port prefix followed by the
remaining lanes. Its parent admission and its two numbered scatter passes share
one memory, including the records needed for later tensor lookup.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalTransition

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- Both possible suffix configurations use the same public dimensions and addresses. -/
@[expose] def childInitial (k₁ k₂ n j r out slotBase descBase base : ℕ) (T : Tables)
    (flag : Bool) (mem : ℕ → ℕ) : Data (NativeTerminalChild.Registers k₁ k₂) :=
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let v := nodes * 2 ^ r
  let bd := nodes * out
  let arcs := bd * 2 ^ r
  let src := NativeChildDartTable.dartBase base v arcs
  let second := src + arcs
  let dst := NativeChildDartTable.dartBase second v arcs
  let wb := dst + arcs
  let rb := wb + arcs
  let x₁ := NativeChildDartTable.initial k₁ n j r out v arcs slotBase descBase base T flag mem
  let x₂ := NativeChildDartTable.initial k₂ n j r out v arcs slotBase descBase second T flag mem
  let widths := NativeChildScatter.initial arcs src (slotBase + 5) 6 wb mem
  let routes := NativeChildScatter.initial arcs src dst 1 rb mem
  NativeOrdered.banks (NativeOrdered.banks x₁ x₂.regs) (NativeOrdered.banks widths routes.regs).regs

/-- A register initialized to zero in the first branch of the numbering pass. -/
def zeroReg (k₁ k₂ : ℕ) : Fin (NativeTerminalChild.Registers k₁ k₂) :=
  Fin.natAdd ((NativeChildRankProducer.Registers k₁ + 14) +
    (NativeChildRankProducer.Registers k₂ + 14)) (Fin.castAdd 10 (0 : Fin 10))

/-- The dispatch test can read this zero before the first branch starts. -/
theorem zeroReg_eq (k₁ k₂ n j r out slots desc base : ℕ) (T : Tables)
    (mem : ℕ → ℕ) :
    (childInitial k₁ k₂ n j r out slots desc base T false mem).regs (zeroReg k₁ k₂) = 0 := by
  simp only [childInitial, zeroReg, NativeOrdered.banks,
    Fin.append_left, Fin.append_right, NativeChildScatter.initial]
  rfl

/-- The public register arguments of the child pass are independent of memory. -/
theorem childInitial_with_memory (k₁ k₂ n j r out slots desc base : ℕ) (T : Tables)
    (flag : Bool) (old mem : ℕ → ℕ) :
    childInitial k₁ k₂ n j r out slots desc base T flag mem =
      ⟨(childInitial k₁ k₂ n j r out slots desc base T flag old).regs, mem⟩ := by
  rfl

/-- Register count of the admission prefix and both possible terminal numbering banks. -/
abbrev Registers (k k₁ k₂ : ℕ) := NativeSelectedSlots.Registers k +
  (NativeTerminalChild.Registers k₁ k₂ + NativeTerminalChild.Registers k₁ k₂)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalTransition
