/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmittedChildSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets

/-!
# From an admitted shrinking payload to the next weighted graph

One program reads the parent graph and candidate width words. The computed layout
selects the registers for numbering and labeling the child on the same memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeShrinkTransition

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

/-- Registers used to check a payload and materialize its physical child slots. -/
abbrev Prefix (k : ℕ) := NativeSelectedSlots.Registers k

/-- Registers used for two dart ranks, the numbered child graph, and its next labels. -/
abbrev Suffix (k₁ k₂ : ℕ) := ((NativeChildRankProducer.Registers k₁ + 14) +
  (NativeChildRankProducer.Registers k₂ + 14)) + 34 + 50

/-- Both possible suffix configurations use the same public dimensions and addresses. -/
@[expose] def childInitial (k₁ k₂ n j next tail slotBase descBase base : ℕ) (T : Tables)
    (flag : Bool) (mem : ℕ → ℕ) : Data (Suffix k₁ k₂) :=
  let r := shrinkBits next tail
  let out := 2 ^ next
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let v := nodes * 2 ^ r
  let bd := nodes * out
  let arcs := bd * 2 ^ r
  let src := NativeChildDartTable.dartBase base v arcs
  let second := src + arcs
  let dst := NativeChildDartTable.dartBase second v arcs
  let wb := dst + arcs
  let rb := wb + arcs
  let child := NativeChildGraph.rawGraph (rb + arcs) bd
  let labels := child.inverse + bd
  let x₁ := NativeChildDartTable.initial k₁ n j r out v arcs slotBase descBase base T flag mem
  let x₂ := NativeChildDartTable.initial k₂ n j r out v arcs slotBase descBase second T flag mem
  let finish := NativeNumberedChild.initial nodes next tail src dst slotBase wb rb child mem
  let labelStart := NativeNextLabels.initial child nodes next labels mem
  NativeOrdered.banks (NativeOrdered.banks (NativeOrdered.banks x₁ x₂.regs) finish.regs)
    labelStart.regs

/-- A register initialized to zero in the first branch of the numbering pass. -/
def zeroReg (k₁ k₂ : ℕ) : Fin (Suffix k₁ k₂) :=
  Fin.castAdd 50 (Fin.natAdd ((NativeChildRankProducer.Registers k₁ + 14) +
    (NativeChildRankProducer.Registers k₂ + 14)) (Fin.castAdd 14 (Fin.castAdd 10 (0 : Fin 10))))

/-- The dispatch test can read this zero before the first branch starts. -/
theorem zeroReg_eq (k₁ k₂ n j next tail slots desc base : ℕ) (T : Tables)
    (mem : ℕ → ℕ) :
    (childInitial k₁ k₂ n j next tail slots desc base T false mem).regs (zeroReg k₁ k₂) = 0 := by
  simp only [childInitial, zeroReg, NativeNumberedChild.initial, NativeOrdered.banks,
    Fin.append_left, Fin.append_right, NativeChildScatter.initial]
  rfl

/-- The public register arguments of the child pass are independent of memory. -/
theorem childInitial_with_memory (k₁ k₂ n j next tail slots desc base : ℕ) (T : Tables)
    (flag : Bool) (old mem : ℕ → ℕ) :
    childInitial k₁ k₂ n j next tail slots desc base T flag mem =
      ⟨(childInitial k₁ k₂ n j next tail slots desc base T flag old).regs, mem⟩ := by
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeShrinkTransition
