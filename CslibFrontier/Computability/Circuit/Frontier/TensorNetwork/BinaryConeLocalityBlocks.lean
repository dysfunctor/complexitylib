/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocality
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityWidths
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedFiberCharge

/-!
# Local agreement of numbered networks through one block

Two networks on one graph agree at a vertex when their tensors there have equal values on any
two assignments that agree on its incident strings, up to the transport of widths. This
relation passes through every numbering. Hence the width-local shrinking lemma holds for the
numbered output of a shrinking step: the output tensor at a numbered position depends only on
the input tensors at the positions it owns and the local data of the step there. The same holds
through all shrinking levels of a selected summand, for a refresh with possibly different old
widths outside the region of a port, and so for one whole selected block.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace WidthNetwork

variable {V E V' E' K : Type} {src dst : E → V}

end WidthNetwork

namespace BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout WidthNetwork

variable {K : Type} [Field K] (S : ShrinkGrid K) {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B)

end BinaryLane.ShrinkVertexStep

namespace BinaryLane.NativeOwnerSchedule.SelectedShrinks

open Geometry SixPartyLayout WidthNetwork

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ}

end BinaryLane.NativeOwnerSchedule.SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset PartyTensor RotationMap ShrinkPacking

variable {X : Type} {n : ℕ}

/-- The widths of the darts at the region of a port: the old darts leaving and entering its old
vertex. -/
def RegionWidthsAgree (P P' : BundlePlan X n) (x : X) : Prop :=
  ∀ k j, P.width (x, k) j = P'.width (x, k) j ∧
    P.width (P.base.symm (x, k)) j = P'.width (P.base.symm (x, k)) j

variable [DecidableEq X]

variable {D K : Type} [Field K] {pad : ℕ} {G : RotationMap (Fin n) D}

omit [DecidableEq X] in
/-- The old block widths of a region read only the widths of its region. -/
theorem blockWidth_eq {P P' : BundlePlan X n} (hbase : P.base = P'.base)
    (harr : P.arrival = P'.arrival) {x : X} (hw : RegionWidthsAgree P P' x) :
    P.blockWidth x = P'.blockWidth x := by
  obtain ⟨b, a, w⟩ := P
  obtain ⟨b', a', w'⟩ := P'
  change b = b' at hbase
  change a = a' at harr
  subst hbase harr
  funext e
  obtain ⟨s, j, k⟩ := e
  simp only [blockWidth]
  split
  · exact (hw k j).1
  · exact (hw k _).2

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap WidthNetwork

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) {ports : RotationMap (Fin (2 ^ p)) D} (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open WidthNetwork

namespace BlockTables

open NativeOwnerSchedule RefreshNumbering

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- The pre-refresh port of a numbered restored position of a placed block. -/
def refreshPort {n r : ℕ} {hn : 2 ≤ 2 ^ B.port} {nl : ∀ v i, B.graph.neighbor v i ≠ v}
    {L : Level n B.degree (laneBits B.port r B.degrees)} {F : Level (B.nextBases n) B.degree r}
    (place : BlockVertexHistory B.graph hn nl B.slots B.degrees L F)
    (x : Fin (B.nextBases n) × BitString r) :
    (Fin (beforeRefresh B.degrees n) × BitString r) × Fin (2 ^ B.port) :=
  (RefreshNumbering.output place.middle B.graph hn nl B.slots).nodes.symm x

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
