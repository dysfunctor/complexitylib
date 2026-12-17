/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshLocalRecords

/-!
# Evaluate a restored port at its actual record addresses

At each restored position, the unique old factor uses its own numbered tensor
and the hidden half-wires. The single grouped-map record reads the selected port
entry, using these half-wires and the incident words of the restored network.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Finset PortRefresh RotationMap

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (t : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

/-- Independent half-wires of the original tensor at the physical port. -/
abbrev HiddenArguments :=
  (plan L N).Half ((output L ports hn nl slots).nodes.symm v)

/-- Arguments from the numbered shared words at the same selected port. -/
abbrev IncidentArguments :=
  BundlePlan.PortArguments t ((output L ports hn nl slots).nodes.symm v)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Compressor Finset PortRefresh RotationMap

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
