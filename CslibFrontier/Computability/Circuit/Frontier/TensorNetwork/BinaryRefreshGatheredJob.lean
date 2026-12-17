/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage

/-!
# The gathered argument tape of a selected refresh port

The dense tie and incident expander arguments are physical slices of the
prepared record tape. After the native gather, the port reads its actual
selected scalar coordinates through the same references and record order.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Cslib.WordRAM PartyTensor PortRefresh RotationMap
open SixPartyLayout.NativeMotifInput

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

/-- The physical refresh node of the selected numbered position. -/
abbrev physicalNode := (output L ports hn nl slots).nodes.symm v

variable (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width e))
  {count : ℕ} (order : Records (ports := ports) (pad := pad) v ≃ Fin count)
  {outside : ℕ}

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
