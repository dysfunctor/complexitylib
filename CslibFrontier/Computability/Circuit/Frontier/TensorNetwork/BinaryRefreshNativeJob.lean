/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGatheredJob

/-!
# Execute the native job of the same selected physical port

The actual chosen port template supplies the local scalar table, selector
width, arities and native register image. The aggregate counter result
therefore names the original prepared contraction's scalar references.
-/

@[expose] public section

namespace Cslib.RotationMap.PortTemplate

open Cslib.WordRAM PartyTensor Cslib.Circuits.Frontier.SixPartyLayout
open Cslib.Circuits.Frontier.PortRefresh

variable {n : ℕ} {D K : Type} {G : RotationMap (Fin n) D}
  {old : RefreshTie (Fin n) → ℕ} {announced : Fin n × D → ℕ}
  (T : G.PortTemplate old announced K)

/-- Number of incident fields of the fixed port graph. -/
abbrev probes := 2 * @Fintype.card D T.finite

/-- Number of declared width columns of the full graph. -/
abbrev arcCount := n * @Fintype.card D T.finite

/-- Extra columns beyond the first coordinate of a scalar row. -/
abbrev extra := (4 * n + T.probes) - 1

/-- Transport the exact gathered internal widths to the template's admission widths. -/
def inputBits (v : Fin n) (bits : (e : G.PortArcs v) → BitString (announced e.val)) :
    (e : G.PortArcs v) → BitString (T.copies * T.headerWidth + T.payload e.val) :=
  fun e => T.width_eq e.val ▸ bits e

end Cslib.RotationMap.PortTemplate

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PartyTensor PortRefresh RotationMap

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

local notation "physical" => physicalNode (L := L) (ports := ports) (hn := hn)
  (nl := nl) (slots := slots) v

/-- The actual native template attached to this numbered term position. -/
def nativeTemplate := term.template (physical).1

variable (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width e))

/-- The literal demand words addressed at this numbered port. -/
def nativeDemand : WireEnds tieSrc tieDst ((plan L N).blockWidth (physical).1) (physical).2 :=
  let z := incidentArguments L N hn nl slots term v bits
  (plan L N).localEnds physical h z.out z.inc

/-- The exact incident fields of this numbered port. -/
def nativeArcBits (e : ports.PortArcs (physical).2) : BitString (term.width (physical).1 e.val) :=
  (incidentArguments L N hn nl slots term v bits).internal e

/-- The native template consumes the original addressed prepared map occurrence. -/
theorem nativeTemplate_select_eq :
    (nativeTemplate (hn := hn) (nl := nl) (slots := slots) term v).select (physical).2
      (nativeDemand term v h bits) (nativeArcBits term v bits) =
      (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).selectParameters v h bits () :=
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
