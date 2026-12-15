/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.AddressedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshEvaluator

/-!
# Typed map and field reads of one selected refresh term

The old factor consumes its independent half-fields. The actual grouped map
consumes the dense tie ends, the incident expander words, and its selected
local entry. Bundle words are read before taking their destination slices.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Finset PartyTensor PortRefresh RotationMap

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (t : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

/-- The immediate refresh address family at the selected physical port. -/
abbrev Records := ports.RefreshRecord pad (finProdFinEquiv.symm v.1).2

/-- Read the numbered half-fields before assembling the old tensor or a dense tie. -/
def addressedHalves (reads : ContractionReads (Records (ports := ports) (pad := pad) v) K)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v) :
    HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v :=
  ⟨fun j => reads.field (.half 0 j) _ (h.1 j),
    fun j => reads.field (.half 1 j) _ (h.2 j)⟩

/-- Read the actual grouped table with addressed external, tie, and expander fields. -/
def addressedMap (reads : ContractionReads (Records (ports := ports) (pad := pad) v) K)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
    (z : IncidentArguments (hn := hn) (nl := nl) (slots := slots) t v) : K :=
  let physical := (output L ports hn nl slots).nodes.symm v
  let out := reads.field (.bundle 0) _ z.out
  let inc := reads.field (.bundle 1) _ z.inc
  let ends := (plan L N).localEnds physical h out inc
  reads.scalar .localMap (t.entry physical
    (fun e i => reads.field (.tie e i) _ (ends e i))
    (fun e => reads.field (.arc e) _ (z.internal e)))

/-- Evaluate the selected restored tensor using the immediate physical record keys. -/
noncomputable def addressedTerm :
    AddressedEvaluation N (termNetwork L N hn nl slots t) (vertices L ports hn nl slots)
      (Records (ports := ports) (pad := pad)) where
  read v old reads bits :=
    let z := incidentArguments L N hn nl slots t v bits
    ∑ h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v,
      let oldBits := addressedHalves v reads h
      old (original L hn nl slots v) (originalArguments L N hn nl slots v oldBits) *
        addressedMap t v reads oldBits z
  correct v bits := (termEvaluation L N hn nl slots t).correct v bits

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
