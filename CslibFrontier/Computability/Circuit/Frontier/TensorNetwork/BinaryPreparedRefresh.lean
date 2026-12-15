/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryAddressedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction

/-!
# Prepare the records of a fixed physical refresh choice

The selected hidden argument consists of the two lists of independent old
half-fields. Its records hold the actual old, restored, bundle, tie, and
expander words. These determine the installed grouped map value.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Finset PartyTensor PortRefresh RotationMap

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

/-- Prepare every field addressed at a restored port from its literal inputs. -/
noncomputable def prepareWord
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
    (bits : (e : Arc (n * 2 ^ p) d₀ r) →
      BitString ((termNetwork L N hn nl slots term).width e)) :
    Records (ports := ports) (pad := pad) v → Option PreparedWord :=
  let z := incidentArguments L N hn nl slots term v bits
  let physical := (output L ports hn nl slots).nodes.symm v
  let network := L.refresh ports hn nl slots
  fun key => match key with
  | .localMap => none
  | .bundle side => if side = 0 then some ⟨_, z.out⟩ else some ⟨_, z.inc⟩
  | .half side slot => if side = 0 then some ⟨_, h.1 slot⟩ else some ⟨_, h.2 slot⟩
  | .restored side slot =>
    if side = 0 then some ⟨_, bits ((v.1, slots slot), v.2)⟩
    else some ⟨_, bits (network.route.symm ((v.1, slots slot), v.2))⟩
  | .tie e j =>
    some ⟨_, (plan L N).localEnds physical h z.out z.inc e j⟩
  | .arc e => some ⟨_, z.internal e⟩

/-- Fix the hidden old half-wires and prepare the actual grouped refresh term. -/
noncomputable def preparedTerm :
    PreparedContraction N (termNetwork L N hn nl slots term) (vertices L ports hn nl slots)
      (Records (ports := ports) (pad := pad)) where
  Hidden v := HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v
  hiddenFinite _ := inferInstance
  Map _ := Unit
  mapFinite _ := inferInstance
  mapAddress _ _ := .localMap
  oldAssignment v h _ _ := originalArguments L N hn nl slots v h
  mapValue v h bits _ := term.mapFactor _ h (incidentArguments L N hn nl slots term v bits)
  mapParameters v _ := term.parameters ((output L ports hn nl slots).nodes.symm v)
  selectParameters v h bits _ :=
    let physical := (output L ports hn nl slots).nodes.symm v
    let a := incidentArguments L N hn nl slots term v bits
    term.select physical ((plan L N).localEnds physical h a.out a.inc) a.internal
  mapValue_eq _ _ _ _ := term.entry_eq _ _ _
  prepare v := prepareWord term v
  correct v bits := by
    classical
    let : Fintype {u // vertices L ports hn nl slots u = v} := Fintype.ofFinite _
    let own := original L hn nl slots v
    let e : Unit ≃ {u // vertices L ports hn nl slots u = v} :=
      ⟨fun _ => own, fun _ => (), fun _ => rfl, fun u => Subtype.ext
        ((vertices L ports hn nl slots).injective (own.property.trans u.property.symm))⟩
    have value := (termEvaluation L N hn nl slots term).correct v bits
    unfold termEvaluation BundlePlan.PortTerm.evaluateWith at value
    refine value.symm.trans (sum_congr (by ext h; simp only [mem_univ]) fun h _ => ?_)
    apply congrArg₂ (· * ·)
    · have same := Fintype.prod_equiv e
        (fun _ => N.tensor own.val (originalArguments L N hn nl slots v h))
        (fun u => N.tensor u.val (originalArguments L N hn nl slots v h)) (fun _ => rfl)
      simpa only [Fintype.prod_unique] using same
    · let : Fintype Unit := Fintype.ofFinite _
      exact (Fintype.prod_unique (fun _ : Unit =>
        term.mapFactor _ h (incidentArguments L N hn nl slots term v bits))).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
