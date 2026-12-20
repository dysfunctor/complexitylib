/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.OwnedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkContraction

/-!
# Exact variable-width refresh on a numbered binary level

Split the incoming flat binary lane into its port and suffix, apply the specified
port tables to arbitrary whole vertex tensors, and number the physical output
slots on the restored level. The contraction identity and both resource estimates
hold for the same finite family of restored networks.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open PortRefresh RotationMap Finset Compressor

namespace RefreshNumbering

variable {K D : Type} {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r)) (N : L.Network K)

/-- The bundle widths read from exactly the numbered incoming network. -/
def plan : BundlePlan (Fin n × BitString r) (2 ^ p) :=
  ⟨base L, arrival L, fun e j => ((input L).network N).width (e, j)⟩

variable [Field K] [Fintype D] [DecidableEq D]
  {ports : RotationMap (Fin (2 ^ p)) D} (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (t : (plan L N).PortTerm (G := ports) (K := K))

/-- A physical selected refresh term, installed on the actual numbered output. -/
noncomputable def termNetwork : (L.refresh ports hn nl slots).Network K :=
  (output L ports hn nl slots).network (t.networkFrom ((input L).network N) rfl)

/-- The sole original vertex owned by a restored port, using both numberings. -/
def original (v : Fin (n * 2 ^ p) × BitString r) :
    {u // vertices L ports hn nl slots u = v} :=
  ⟨(vertices L ports hn nl slots).symm v, (vertices L ports hn nl slots).apply_symm_apply v⟩

/-- Read the bundles and internal arcs of the selected term from a numbered assignment. -/
def incidentArguments (v : Fin (n * 2 ^ p) × BitString r)
    (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots t).width e)) :
    BundlePlan.PortArguments t ((output L ports hn nl slots).nodes.symm v) :=
  t.arguments _ ((Equiv.piCongrLeft' _ (output L ports hn nl slots).edges).symm bits)

/-- Join the selected physical half-wires into the original numbered assignment. -/
noncomputable def originalArguments (v : Fin (n * 2 ^ p) × BitString r)
    (h : (plan L N).Half ((output L ports hn nl slots).nodes.symm v)) :
    (e : Arc n (2 ^ p) (p + r)) → BitString (N.width e) :=
  letI := Classical.decEq (Fin n × BitString r)
  (Equiv.piCongrLeft' _ (input L).edges).symm ((plan L N).oldAssignment _ h)

/-- The evaluator of the actual selected refresh term reads exactly one old vertex. -/
noncomputable def termEvaluation : OwnedEvaluation N (termNetwork L N hn nl slots t)
    (vertices L ports hn nl slots) where
  read v old bits := t.evaluateWith _ (incidentArguments L N hn nl slots t v bits)
    (fun h => old (original L hn nl slots v) (originalArguments L N hn nl slots v h))
  correct _ _ := rfl

end RefreshNumbering


end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
