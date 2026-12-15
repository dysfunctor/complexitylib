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

/-- Refresh uses its immediate typed addresses and a single old factor address. -/
abbrev EvaluationRecord :=
  ports.RefreshRecord pad (finProdFinEquiv.symm v.1).2 ⊕ Unit

/-- The entire old tensor lives at the original address in this refresh fiber. -/
def originalRecord : EvaluationRecord (ports := ports) (pad := pad) v := .inr ()

/-- The grouped port map occupies the local map address. -/
def mapRecord : EvaluationRecord (ports := ports) (pad := pad) v := .inl .localMap

/-- One old outgoing or incoming half-field at the port. -/
def halfRecord (side : Fin 2) (slot : Fin (2 ^ p)) :
    EvaluationRecord (ports := ports) (pad := pad) v := .inl (.half side slot)

/-- Independent half-wires of the original tensor at the physical port. -/
abbrev HiddenArguments :=
  (plan L N).Half ((output L ports hn nl slots).nodes.symm v)

/-- Arguments from the numbered shared words at the same selected port. -/
abbrev IncidentArguments :=
  BundlePlan.PortArguments t ((output L ports hn nl slots).nodes.symm v)

/-- Read an assigned old half-field through its typed address. -/
def readHidden (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v) :
    EvaluationRecord (ports := ports) (pad := pad) v → Option ((w : ℕ) × BitString w)
  | .inl (.half side slot) =>
    if side = 0 then some ⟨_, h.1 slot⟩ else some ⟨_, h.2 slot⟩
  | _ => none

omit [Field K] [Fintype D] [DecidableEq D] in
/-- The outgoing and incoming half-field addresses return their exact assigned values. -/
theorem readHidden_halfRecord
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
    (side : Fin 2) (slot : Fin (2 ^ p)) :
    readHidden v h (halfRecord (ports := ports) (pad := pad) v side slot) =
      if side = 0 then some ⟨_, h.1 slot⟩ else some ⟨_, h.2 slot⟩ := rfl

/-- Read a scalar occurrence using the numbered refresh owner or the installed grouped map. -/
noncomputable def readScalar (z : IncidentArguments (hn := hn) (nl := nl) (slots := slots) t v)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v) :
    EvaluationRecord (ports := ports) (pad := pad) v → Option K
  | .inr () => some (N.tensor (original L hn nl slots v).val
      (originalArguments L N hn nl slots v h))
  | .inl .localMap => some (t.mapFactor _ h z)
  | _ => none

omit [Fintype D] [DecidableEq D] in
/-- The original record reads the unique preceding numbered tensor. -/
theorem readScalar_originalRecord
    (z : IncidentArguments (hn := hn) (nl := nl) (slots := slots) t v)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v) :
    readScalar t v z h (originalRecord (ports := ports) (pad := pad) v) =
      some (N.tensor (original L hn nl slots v).val (originalArguments L N hn nl slots v h)) :=
  rfl

omit [Fintype D] [DecidableEq D] in
/-- The map record reads the actual grouped table on the dense ties and expander fields. -/
theorem readScalar_mapRecord
    (z : IncidentArguments (hn := hn) (nl := nl) (slots := slots) t v)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v) :
    readScalar t v z h (mapRecord (ports := ports) (pad := pad) v) = some (t.mapFactor _ h z) :=
  rfl

/-- Evaluate the selected numbered coefficient via old-factor and grouped-map reads. -/
noncomputable def readCoefficient
    (bits : (e : Arc (n * 2 ^ p) d₀ r) →
      BitString ((termNetwork L N hn nl slots t).width e)) : K :=
  let z := incidentArguments L N hn nl slots t v bits
  ∑ h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v,
    (readScalar t v z h (originalRecord (ports := ports) (pad := pad) v)).getD 0 *
      (readScalar t v z h (mapRecord (ports := ports) (pad := pad) v)).getD 0

omit [Fintype D] [DecidableEq D] in
/-- Both addressed factors are the exact coefficient factors of this selected term. -/
theorem tensor_eq_recordReads
    (bits : (e : Arc (n * 2 ^ p) d₀ r) →
      BitString ((termNetwork L N hn nl slots t).width e)) :
    (termNetwork L N hn nl slots t).tensor v bits =
      readCoefficient (hn := hn) (nl := nl) (slots := slots) t v bits := by
  exact ((termEvaluation L N hn nl slots t).correct v bits).symm.trans rfl

omit [Fintype D] [DecidableEq D] in
/-- Contract the selected restored network using its actual local addresses. -/
theorem value_eq_recordReads :
    (termNetwork L N hn nl slots t).value =
      ∑ bits : (e : Arc (n * 2 ^ p) d₀ r) →
        BitString ((termNetwork L N hn nl slots t).width e),
        ∏ u, readCoefficient (hn := hn) (nl := nl) (slots := slots) t u bits := by
  rw [WidthNetwork.value_eq_evaluate, WidthNetwork.evaluate]
  exact sum_congr rfl fun bits _ => prod_congr rfl fun u _ => tensor_eq_recordReads t u bits

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Compressor Finset PortRefresh RotationMap

/-- The exact numbered refresh expansion evaluated by its original-factor and
grouped-map addresses. The width and energy bounds refer to the same table terms. -/
theorem Level.refresh_record_expansion {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {n p r d₀ B s C : ℕ} {rate : ℚ}
    (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (hf : 1 + Fintype.card D ≤ d₀)
    (slots : Slot D (d₀ - (1 + Fintype.card D)) ≃ Fin d₀) (i₀ : D)
    (S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K)
    (expand : BundlePlan.RefreshExpands ports i₀ d₀ B s S rate C) :
    ∃ (m : ℕ) (term : Fin m → (RefreshNumbering.plan L N).PortTerm (G := ports) (K := K)),
      let M := fun i => RefreshNumbering.termNetwork L N hn nl slots (term i)
      N.value = (∑ i, ∑ bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((M i).width e),
        ∏ v, RefreshNumbering.readCoefficient (hn := hn) (nl := nl) (slots := slots)
          (term i) v bits) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width
        (BundlePlan.kernelFactor S))) ∧
      (∀ i, (M i).energy ≤ (d₀ + 2 * (rate : ℝ)) * N.energy +
        C * ((n : ℝ) * 2 ^ (p + r)) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e ≤
        (W + 1) * max (2 ^ p) (s + univ.sup (fun y => (S y).bound)) := by
  obtain ⟨m, child, value, kernel, energy, selected, width⟩ :=
    L.refresh_networks N ports hn nl hf slots i₀ S expand
  choose t same using selected
  have sameFamily : child = fun i => RefreshNumbering.termNetwork L N hn nl slots (t i) :=
    funext same
  subst child
  refine ⟨m, t, value.trans ?_, kernel, energy, width⟩
  exact sum_congr rfl fun i _ =>
    RefreshNumbering.value_eq_recordReads (hn := hn) (nl := nl) (slots := slots) (t i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
