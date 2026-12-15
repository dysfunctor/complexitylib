/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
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

/-- The physical degree-restoring step on a flat binary level. The additive energy
is charged at the square of the unchanged number of positions. Each child in the
exact contraction identity also has a uniform linear bound on its actual dart widths. -/
theorem Level.refresh_networks_raw_with_grid {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {n p r d₀ B s C : ℕ} {rate : ℚ}
    (L : Level n (2 ^ p) (p + r)) (nets : L.Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (hf : 1 + Fintype.card D ≤ d₀)
    (slots : Slot D (d₀ - (1 + Fintype.card D)) ≃ Fin d₀) (i₀ : D)
    (S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K)
    (expand : BundlePlan.RefreshExpands ports i₀ d₀ B s S rate C) :
    ∃ (m : ℕ) (child : Fin m → (L.refresh ports hn nl slots).Network K),
      ∃ idx : (RefreshNumbering.plan L nets).RawIndex S d₀ rate C (Fin m),
      nets.value = ∑ t, (child t).value ∧
      (∀ t, Nonempty (KernelWidthHistory nets.width (child t).width
        (BundlePlan.kernelFactor S))) ∧
      (∀ t, (child t).energy ≤ (d₀ + 2 * (rate : ℝ)) * nets.energy +
        C * ((n : ℝ) * 2 ^ (p + r)) ^ 2) ∧
      (∀ k, ∃ t : (RefreshNumbering.plan L nets).PortTerm (G := ports) (K := K),
        child k = RefreshNumbering.termNetwork L nets hn nl slots t ∧
          t.FollowsGrid i₀ S idx.direction ∧ ∃ data : t.IndexedPayload d₀ B s rate C,
            ∀ x e, ((data.indices x).val e).val = ((idx.rows k) x).val e) ∧
      (∀ W, (∀ e, nets.width e ≤ W) → ∀ t e, (child t).width e ≤
        (W + 1) * max (2 ^ p) (s + univ.sup (fun y => (S y).bound))) ∧
      0 < m := by
  classical
  let input := RefreshNumbering.input L
  let old := input.network nets
  let plan := RefreshNumbering.plan L nets
  let output := RefreshNumbering.output L ports hn nl slots
  obtain ⟨m, child, idx, eq, resources, energy, terms, width, positive⟩ :=
    plan.refresh_networks_raw_with_grid S i₀ expand (by omega) hf old rfl
  refine ⟨m, fun t => output.network (child t), idx, ?_, ?_, ?_, ?_, ?_, positive⟩
  · refine ((input.value nets).symm.trans eq).trans (sum_congr rfl fun k _ => ?_)
    exact (output.value (child k)).symm
  · intro t
    obtain ⟨fields⟩ := resources t
    refine ⟨fields.reindex input.edges output.edges.symm ?_ (fun _ => rfl)⟩
    intro e
    change nets.width (input.edges.symm (input.edges e)) = nets.width e
    rw [input.edges.symm_apply_apply]
  · intro t
    have card : (Fintype.card ((Fin n × BitString r) × Fin (2 ^ p)) : ℝ) =
        (n : ℝ) * 2 ^ (p + r) := by
      simp only [Fintype.card_prod, Fintype.card_fin, BitString.card, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, pow_add]
      ring
    calc
      _ = (child t).energy := output.energy (child t)
      _ ≤ (d₀ + 2 * (rate : ℝ)) * old.energy +
          C * (Fintype.card ((Fin n × BitString r) × Fin (2 ^ p)) : ℝ) ^ 2 := energy t
      _ = _ := by rw [show old.energy = nets.energy from input.energy nets, card]
  · intro k
    obtain ⟨t, eq, grid, data, reads⟩ := terms k
    exact ⟨t, congrArg output.network eq, grid, data, reads⟩
  · intro W hW t e
    exact width W (fun a => hW (input.edges.symm a)) t (output.edges.symm e)


/-- The physical degree-restoring step retains each admitted raw payload index. -/
theorem Level.refresh_networks_raw {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {n p r d₀ B s C : ℕ} {rate : ℚ}
    (L : Level n (2 ^ p) (p + r)) (nets : L.Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (hf : 1 + Fintype.card D ≤ d₀)
    (slots : Slot D (d₀ - (1 + Fintype.card D)) ≃ Fin d₀) (i₀ : D)
    (S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K)
    (expand : BundlePlan.RefreshExpands ports i₀ d₀ B s S rate C) :
    ∃ (m : ℕ) (child : Fin m → (L.refresh ports hn nl slots).Network K),
      ∃ idx : (RefreshNumbering.plan L nets).RawIndex S d₀ rate C (Fin m),
      nets.value = ∑ t, (child t).value ∧
      (∀ t, Nonempty (KernelWidthHistory nets.width (child t).width
        (BundlePlan.kernelFactor S))) ∧
      (∀ t, (child t).energy ≤ (d₀ + 2 * (rate : ℝ)) * nets.energy +
        C * ((n : ℝ) * 2 ^ (p + r)) ^ 2) ∧
      (∀ k, ∃ t : (RefreshNumbering.plan L nets).PortTerm (G := ports) (K := K),
        child k = RefreshNumbering.termNetwork L nets hn nl slots t ∧
          ∃ data : t.IndexedPayload d₀ B s rate C,
            ∀ x e, ((data.indices x).val e).val = ((idx.rows k) x).val e) ∧
      ∀ W, (∀ e, nets.width e ≤ W) → ∀ t e, (child t).width e ≤
        (W + 1) * max (2 ^ p) (s + univ.sup (fun y => (S y).bound)) := by
  obtain ⟨m, children, idx, value, widths, energy, terms, bounds, _⟩ :=
    L.refresh_networks_raw_with_grid nets ports hn nl hf slots i₀ S expand
  refine ⟨m, children, idx, value, widths, energy, ?_, bounds⟩
  intro k
  obtain ⟨term, child, _, data, payload⟩ := terms k
  exact ⟨term, child, data, payload⟩

/-- Physical refresh retaining an indexed payload at every selected term. -/
theorem Level.refresh_networks_indexed {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {n p r d₀ B s C : ℕ} {rate : ℚ}
    (L : Level n (2 ^ p) (p + r)) (nets : L.Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (hf : 1 + Fintype.card D ≤ d₀)
    (slots : Slot D (d₀ - (1 + Fintype.card D)) ≃ Fin d₀) (i₀ : D)
    (S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K)
    (expand : BundlePlan.RefreshExpands ports i₀ d₀ B s S rate C) :
    ∃ (m : ℕ) (child : Fin m → (L.refresh ports hn nl slots).Network K),
      nets.value = ∑ t, (child t).value ∧
      (∀ t, Nonempty (KernelWidthHistory nets.width (child t).width
        (BundlePlan.kernelFactor S))) ∧
      (∀ t, (child t).energy ≤ (d₀ + 2 * (rate : ℝ)) * nets.energy +
        C * ((n : ℝ) * 2 ^ (p + r)) ^ 2) ∧
      (∀ k, ∃ t : (RefreshNumbering.plan L nets).PortTerm (G := ports) (K := K),
        child k = RefreshNumbering.termNetwork L nets hn nl slots t ∧
          Nonempty (t.IndexedPayload d₀ B s rate C)) ∧
      ∀ W, (∀ e, nets.width e ≤ W) → ∀ t e, (child t).width e ≤
        (W + 1) * max (2 ^ p) (s + univ.sup (fun y => (S y).bound)) := by
  obtain ⟨m, child, _, value, kernels, energy, terms, bounds⟩ :=
    L.refresh_networks_raw nets ports hn nl hf slots i₀ S expand
  refine ⟨m, child, value, kernels, energy, ?_, bounds⟩
  intro k
  obtain ⟨t, eq, data, _⟩ := terms k
  exact ⟨t, eq, ⟨data⟩⟩

/-- Physical refresh with the original selected-term interface. -/
theorem Level.refresh_networks {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {n p r d₀ B s C : ℕ} {rate : ℚ}
    (L : Level n (2 ^ p) (p + r)) (nets : L.Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (hf : 1 + Fintype.card D ≤ d₀)
    (slots : Slot D (d₀ - (1 + Fintype.card D)) ≃ Fin d₀) (i₀ : D)
    (S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K)
    (expand : BundlePlan.RefreshExpands ports i₀ d₀ B s S rate C) :
    ∃ (m : ℕ) (child : Fin m → (L.refresh ports hn nl slots).Network K),
      nets.value = ∑ t, (child t).value ∧
      (∀ t, Nonempty (KernelWidthHistory nets.width (child t).width
        (BundlePlan.kernelFactor S))) ∧
      (∀ t, (child t).energy ≤ (d₀ + 2 * (rate : ℝ)) * nets.energy +
        C * ((n : ℝ) * 2 ^ (p + r)) ^ 2) ∧
      (∀ k, ∃ t : (RefreshNumbering.plan L nets).PortTerm (G := ports) (K := K),
        child k = RefreshNumbering.termNetwork L nets hn nl slots t) ∧
      ∀ W, (∀ e, nets.width e ≤ W) → ∀ t e, (child t).width e ≤
        (W + 1) * max (2 ^ p) (s + univ.sup (fun y => (S y).bound)) := by
  obtain ⟨m, child, eq, kernel, energy, terms, width⟩ :=
    L.refresh_networks_indexed nets ports hn nl hf slots i₀ S expand
  refine ⟨m, child, eq, kernel, energy, ?_, width⟩
  intro k
  obtain ⟨term, same, _⟩ := terms k
  exact ⟨term, same⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
