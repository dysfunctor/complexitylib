/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockDegrees
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkHistory

/-!
# A fixed binary block with its actual tables and energy constants

The chosen coefficient field supports every shrinking node and the terminal port
refresh. The list of degree exponents returns to its own starting degree.
The leading physical multipliers compose to at most one quarter on this list.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout RotationMap PortRefresh PartyTensor

/-- A public collection of tables, slot numbering and constants shared by all inputs,
suffix lengths, histories and iterations of a block. -/
structure BlockTables (K D : Type) [Fintype D] where
  /-- Exponents of the degrees entering successive shrinking stages. -/
  degrees : List ℕ
  /-- Number of port bits at the final stage. -/
  port : ℕ
  /-- Port expander. -/
  graph : RotationMap (Fin (2 ^ port)) D
  /-- Distinguished expander slot for selector agreement. -/
  slot₀ : D
  /-- Number the one external slot, the expander slots and the cyclic padding. -/
  slots : Slot D (2 ^ degrees.headD port - (1 + Fintype.card D)) ≃ Fin (2 ^ degrees.headD port)
  /-- The physical shrinking tables. -/
  grid : ShrinkGrid K
  /-- Port demand resolution. -/
  resolution : ℕ
  /-- Port base-copy power and selector width. -/
  power : ℕ
  /-- The physical port table at each direction. -/
  table : (z : RefreshTie (Fin (2 ^ port)) → Fin (resolution + 1)) →
    RefreshTable graph (fun a => power * (z a).val) K
  /-- Shrinking energy multiplier. -/
  shrinkRate : ℝ
  /-- Per-step shrinking additive charge. -/
  shrinkCharge : ℝ
  /-- Rational admission rate for the fixed port menu. -/
  portRate : ℚ
  /-- Per-block port additive charge. -/
  portCharge : ℕ

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (B : BlockTables K D)

/-- Energy multiplier in the physical port estimate. -/
def refreshFactor : ℝ := (2 ^ B.degrees.headD B.port : ℕ) + 2 * (B.portRate : ℝ)

/-- The physical hypotheses for iterating this single block on any input. -/
structure Valid : Prop where
  /-- At least two port indices are available for the cyclic padding. -/
  portOrder : 2 ≤ 2 ^ B.port
  /-- The restored degree accommodates the external and expander slots. -/
  slotsFit : 1 + Fintype.card D ≤ 2 ^ B.degrees.headD B.port
  /-- Distinct endpoints on the expander. -/
  loopless : ∀ j i, B.graph.neighbor j i ≠ j
  /-- Strictly more than two old positions per new position. -/
  positions : 2 < divisor B.degrees
  /-- Shrinking does not reverse energy inequalities. -/
  shrinkNonneg : 0 ≤ B.shrinkRate
  /-- The strict shrinking factor. -/
  shrinkLt : B.shrinkRate < 1
  /-- Additive shrinking charge is nonnegative. -/
  chargeNonneg : 0 ≤ B.shrinkCharge
  /-- Nonnegative multiplier for the last refresh. -/
  refreshNonneg : 0 ≤ B.refreshFactor
  /-- Uniform leading coefficient for this block. -/
  quarter : B.refreshFactor * B.shrinkRate ^ B.degrees.length ≤ 1 / 4
  /-- Actual physical energy estimates for this list of degrees. -/
  admissible : AdmissibleDegrees B.grid B.shrinkRate B.shrinkCharge B.port B.degrees
  /-- All six-party expansions use the same grid in the coefficient field. -/
  shrinking : B.grid.ExpandsAll
  /-- The physical port expansions use the same tables for all incoming widths. -/
  refresh : BundlePlan.RefreshExpands B.graph B.slot₀ (2 ^ B.degrees.headD B.port)
    B.resolution B.power B.table B.portRate B.portCharge

/-- A valid block shrinks at least once before it refreshes. -/
theorem Valid.degrees_ne_nil {B : BlockTables K D} (v : B.Valid) : B.degrees ≠ [] := by
  intro empty
  have h := v.positions
  simp [empty, divisor] at h

/-- Positive divisors and selector capacities of the chosen physical tables. -/
structure Encoding : Prop where
  gridResolution : 0 < B.grid.resolution
  gridPower : 0 < B.grid.power
  resolution : 0 < B.resolution
  power : 0 < B.power
  shrinkingSelectors : ∀ z, (B.grid.shape z).count ≤ 2 ^ B.grid.power
  refreshSelectors : ∀ z, (B.table z).count ≤ 2 ^ B.power
  refreshTables : ∀ z, (B.table z).Represents

/-- Ports supply a fixed block over one coefficient field.
The rational port rate from that field controls its leading coefficient. -/
theorem exists_encoded {𝕜 : Type} [Field 𝕜] (𝒯 : TableFields 𝕜)
    (h : HasPorts 𝕜) :
    ∃ (e : ℕ) (_ : 0 < e) (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (B : BlockTables (𝒯.carrier e) D), B.Valid ∧ B.Encoding := by
  classical
  obtain ⟨S, D, _, _, i₀, s, f, γ, H, ρ, C, gridRes, gridPow, counts, _, _, hf,
    hγ, hρ, hr, quarter, div, hC, degrees, G, _, loopless, joint, routes⟩ :=
    exists_binary_block_degrees 𝒯 h
  obtain ⟨R, p, e, table, a, rate, A, res, pow, he, hlo, hhi, _, expand, tables, refresh⟩ :=
    joint
  let js := (List.range s).map f
  have head : js.headD (f s) = f 0 := head_degree_list f s
  obtain ⟨slots, _⟩ := routes
  have slots' : Slot D (2 ^ js.headD (f s) - (1 + Fintype.card D)) ≃ Fin (2 ^ js.headD (f s)) :=
    head.symm ▸ slots
  let B : BlockTables (𝒯.carrier e) D :=
    ⟨js, f s, G, i₀, slots', S.withScalars a, R, p, table, ρ, C, rate, A⟩
  have coeff : B.refreshFactor = ((2 ^ f 0 : ℕ) : ℝ) + 2 * (rate : ℝ) := by
    change ((2 ^ js.headD (f s) : ℕ) : ℝ) + _ = _
    rw [head]
  have hrate : 0 ≤ (rate : ℝ) := (by positivity : 0 ≤ 2 * γ * (2 ^ f 0 : ℕ) / Fintype.card D).trans
    hlo.le
  have hport : 2 ≤ 2 ^ f s := by
    let j : Fin (2 ^ f s) := ⟨0, by positivity⟩
    by_contra! bad
    exact loopless j i₀ (Fin.ext (by have := (G.neighbor j i₀).isLt; dsimp [j]; omega))
  refine ⟨e, he, D, ‹Fintype D›, ‹DecidableEq D›, B, ?_,
    gridRes, gridPow, res, pow, counts, fun z => (tables z).1, fun z => (tables z).2⟩
  refine ⟨hport, head ▸ hf, loopless,
    (divisor_degree_list f s).symm ▸ div, hρ.le, hr, hC, ?_, ?_, ?_, expand, ?_⟩
  · rw [coeff]; positivity
  · rw [coeff]
    change _ * ρ ^ ((List.range s).map f).length ≤ _
    rw [List.length_map, List.length_range]
    exact (mul_le_mul_of_nonneg_right (by linarith : ((2 ^ f 0 : ℕ) : ℝ) + 2 * (rate : ℝ) ≤
      (2 ^ f 0 : ℕ) + 2 * H) (pow_nonneg hρ.le s)).trans quarter
  · exact admissible_degree_list (S.withScalars a) ρ C f s degrees
  · change BundlePlan.RefreshExpands _ _ (2 ^ js.headD (f s)) _ _ _ _ _
    rwa [head]

/-- A binary block with all scalar entries in one finite extension. -/
theorem exists_binary_encoded {q : ℕ} [Fact q.Prime]
    (h : HasPorts (AlgebraicClosure (ZMod q))) :
    ∃ (e : ℕ) (_ : 0 < e) (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (B : BlockTables (GaloisField q e) D), B.Valid ∧ B.Encoding := by
  exact exists_encoded (TableFields.galois q) h

/-- A fixed finite-field block with the energy and expansion properties used for iteration. -/
theorem exists_binary {q : ℕ} [Fact q.Prime]
    (h : HasPorts (AlgebraicClosure (ZMod q))) :
    ∃ (e : ℕ) (_ : 0 < e) (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (B : BlockTables (GaloisField q e) D), B.Valid := by
  obtain ⟨e, he, D, finite, dec, B, valid, _⟩ := exists_binary_encoded h
  exact ⟨e, he, D, finite, dec, B, valid⟩

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
