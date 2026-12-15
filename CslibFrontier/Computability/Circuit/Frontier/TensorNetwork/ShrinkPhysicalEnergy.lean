/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalExpansion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkingRate

/-!
# Energy of the actual regularized shrinking graph

Sum the squared widths over all padded physical slots of the cheaper layout. Their
mass is the reciprocal of the actual new position count times the output degree.
Reindexing by physical motif identifiers recovers the strict shrinking estimate.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry.BundleOrder

open SixPartyLayout Finset

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)
    [Fintype X] [Fintype T] [Fintype L]

private theorem oldSquares_eq (w : Dart X T L d → ℕ) :
    oldSquares (fun b => w ∘ O.abArc b) (fun b => w ∘ O.cdArc b) = ∑ e, (w e : ℝ) ^ 2 := by
  classical
  have h := congrArg Multiplicative.toAdd
    (O.prod_arcs (fun e => Multiplicative.ofAdd ((w e : ℝ) ^ 2)))
  simpa only [toAdd_prod, toAdd_mul,
    toAdd_ofAdd, oldSquares, Function.comp_apply] using h

private theorem layout_reindex (width : G.Motif → Supply → ℕ) :
    cheaperLayout (width ∘ O.motifOrder) = cheaperLayout width := by
  classical
  have hr (first : Bool) : retainedCost first (width ∘ O.motifOrder) = retainedCost first width :=
    O.motifOrder.sum_comp (fun m => ∑ e, if firstGroup e = first then 0 else
      (width m e : ℚ) ^ 2 / supplyMass e)
  simp only [cheaperLayout, hr]

open scoped Classical in
private theorem physical_cost (width : G.Motif → Supply → ℕ) (hd : 0 < d) (out : ℕ)
    (ho : 0 < out) {p : ℝ} (hp : 0 < p) :
    let K := 2 ^ (2 * d + 1) * d
    let mass := p * K * d / out
    let first := cheaperLayout width
    (∑ a : G.PaddedSlot first out, (G.paddedWidth width a : ℝ) ^ 2 / mass) =
      survivingCost (width ∘ O.motifOrder) p mass := by
  classical
  dsimp only
  let K := 2 ^ (2 * d + 1) * d
  let mass := p * K * d / out
  let first := cheaperLayout width
  have hK : 0 < K := by dsimp [K]; positivity
  have floor_eq (e) : ⌊p * (supplyMass e : ℝ) / mass⌋₊ = slotCount K d out e :=
    (slotCount_eq hK hd ho hp e).symm
  let parts (w n : ℕ) := ∑ j : Fin n, (Fin.balancedBlockSize w n j : ℝ) ^ 2 / mass
  let cost (m : G.Motif) (e : Supply) := parts (width m e) (keptCount d out first e)
  have slots (m : G.Motif) (e : Supply) : cost m e =
      if firstGroup e = first then 0 else parts (width m e) (slotCount K d out e) := by
    by_cases h : firstGroup e = first
    · simp [cost, keptCount, h, show ∀ w, parts w 0 = 0 by simp [parts]]
    · simp [cost, keptCount, h, K]
  calc
    _ = ∑ e, ∑ m, cost m e := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type, paddedWidth, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
        zero_div, sum_const_zero, add_zero]
      rfl
    _ = ∑ bi, ∑ e, cost (O.motifOrder bi) e := by
      rw [sum_comm]
      exact (O.motifOrder.sum_comp (fun m => ∑ e, cost m e)).symm
    _ = survivingCost (width ∘ O.motifOrder) p mass := by
      unfold survivingCost
      dsimp only
      rw [O.layout_reindex]
      change _ = ∑ bi, ∑ e, if firstGroup e = first then 0 else
        parts (width (O.motifOrder bi) e) ⌊p * (supplyMass e : ℝ) / mass⌋₊
      simp only [slots, floor_eq]

omit [AddGroup T] in
/-- Consuming the color mask and lane slot divides the number of old positions
by their full packing ratio. -/
theorem card_oldPosition :
    Fintype.card (OldPosition X T L d) =
      Fintype.card (Position X T L) * (2 ^ (2 * d + 1) * d) := by
  simp only [OldPosition, Position, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  ring

open scoped Classical in
/-- The squared-width contraction for the actual padded graph at a given pair of degrees. -/
@[expose] def PhysicalBound (rate : ℚ) (A : ℕ) (ρ C : ℝ) (d j : ℕ) : Prop :=
  ∀ {X T L : Type} [AddGroup T] [Fintype X] [Fintype T] [Fintype L]
    {G : Geometry X T L d} (O : G.BundleOrder)
    (w : Dart X T L d → ℕ) (width : G.Motif → Supply → ℕ),
    (∀ m, admitsWidths rate A (O.demandAt w m) (width m)) →
    let P := Fintype.card (OldPosition X T L d)
    let positions := Fintype.card (Position X T L)
    let p : ℝ := 1 / ((P : ℝ) * d)
    let out : ℕ := 2 ^ j
    let mass : ℝ := 1 / ((positions : ℝ) * out)
    0 < P → (∑ a : G.PaddedSlot (cheaperLayout width) out,
      (G.paddedWidth width a : ℝ) ^ 2 / mass) ≤
        ρ * ((∑ e, (w e : ℝ) ^ 2) / p) + C * (P : ℝ) ^ 2

/-- A single upper bound on the additive charges serves all steps of a finite block. -/
theorem PhysicalBound.mono {rate : ℚ} {A d j : ℕ} {ρ C C' : ℝ}
    (h : PhysicalBound rate A ρ C d j) (hc : C ≤ C') : PhysicalBound rate A ρ C' d j := by
  intro X T L _ _ _ _ G O w width had
  dsimp only
  intro hp
  exact (h O w width had hp).trans (add_le_add_right (mul_le_mul_of_nonneg_right hc
    (sq_nonneg _)) _)

open scoped Classical in
/-- Every admitted list of widths on actual motifs contracts the squared-width energy
of the padded graph. The factor is uniform in both degrees, and the additive constant
is independent of geometry, position count, layout and widths. -/
theorem exists_physical_rate (rate : ℚ) (hr : 0 < rate) (hr' : rate < 2) (A : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ d : ℕ, 0 < d → ∃ k : ℕ, ∀ j ≥ k, ∃ C : ℝ, 0 ≤ C ∧
      PhysicalBound rate A ρ C d j := by
  classical
  obtain ⟨ρ, hρ, hρ', threshold⟩ := exists_strict_shrinking_rate rate hr hr' A
  refine ⟨ρ, hρ, hρ', fun d hd => ?_⟩
  let K := 2 ^ (2 * d + 1) * d
  have hK : 0 < K := by dsimp [K]; positivity
  have hq : 0 < 3 * quarter d := by
    have h4 : 2 ^ 2 ≤ 2 ^ (2 * d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.le_mul_of_pos_right (2 ^ (2 * d + 1)) hd
    unfold quarter
    omega
  obtain ⟨k, hk⟩ := threshold K d (quarter d) _ hK hd hq rfl
  refine ⟨k, fun j hj => ?_⟩
  obtain ⟨C, hC, bound⟩ := hk j hj
  refine ⟨C, hC, ?_⟩
  intro X T L _ _ _ _ G O w width admit
  dsimp only
  intro hP
  let P := Fintype.card (OldPosition X T L d)
  let sites := Fintype.card (Position X T L)
  let p : ℝ := 1 / ((P : ℝ) * d)
  have hpack : P = sites * K := card_oldPosition
  have hsites : 0 < sites := by
    change 0 < P at hP
    rw [hpack] at hP
    exact Nat.pos_of_mul_pos_right hP
  have hJ : Fintype.card (Bundle X T L d) ≤ P * d := by
    have hsites_le : sites ≤ P := hpack ▸ Nat.le_mul_of_pos_right sites hK
    calc
      Fintype.card (Bundle X T L d) = sites * d := by
        simp only [Bundle, sites, Fintype.card_prod, Fintype.card_fin]
        ring
      _ ≤ P * d := Nat.mul_le_mul_right _ hsites_le
  let thick (b) := w ∘ O.abArc b
  let thin (b) := w ∘ O.cdArc b
  have ha (bi : Bundle X T L d × Fin (3 * quarter d)) :
      admitsWidths rate A (pairWidth (thick bi.1) (thin bi.1) bi.2)
        ((width ∘ O.motifOrder) bi) := by
    simpa only [demandAt, Equiv.symm_apply_apply, BundleOrder.demandWidths, thick, thin,
      Function.comp_apply] using admit (O.motifOrder bi)
  have H := bound P hP _ hJ thick thin (width ∘ O.motifOrder) ha
  have hp : 0 < p := by dsimp only [p]; positivity
  have hm : p * K * d / (2 ^ j : ℕ) = 1 / ((sites : ℝ) * (2 ^ j : ℕ)) := by
    dsimp only [p]
    rw [hpack, Nat.cast_mul]
    field_simp
  rw [← hm, O.physical_cost width hd _ (by positivity) hp]
  rw [← O.oldSquares_eq w]
  exact H

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry.BundleOrder
