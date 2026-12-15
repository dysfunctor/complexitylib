/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPlacedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkOldWireKernel

/-!
# Expanding the old wire tensor on the physical shrinking graph

The balanced AB pieces and the oriented CD half-wires refer to the same original
arcs as the placement. Each complete list of motif terms chooses its cheaper layout
before the sum over physical slots. The vertex factors read only incident strings.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry.BundleOrder

open SixPartyLayout PortRefresh Finset

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)

/-- The bundle and balanced-piece numbering lists each physical CD occurrence exactly once. -/
def motifOrder : Bundle X T L d × Fin (3 * quarter d) ≃ G.Motif :=
  (Equiv.sigmaEquivProd _ _).symm.trans
    ((Equiv.sigmaCongrRight O.motif).trans (Equiv.sigmaFiberEquiv G.assignedBundle))

variable (w : Dart X T L d → ℕ)

/-- Demand dimensions for an occurrence identified by its actual old CD arc. -/
def demandAt (m : G.Motif) : Demand → ℕ :=
  let bi := O.motifOrder.symm m
  O.demandWidths w bi.1 bi.2

/-- Both demand strings at all six parties of the actual motif. -/
def fieldsAt (hd : 0 < d) (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z))) (m : G.Motif) :
    TargetFields (O.demandAt w m) :=
  let bi := O.motifOrder.symm m
  O.exterior w hd src dst bi.1 bi.2

variable [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    {R : Type*} [CommSemiring R]

omit [DecidableEq X] [DecidableEq T] [DecidableEq L] in
/-- All physical CD identifiers recover the old wire tensor in their actual placement order. -/
theorem demand_kernel_at (hd : 0 < d) (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z))) :
    (∏ m, demandKernel (R := R) (O.demandAt w m) (O.fieldsAt w hd src dst m)) =
      ∏ e, tie (src e) (G.move.symm_apply_apply e ▸ dst (G.move e)) := by
  classical
  let factor (bi : Bundle X T L d × Fin (3 * quarter d)) :=
    demandKernel (R := R) (O.demandWidths w bi.1 bi.2) (O.exterior w hd src dst bi.1 bi.2)
  change (∏ m, factor (O.motifOrder.symm m)) = _
  rw [O.motifOrder.symm.prod_comp factor, Fintype.prod_prod_type]
  exact O.demand_kernel w hd src dst

open scoped Classical in
/-- Expand a list of one-motif identities into the physical contraction of the
regularized graph, using the energy-minimizing common layout for each joint term. -/
theorem expand_wires (hd : 0 < d) (out : ℕ) (next : Equiv.Perm T)
    (positive : ∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d out e)
    (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z)))
    (I : G.Motif → Type) [∀ m, Fintype (I m)] (width : (m : G.Motif) → I m → Supply → ℕ)
    (F : (m : G.Motif) → (k : I m) → (p : Party) → SourceFields (width m k) p → R)
    (oneMotif : ∀ m, demandKernel (O.demandAt w m) (O.fieldsAt w hd src dst m) =
      ∑ k, contract (width m k) (F m k)) :
    (∏ e, tie (R := R) (src e) (G.move.symm_apply_apply e ▸ dst (G.move e))) =
      ∑ k : (m : G.Motif) → I m,
        let widths m := width m (k m)
        let first := cheaperLayout widths
        let h : ∀ e : Shared first, 0 < keptCount d out first e := fun e => by
          simpa [keptCount, e.property] using positive e.val
        ∑ bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth widths a),
          ∏ v, G.localTable widths h next (fun m => F m (k m)) v (fun a => bits a.val) := by
  classical
  rw [← O.demand_kernel_at w hd src dst]
  simp_rw [oneMotif]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun k _ => G.contract_localTable _ _ _ _

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry.BundleOrder
