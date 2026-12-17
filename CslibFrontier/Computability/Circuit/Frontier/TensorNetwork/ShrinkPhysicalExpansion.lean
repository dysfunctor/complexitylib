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

A shrinking step replaces each old wire by physical slots of the regularized graph.
The bundle order lists every non-thick–thick old arc (a *motif*) once, as a numbered
CD piece of its assigned bundle, and pairs it with a balanced AB piece. Reading that
numbering backwards attaches to each motif its own six-party demand widths and exterior
fields, so the product of the old wire ties becomes a product of one demand kernel per
motif. If each demand kernel is given as a sum of six-party contractions, expanding the
product chooses one term per motif. Each joint choice then uses its cheaper common
layout and contracts as a network of local vertex tables on the padded physical slots.

## Main definitions

* `BundleOrder.motifOrder`: the numbering of all motifs by bundle and balanced piece.
* `BundleOrder.demandAt`: the six-party demand widths of a motif.
* `BundleOrder.fieldsAt`: the exterior demand fields of a motif.

## Main results

* `BundleOrder.demand_kernel_at`: the product of the motif demand kernels is the old
  wire tensor.
* `BundleOrder.expand_wires`: the old wire tensor is a sum over joint motif terms of
  physical contractions on the padded slots of the cheaper layout.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry.BundleOrder

open SixPartyLayout PortRefresh Finset

variable {X T L : Type*} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)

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
def fieldsAt (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z))) (m : G.Motif) :
    TargetFields (O.demandAt w m) :=
  let bi := O.motifOrder.symm m
  O.exterior w src dst bi.1 bi.2

variable [Fintype X] [Fintype T] [Fintype L]

/-- The product of the demand kernels of all motifs is the old wire tensor. -/
theorem demand_kernel_at {R : Type*} [CommMonoidWithZero R]
    (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z))) :
    (∏ m, demandKernel (R := R) (O.demandAt w m) (O.fieldsAt w src dst m)) =
      ∏ e, tie (src e) (G.move.symm_apply_apply e ▸ dst (G.move e)) := by
  let factor (bi : Bundle X T L d × Fin (3 * quarter d)) :=
    demandKernel (R := R) (O.demandWidths w bi.1 bi.2) (O.exterior w src dst bi.1 bi.2)
  change (∏ m, factor (O.motifOrder.symm m)) = _
  rw [O.motifOrder.symm.prod_comp factor, Fintype.prod_prod_type]
  exact O.demand_kernel w src dst

variable [DecidableEq X] [DecidableEq T] [DecidableEq L] {R : Type*} [CommSemiring R]

open scoped Classical in
/-- If every motif's demand kernel is a sum of six-party contractions, the old wire tensor
is the sum over joint term choices of the network of local tables on the padded slots of
that choice's cheaper layout. -/
theorem expand_wires (out : ℕ) (next : Equiv.Perm T)
    (positive : ∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d out e)
    (src : (e : Dart X T L d) → BitString (w e))
    (dst : (z : Dart X T L d) → BitString (w (G.move.symm z)))
    (I : G.Motif → Type*) [∀ m, Fintype (I m)] (width : (m : G.Motif) → I m → Supply → ℕ)
    (F : (m : G.Motif) → (k : I m) → (p : Party) → SourceFields (width m k) p → R)
    (oneMotif : ∀ m, demandKernel (O.demandAt w m) (O.fieldsAt w src dst m) =
      ∑ k, contract (width m k) (F m k)) :
    (∏ e, tie (R := R) (src e) (G.move.symm_apply_apply e ▸ dst (G.move e))) =
      ∑ k : (m : G.Motif) → I m,
        let widths m := width m (k m)
        let first := cheaperLayout widths
        let h : ∀ e : Shared first, 0 < keptCount d out first e := fun e => by
          simpa [keptCount, e.property] using positive e.val
        ∑ bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth widths a),
          ∏ v, G.localTable widths h next (fun m => F m (k m)) v (fun a => bits a.val) := by
  rw [← O.demand_kernel_at w src dst]
  simp_rw [oneMotif]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun k _ => G.contract_localTable _ _ _ _

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry.BundleOrder
