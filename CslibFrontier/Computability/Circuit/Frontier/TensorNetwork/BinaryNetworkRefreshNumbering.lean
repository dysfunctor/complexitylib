/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPhysicalSlots

/-!
# Numbering the physical degree refresh

The block index contains the old base vertex and the suffix lane. An old dart
also records its outgoing slot and source port. The restored darts number the
three kinds of physical slots directly on the new level.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.PortRefresh

/-- The source block and physical source port of a split old dart. -/
abbrev oldSite {X J : Type} : (X × J) × J → X × J
  | ((x, _), j) => (x, j)

/-- The target block and physical arrival port of a split old dart. -/
abbrev oldTarget {X J : Type} (base : Equiv.Perm (X × J)) (arrival : X × J → Equiv.Perm J) :
    (X × J) × J → X × J
  | (e, j) => ((base e).1, arrival e j)

end Cslib.Circuits.Frontier.PortRefresh

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap BitString

variable {n p r d₀ pad : ℕ} {D : Type}

/-- Designate external bundles by the old base, suffix, and outgoing slot. -/
def bundleCoordinates : (Fin n × Fin (2 ^ p)) × BitString r ≃
    (Fin n × BitString r) × Fin (2 ^ p) where
  toFun := fun ((x, k), g) => ((x, g), k)
  invFun := fun ((x, g), k) => ((x, k), g)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable (L : Level n (2 ^ p) (p + r))

/-- A bundle follows the old base dart and the translation on its suffix. -/
def base : Equiv.Perm ((Fin n × BitString r) × Fin (2 ^ p)) :=
  bundleCoordinates.permCongr
    (Equiv.prodShear L.base fun a => Equiv.addRight (sndBits (L.shift a)))

/-- Each old port arrives by the translation on the consumed prefix. -/
def arrival : (Fin n × BitString r) × Fin (2 ^ p) → Equiv.Perm (Fin (2 ^ p))
  | ((x, _), k) => numberedTranslation (fstBits (L.shift (x, k)))

/-- Read the split old graph on which old individual wires are bundled. -/
def input : Numbering site (site ∘ L.route) oldSite (oldTarget (base L) (arrival L)) where
  nodes := ((Equiv.refl (Fin n)).prodCongr (portSplit p r)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans bundleCoordinates)
  edges := ((Equiv.refl _).prodCongr (portSplit p r)).trans {
    toFun := fun ((x, k), j, g) => (((x, g), k), j)
    invFun := fun (((x, g), k), j) => ((x, k), j, g)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  source_eq := fun _ => rfl
  target_eq := by
    rintro ⟨a, g⟩
    change ((_, _), _) = ((_, _), _)
    have same := portSplit_add g (L.shift a)
    exact Prod.ext (Prod.ext rfl (congrArg Prod.snd same).symm) (congrArg Prod.fst same).symm

/-- Number the physically restored graph, including every cyclic padding dart. -/
def output (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) :
    Numbering Prod.fst (Prod.fst ∘ PortRefresh.route (base L) ports (finRotate _) pad)
      site (site ∘ (L.refresh ports hn nl slots).route) where
  nodes := {
    toFun := fun ((x, g), j) => (finProdFinEquiv (x, j), g)
    invFun := fun (a, g) => let (x, j) := finProdFinEquiv.symm a; ((x, g), j)
    left_inv := by rintro ⟨⟨x, g⟩, j⟩; simp
    right_inv := by rintro ⟨a, g⟩; exact Prod.ext (finProdFinEquiv.apply_symm_apply a) rfl }
  edges := {
    toFun := fun (((x, g), j), a) => ((finProdFinEquiv (x, j), slots a), g)
    invFun := fun ((b, a), g) => let (x, j) := finProdFinEquiv.symm b; (((x, g), j), slots.symm a)
    left_inv := by rintro ⟨⟨⟨x, g⟩, j⟩, a⟩; simp
    right_inv := by
      rintro ⟨⟨b, a⟩, g⟩
      refine Prod.ext (Prod.ext (finProdFinEquiv.apply_symm_apply b) ?_) rfl
      exact slots.apply_symm_apply a }
  source_eq := fun _ => rfl
  target_eq := by
    rintro ⟨⟨⟨x, g⟩, j⟩, a⟩
    change site ((L.refresh ports hn nl slots).route
      (((finProdFinEquiv (x, j)), slots a), g)) = _
    rw [show (((finProdFinEquiv (x, j)), slots a), g) =
      ((finProdFinEquiv.prodCongr slots).prodCongr (Equiv.refl (BitString r))) (((x, j), a), g)
      from rfl, L.refresh_route]
    rcases a with _ | i | t
    · rfl
    · change (finProdFinEquiv (x, (ports.rot (j, i)).1), g + 0) =
        (finProdFinEquiv (x, (ports.rot (j, i)).1), g)
      rw [add_zero]
    · change (finProdFinEquiv (x, finRotate _ j), g + 0) =
        (finProdFinEquiv (x, finRotate _ j), g)
      rw [add_zero]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
