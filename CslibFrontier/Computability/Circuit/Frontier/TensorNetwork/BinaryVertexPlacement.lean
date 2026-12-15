/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRouting
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexPlacement

/-!
# Exact vertex placement on numbered compressor levels

The vertex map for one shrinking term uses its selected layout and both physical
numberings. Its fiber is the actual family of old tensor factors in a packed
coefficient. Refresh uses the two numberings of the same physical position, so
its vertex map is an equivalence.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry PortRefresh RotationMap

/-- A shrinking level consumes a mask, a slot and a tag before the given suffix. -/
abbrev shrinkBits (j r : ℕ) := (2 * 2 ^ j + 1) + (j + (tagBits (2 ^ j) + r))

/-- Read the three shrinking coordinates and the unchanged suffix of the input lane. -/
abbrev readShrinkLane (j r : ℕ) :=
  split (2 * 2 ^ j + 1) j (tagBits (2 ^ j)) r

/-- The graph and selected layout at a shrinking summand. Both oriented routes
identify the same physical geometry with the two numbered levels. -/
structure ShrinkVertexStep {n j r out : ℕ} (A : Level n (2 ^ j) (shrinkBits j r))
    (B : Level (n * 2 ^ tagBits (2 ^ j)) out r) where
  /-- The split geometry used to build the term's packed tensors. -/
  geometry : Geometry (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)
  /-- The chosen summand uses the level’s canonical base-order labels. -/
  canonical : geometry = A.shrinkGeometry
  /-- Moving the suffix commutes with the old translations. -/
  commute : ∀ a g t, geometry.rest a (g + t) = geometry.rest a g + t
  /-- The split input has exactly the original numbered route. -/
  inputRoute : ∀ a g, geometry.move (a, readShrinkLane j r g) =
    (A.base a, readShrinkLane j r (g + A.shift a))
  /-- The selected physical layout of this term. -/
  layout : Bool
  /-- The selected layout's outgoing slots use the numbered child route. -/
  outputRoute :
    let k := tagBits (2 ^ j)
    letI := geometry.compactIdentifierOrder supplyNumbers layout out (Nat.two_pow_pos j)
    let ids := ((packedNumbers n k).prodCongr (Equiv.refl (Fin out))).prodCongr
      (Equiv.refl (BitString r))
    ∀ dart, B.route (ids dart) =
      ids (geometry.inBaseCoordinates commute layout (cyclicTag (tagNumbers k))
        dart)

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Split a numbered input dart into the selected geometry's mask, slot, tag and suffix. -/
abbrev inputNumbering :
    Numbering site (site ∘ A.route) oldPosition (oldPosition ∘ step.geometry.move) :=
  BinaryLane.inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute

/-- Transporting a numbered dart through the input route follows the geometry's move. -/
theorem inputNumbering_route (a : Arc n (2 ^ j) (shrinkBits j r)) :
    step.inputNumbering.edges (A.route a) = step.geometry.move (step.inputNumbering.edges a) :=
  (step.inputRoute a.1 a.2).symm

/-- The actual numbering of the selected term's regularized oriented slots. -/
def outputNumbering :
    Numbering (step.geometry.paddedEnd (out := out)
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))) step.layout true)
      (step.geometry.paddedEnd (cyclicTag (tagNumbers (tagBits (2 ^ j)))) step.layout false)
      site (site ∘ B.route) := by
  let k := tagBits (2 ^ j)
  letI := step.geometry.compactIdentifierOrder supplyNumbers step.layout out (Nat.two_pow_pos j)
  refine GeometryNumbering.outputNumbering step.geometry step.commute step.layout
    (cyclicTag (tagNumbers k)) (packedNumbers n k) B ?_
  unfold GeometryNumbering.darts
  with_reducible exact step.outputRoute

/-- Move the whole old numbered tensor to its new numbered position. -/
def place (v : Fin n × BitString (shrinkBits j r)) :
    Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r :=
  step.outputNumbering.nodes (step.geometry.relocate step.layout (step.inputNumbering.nodes v))

/-- The fiber of a packed vertex consists of the old positions used in its
`Geometry.packedTensor` coefficient. The equivalence is the input vertex numbering. -/
def fiberEquiv (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    {u // step.place u = v} ≃
      {u // step.geometry.relocate step.layout u =
        (GeometryNumbering.positions (packedNumbers n (tagBits (2 ^ j)))).symm v} :=
  let packed := GeometryNumbering.positions (packedNumbers n (tagBits (2 ^ j)))
  Equiv.subtypeEquiv step.inputNumbering.nodes
    (fun _ => packed.eq_symm_apply.symm)

/-- Every outgoing label of the same old numbered tensor moves with that tensor. -/
theorem place_site (e : Arc n (2 ^ j) (shrinkBits j r)) :
    step.place (site e) = step.outputNumbering.nodes (step.geometry.place step.layout
      (step.inputNumbering.edges e)) := by
  unfold place
  rw [← step.inputNumbering.source_eq, relocate_oldPosition]

/-- Every new numbered tensor contains exactly the prescribed number of old tensors. -/
theorem card_fiber (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    Nat.card {u // step.place u = v} = 2 ^ (2 * 2 ^ j + 1) * 2 ^ j := by
  rw [Nat.card_congr (step.fiberEquiv v)]
  exact step.geometry.card_relocate step.layout _

end ShrinkVertexStep

namespace VertexPlacement

open Finset

private def compFiber {X Y Z : Type} (f : X → Y) (g : Y → Z) (z : Z) :
    {x // (g ∘ f) x = z} ≃ (Σ y : {y // g y = z}, {x // f x = y.val}) where
  toFun x := ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  invFun
    | ⟨y, x, hx⟩ => ⟨x, (congrArg g hx).trans y.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y, hy⟩, x, hx⟩
    dsimp only at hx
    subst y
    rfl

/-- Composing two uniform vertex placements multiplies their exact multiplicities. -/
theorem card_comp {X Y Z : Type} [Finite X] [Finite Y] {f : X → Y} {g : Y → Z}
    {a b : ℕ} (hf : ∀ y, Nat.card {x // f x = y} = a)
    (hg : ∀ z, Nat.card {y // g y = z} = b) (z : Z) :
    Nat.card {x // (g ∘ f) x = z} = a * b := by
  classical
  let := Fintype.ofFinite {y // g y = z}
  rw [Nat.card_congr (compFiber f g z), Nat.card_sigma]
  simp only [hf, sum_const, card_univ, Nat.nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    hg, Nat.mul_comm]

/-- An equivalence places exactly one original tensor at each target position. -/
theorem card_equiv {X Y : Type} (e : X ≃ Y) (v : Y) : Nat.card {u // e u = v} = 1 := by
  let fiber : {u // e u = v} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨e.symm v, e.apply_symm_apply v⟩
      left_inv := fun u => Subtype.ext (e.injective
        ((e.apply_symm_apply v).trans u.property.symm))
      right_inv := fun _ => rfl }
  simp [Nat.card_congr fiber, Nat.card_eq_fintype_card]

end VertexPlacement

namespace RefreshNumbering

/-- Refresh keeps each old tensor at its physical port and only changes its numbering. -/
def vertices {n p r d₀ pad : ℕ} {D : Type} (A : Level n (2 ^ p) (p + r))
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) :
    Fin n × BitString (p + r) ≃ Fin (n * 2 ^ p) × BitString r :=
  (input A).nodes.trans (output A ports hn nl slots).nodes

end RefreshNumbering

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
