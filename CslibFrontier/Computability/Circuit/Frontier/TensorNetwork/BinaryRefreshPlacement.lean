/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRouting

/-!
# Composing vertex placements and renumbering refreshed ports
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

namespace VertexPlacement

open Finset

/-- A uniform placement multiplies the size of each fiber of the following map.
The following map need not itself have uniform fibers. -/
theorem card_comp_fiber {X Y Z : Type} [Finite X] [Finite Y] {f : X → Y}
    {a : ℕ} (hf : ∀ y, Nat.card {x // f x = y} = a) (g : Y → Z) (z : Z) :
    Nat.card {x // (g ∘ f) x = z} = a * Nat.card {y // g y = z} := by
  classical
  let := Fintype.ofFinite {y // g y = z}
  rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype f (q := fun y => g y = z)
    (p := fun x => (g ∘ f) x = z) fun _ => Iff.rfl), Nat.card_sigma]
  simp only [hf, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Composing two uniform vertex placements multiplies their exact multiplicities. -/
theorem card_comp {X Y Z : Type} [Finite X] [Finite Y] {f : X → Y} {g : Y → Z}
    {a b : ℕ} (hf : ∀ y, Nat.card {x // f x = y} = a)
    (hg : ∀ z, Nat.card {y // g y = z} = b) (z : Z) :
    Nat.card {x // (g ∘ f) x = z} = a * b := by
  rw [card_comp_fiber hf, hg]

/-- An equivalence places exactly one original tensor at each target position. -/
theorem card_equiv {X Y : Type} (e : X ≃ Y) (v : Y) : Nat.card {u // e u = v} = 1 := by
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨e.symm v, e.apply_symm_apply v⟩,
    fun u => Subtype.ext (e.eq_symm_apply.mpr u.property)⟩

end VertexPlacement

namespace RefreshNumbering

open PortRefresh RotationMap

/-- Refresh keeps each old tensor at its physical port and only changes its numbering. -/
def vertices {n p r d₀ pad : ℕ} {D : Type} (A : Level n (2 ^ p) (p + r))
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) :
    Fin n × BitString (p + r) ≃ Fin (n * 2 ^ p) × BitString r :=
  (input A).nodes.trans (output A ports hn nl slots).nodes

end RefreshNumbering

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
