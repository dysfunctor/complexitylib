/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLaneNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkSeparateSites
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Encodable.Pi

/-!
# The loop-free base of the next shrinking level

Number identifiers using only the supply code, old dart, subdivision, and padding
coordinates. The packed-base separation extends from actual slots to the numbered
base permutation. A cyclic increment on the tag provides a loop-free padding shift.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type} {d : ℕ} (G : Geometry X T L d)

/-- A computable order on unweighted identifiers, using the public enumeration
of the eight supply edges and the encodings of the three vertex coordinates. -/
@[instance_reducible] def identifierOrder [Encodable X] [Encodable T] [Encodable L]
    (supply : Fin 8 ≃ Supply) (first : Bool) (out : ℕ) : LinearOrder (G.PaddedSlot first out) :=
  letI := Encodable.ofEquiv (Fin 8) supply.symm
  LinearOrder.lift' Encodable.encode Encodable.encode_injective

variable [AddGroup T] [AddCommGroup L] [Fintype X] [Fintype T] [Fintype L]
    [DecidableEq X] [DecidableEq T] [DecidableEq L]
    (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
    (first : Bool) {out : ℕ} [LinearOrder (G.PaddedSlot first out)] (next : Equiv.Perm T)

/-- Physical separation in the packed base and a fixed-point-free padding shift give
a loop-free numbered base, even if the physical lane displacement is nonzero. -/
theorem newBase_loopless (hn : ∀ j, next j ≠ j)
    (realSlots : ∀ a : G.PhysicalSlot first out,
      packedBase (G.slotEnd first true a) ≠ packedBase (G.slotEnd first false a))
    (b : (X × T) × Fin out) : (G.newBase commutes first next b).1 ≠ b.1 := by
  let src := G.relativeSlots (out := out) commutes first true next
  let s := baseCoordinates.symm (b, (0 : L))
  let a := src.symm s
  have hs : packedBase (G.paddedEnd next first true a) = b.1 :=
    congrArg (fun p : Position X T L × Fin out => packedBase p.1) (src.apply_symm_apply s)
  have ht : (G.newBase commutes first next b).1 =
      packedBase (G.paddedEnd next first false a) := rfl
  have sep : ∀ k : G.PaddedSlot first out, packedBase (G.paddedEnd next first true k) ≠
      packedBase (G.paddedEnd next first false k) := by
    rintro (k | ⟨⟨x, j, g⟩, i⟩)
    · exact realSlots k
    · exact fun h => hn j (congrArg Prod.snd h.symm)
  exact fun h => sep a (hs.trans (h.symm.trans ht))

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- Numbered cyclic tag shift. The numbering can use the actual binary word order. -/
def cyclicTag {T : Type} {n : ℕ} (tags : T ≃ Fin n) : Equiv.Perm T :=
  tags.trans ((finRotate n).trans tags.symm)

/-- At least two tags suffice for the cyclic padding to have no fixed point. -/
theorem cyclicTag_ne {T : Type} {n : ℕ} (hn : 2 ≤ n) (tags : T ≃ Fin n) (j : T) :
    cyclicTag tags j ≠ j := by
  intro h
  have : NeZero n := ⟨by omega⟩
  have he : finRotate n (tags j) = tags j := by simpa [cyclicTag] using congrArg tags h
  rw [finRotate_apply, add_eq_left] at he
  have hv := congrArg Fin.val he
  rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at hv
  contradiction

/-- Number the binary tag vector by its public bit string. -/
def tagNumbers (k : ℕ) : (Fin k → ZMod 2) ≃ Fin (2 ^ k) :=
  (Equiv.piCongrRight (fun _ => (show ZMod 2 ≃ Bool from finTwoEquiv))).trans
    (BitString.equivFin k)

open Geometry SixPartyLayout in
/-- Both numbered next bases use the same preassigned tag dimension. -/
theorem exists_numbered_step_at {n d k : ℕ} (hd : 0 < d) (L : Type) [AddCommGroup L] [Fintype L]
    [DecidableEq L] [Encodable L] (supply : Fin 8 ≃ Supply) (base : Equiv.Perm (Fin n × Fin d))
    (hk : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k)
    (loopless : ∀ a, (base a).1 ≠ a.1) :
    ∃ (color : Fin n → Fin (2 * d + 1)) (proper : ∀ a, color (base a).1 ≠ color a.1),
      ∀ shift : Fin n × Fin d → Fin k → ZMod 2, ∃ offset : Fin n → Fin k → ZMod 2,
        ∀ mask slots (rest : Fin n × Fin d → L) first out,
          let G := translatedGeometry base color proper shift offset mask slots
            (fun a => Equiv.addRight (rest a))
          let commute : ∀ a g t, G.rest a (g + t) = G.rest a g + t := fun a g t =>
            add_right_comm g t (rest a)
          letI := Encodable.ofEquiv _ (tagNumbers k)
          letI := G.identifierOrder supply first out
          let next := cyclicTag (tagNumbers k)
          ∃ (B : Equiv.Perm (((Fin n) × (Fin k → ZMod 2)) × Fin out)) (δ : _ → L),
            (∀ a, (B a).1 ≠ a.1) ∧ G.inBaseCoordinates commute first next =
              Equiv.prodShear B (fun b => Equiv.addRight (δ b)) := by
  obtain ⟨color, proper, offsets⟩ := exists_loopless_layouts_at L base hk loopless
  refine ⟨color, proper, fun shift => ?_⟩
  obtain ⟨offset, hreal⟩ := offsets shift
  refine ⟨offset, fun mask slots rest first out => ?_⟩
  let G := translatedGeometry base color proper shift offset mask slots
    (fun a => Equiv.addRight (rest a))
  let commute (a) (g t : L) : G.rest a (g + t) = G.rest a g + t := add_right_comm g t _
  let next := cyclicTag (tagNumbers k)
  let _ := Encodable.ofEquiv _ (tagNumbers k)
  let _ := G.identifierOrder supply first out
  have hsize : 2 ≤ 2 ^ k := by
    have hprod : 0 < 2 * d * ((d + 1) + (d + 1) ^ 2) := by positivity
    omega
  exact ⟨G.newBase commute first next, G.newShift commute first next,
    G.newBase_loopless commute first next (cyclicTag_ne hsize _) (hreal _ _ _ first out),
    G.inBaseCoordinates_eq commute first next⟩

open Geometry SixPartyLayout in
/-- From any loop-free numbered base, the offset scan constructs new loop-free numbered
base arcs and one additive displacement per arc in both layouts. The ordering is on
unweighted identifiers and the tag shift is cyclic. These data can be used as the
base and lane routing of the next shrinking level. -/
theorem exists_numbered_step {n d : ℕ} (hd : 0 < d) (L : Type) [AddCommGroup L] [Fintype L]
    [DecidableEq L] [Encodable L] (supply : Fin 8 ≃ Supply) (base : Equiv.Perm (Fin n × Fin d))
    (loopless : ∀ a, (base a).1 ≠ a.1) :
    ∃ (color : Fin n → Fin (2 * d + 1)) (proper : ∀ a, color (base a).1 ≠ color a.1)
      (k : ℕ), 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k ∧
      ∀ shift : Fin n × Fin d → Fin k → ZMod 2, ∃ offset : Fin n → Fin k → ZMod 2,
        ∀ mask slots (rest : Fin n × Fin d → L) first out,
          let G := translatedGeometry base color proper shift offset mask slots
            (fun a => Equiv.addRight (rest a))
          let commute : ∀ a g t, G.rest a (g + t) = G.rest a g + t := fun a g t =>
            add_right_comm g t (rest a)
          letI := Encodable.ofEquiv _ (tagNumbers k)
          letI := G.identifierOrder supply first out
          let next := cyclicTag (tagNumbers k)
          ∃ (B : Equiv.Perm (((Fin n) × (Fin k → ZMod 2)) × Fin out)) (δ : _ → L),
            (∀ a, (B a).1 ≠ a.1) ∧ G.inBaseCoordinates commute first next =
              Equiv.prodShear B (fun b => Equiv.addRight (δ b)) := by
  obtain ⟨color, proper, step⟩ := exists_numbered_step_at hd L supply base (tagBits_capacity d)
    loopless
  exact ⟨color, proper, tagBits d, tagBits_capacity d, step⟩

end Cslib.Circuits.Frontier.ShrinkPacking
