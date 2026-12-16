/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftGeometry
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityHalo
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource

/-!
# The relative bundle order commutes with lane translation

The relative bundle order sorts the thick wires and the motifs of each bundle by their arc
numbers relative to the source lane of the bundle. Translating a bundle and its wires by the same
remaining lane preserves these numbers. The induced map on positions in the sorted order is
strictly increasing, so it fixes every position in the finite list. Thus every quantity of a
motif read through the order (its bundle position, its thick wires, its demand darts, its demand
and its thick AB widths) translates with the motif.

## Main results

* `ShrinkVertexStep.relativeHeavy_laneShift`, `ShrinkVertexStep.relativeMotif_laneShift`: the
  relative bundle order commutes with translation.
* `ShrinkVertexStep.motifOrder_laneShift`: the bundle position of a translated motif.
* `ShrinkVertexStep.demandAt_laneShift`, `ShrinkVertexStep.abWidths_laneShift`: the demand and the
  thick AB widths of a translated motif, from the translated widths.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r : ℕ}
  (G : Geometry (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))
  (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t) (t : BitString r)

theorem bundleLane_laneShift
    (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    bundleLane (shiftBundle t b) = bundleLane b + t := by
  obtain ⟨a, k, g⟩ := b
  rfl

/-- Translating back by `t` undoes the relative arc number of a translated bundle lane. -/
theorem relativeArcNumber_neg (lane : BitString r)
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    relativeArcNumber n j r lane (shiftDart (-t) e) = relativeArcNumber n j r (lane + t) e := by
  have := relativeArcNumber_shift (lane + t) (-t) e
  rwa [add_neg_cancel_right] at this

/-- Translating one class of wires preserves the sorted positions. The induced map
of finite indices is strictly increasing, so it fixes every index. -/
private theorem relativeOrder_laneShift {α : Type}
    (assign : α → Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))
    (arc : α → Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))
    {s : ℕ} (order : ∀ b, Fin s ≃ {a // assign a = b})
    (sorted : ∀ b, StrictMono fun i =>
      relativeArcNumber n j r (bundleLane b) (arc (order b i).val))
    (shift : α → α) (dart : ∀ a, arc (shift a) = shiftDart t (arc a))
    (bundle : ∀ a, assign (shift a) = shiftBundle t (assign a))
    (b) (i : Fin s) : (order (shiftBundle t b) i).val = shift (order b i).val := by
  let translated (k : Fin s) : {a // assign a = shiftBundle t b} :=
    ⟨shift (order b k).val, by rw [bundle, (order b k).property]⟩
  have strict : StrictMono ((order (shiftBundle t b)).symm ∘ translated) := by
    intro k l h
    apply (sorted (shiftBundle t b)).lt_iff_lt.mp
    simp only [Function.comp_apply, Equiv.apply_symm_apply, translated, bundleLane_laneShift,
      dart, relativeArcNumber_shift]
    exact sorted b h
  have same : order (shiftBundle t b) i = translated i :=
    (order _).eq_symm_apply.mp strict.apply_eq.symm
  exact congrArg Subtype.val same

private theorem motifOrder_mk (O : G.BundleOrder)
    (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))
    (i : Fin (3 * quarter (2 ^ j))) : O.motifOrder (b, i) = (O.motif b i).val :=
  rfl

include commutes

/-- **The relative order of the thick wires commutes with translation.** -/
theorem relativeHeavy_laneShift
    (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))
    (i : Fin (quarter (2 ^ j))) :
    ((relativeBundleOrder G).heavy (shiftBundle t b) i).val =
      G.shiftHeavy commutes t ((relativeBundleOrder G).heavy b i).val :=
  relativeOrder_laneShift t G.heavyBundle Subtype.val (relativeBundleOrder G).heavy
    (relativeHeavy_strict G) (G.shiftHeavy commutes t) (fun _ => rfl)
    (G.heavyBundle_laneShift commutes t) b i

/-- **The relative order of the motifs commutes with translation.** -/
theorem relativeMotif_laneShift
    (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))
    (i : Fin (3 * quarter (2 ^ j))) :
    ((relativeBundleOrder G).motif (shiftBundle t b) i).val =
      G.shiftMotif t ((relativeBundleOrder G).motif b i).val :=
  relativeOrder_laneShift t G.assignedBundle Subtype.val (relativeBundleOrder G).motif
    (relativeMotif_strict G) (G.shiftMotif t) (fun _ => rfl)
    (G.assignedBundle_laneShift commutes t) b i

theorem abArc_laneShift
    (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))
    (i : Fin (quarter (2 ^ j))) :
    (relativeBundleOrder G).abArc (shiftBundle t b) i =
      shiftDart t ((relativeBundleOrder G).abArc b i) :=
  congrArg Subtype.val (relativeHeavy_laneShift G commutes t b i)

theorem cdArc_laneShift
    (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))
    (i : Fin (3 * quarter (2 ^ j))) :
    (relativeBundleOrder G).cdArc (shiftBundle t b) i =
      shiftDart t ((relativeBundleOrder G).cdArc b i) :=
  congrArg Subtype.val (relativeMotif_laneShift G commutes t b i)

/-- The bundle position of a translated motif: the translated bundle, at the same index. -/
theorem motifOrder_laneShift (m : G.Motif) :
    (relativeBundleOrder G).motifOrder.symm (G.shiftMotif t m) =
      (shiftBundle t ((relativeBundleOrder G).motifOrder.symm m).1,
        ((relativeBundleOrder G).motifOrder.symm m).2) := by
  rw [Equiv.symm_apply_eq, motifOrder_mk, relativeMotif_laneShift G commutes, ← motifOrder_mk,
    Prod.mk.eta, Equiv.apply_symm_apply]

theorem abDart_laneShift (m : G.Motif) (outgoing : Bool) (i : Fin (quarter (2 ^ j))) :
    (relativeBundleOrder G).abDart (G.shiftMotif t m) outgoing i =
      shiftDart t ((relativeBundleOrder G).abDart m outgoing i) := by
  simp only [BundleOrder.abDart, motifOrder_laneShift G commutes, abArc_laneShift G commutes]
  cases outgoing
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact G.move_laneShift commutes t _
  · simp only [↓reduceIte]

/-- The demand darts of a translated motif are the translated demand darts. -/
theorem demandDart_laneShift (m : G.Motif)
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    (relativeBundleOrder G).DemandDart (G.shiftMotif t m) (shiftDart t e) ↔
      (relativeBundleOrder G).DemandDart m e := by
  unfold BundleOrder.DemandDart
  rw [motifOrder_laneShift G commutes]
  simp only [abArc_laneShift G commutes, cdArc_laneShift G commutes,
    (shiftDart_injective t).eq_iff]

/-- The demand of a translated motif is its demand in the translated widths. -/
theorem demandAt_laneShift_comp (w : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j) → ℕ) (m : G.Motif) :
    (relativeBundleOrder G).demandAt w (G.shiftMotif t m) =
      (relativeBundleOrder G).demandAt (w ∘ shiftDart t) m := by
  unfold BundleOrder.demandAt BundleOrder.demandWidths
  rw [motifOrder_laneShift G commutes]
  simp only [Function.comp_def, abArc_laneShift G commutes, cdArc_laneShift G commutes]

/-- **The demand of a translated motif**, from the translated widths of its demand darts. -/
theorem demandAt_laneShift {w w' : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j) → ℕ} (m : G.Motif)
    (h : ∀ e, (relativeBundleOrder G).DemandDart m e → w' (shiftDart t e) = w e) :
    (relativeBundleOrder G).demandAt w' (G.shiftMotif t m) =
      (relativeBundleOrder G).demandAt w m := by
  rw [demandAt_laneShift_comp G commutes]
  exact (relativeBundleOrder G).demandAt_congr m h

/-- **The thick AB widths of a translated motif**, from the translated widths of its demand
darts. -/
theorem abWidths_laneShift {w w' : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j) → ℕ} (m : G.Motif)
    (h : ∀ e, (relativeBundleOrder G).DemandDart m e → w' (shiftDart t e) = w e) :
    (relativeBundleOrder G).abWidths w' (G.shiftMotif t m) =
      (relativeBundleOrder G).abWidths w m := by
  funext i
  unfold BundleOrder.abWidths
  rw [motifOrder_laneShift G commutes, abArc_laneShift G commutes]
  exact h _ (Or.inl ⟨i, rfl⟩)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
