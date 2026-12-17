/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSourceRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords

/-!
# Produce the complete child input tape for one numbered site

Each site's oriented half-edge sources are independent of its neighbors' sources.
Absolute edge offsets and the routed incidences determine the only copied fields.
The off-incidence words in the site's tape are zero.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativeChildSiteTape

open WordRAM Geometry SixPartyLayout NativeMotifInput PlacementTable

variable {K : Type} {n d r : ℕ} {B : Level n d r} (M : B.Network K)
  (v : NumberedPosition n r)

local notation "Arcs" => n * d * 2 ^ r
local notation "HalfCount" => d + d

/-- The canonical child tape has one field per actual numbered departing arc. -/
@[expose] def tape : FieldTape (Arc n d r) Arcs :=
  ⟨arcNumber n d r, M.width⟩

/-- Recover the actual edge of an outgoing or incoming slot of this site. -/
def incidence (B : Level n d r) (u : NumberedPosition n r) (i : Fin HalfCount) : Arc n d r :=
  B.halfArc u (finSumFinEquiv.symm i)

private theorem halfArc_injective : Function.Injective (B.halfArc v) := by
  rintro (left | left) (right | right) eq
  · exact congrArg Sum.inl (congrArg Arc.slot eq)
  · have atRight : B.route ((v.fst, left), v.snd) = ((v.fst, right), v.snd) := by
      change ((v.fst, left), v.snd) = B.route.symm ((v.fst, right), v.snd) at eq
      rw [eq, Equiv.apply_symm_apply]
    exact False.elim (B.loopless (v.fst, left)
      (congrArg (fun e : Arc n d r => Prod.fst e.fst) atRight))
  · have atLeft : B.route ((v.fst, right), v.snd) = ((v.fst, left), v.snd) := by
      change B.route.symm ((v.fst, left), v.snd) = ((v.fst, right), v.snd) at eq
      rw [← eq, Equiv.apply_symm_apply]
    exact False.elim (B.loopless (v.fst, right)
      (congrArg (fun e : Arc n d r => Prod.fst e.fst) atLeft))
  · have darts : ((v.fst, left), v.snd) = ((v.fst, right), v.snd) :=
      B.route.symm.injective eq
    exact congrArg Sum.inr (congrArg Arc.slot darts)

/-- No two local half-ports share a child tape interval in a loopless level. -/
theorem incidence_injective : Function.Injective (incidence B v) :=
  (halfArc_injective v).comp finSumFinEquiv.symm.injective

/-- An arc absent from the local half-port list has neither endpoint at the site. -/
theorem nonincident_endpoints (B : Level n d r) (v : NumberedPosition n r)
    (a : Arc n d r) (off : ∀ i : Fin HalfCount, incidence B v i ≠ a) :
    site a ≠ v ∧ site (B.route a) ≠ v := by
  constructor
  · rintro rfl
    apply off (finSumFinEquiv (.inl a.slot))
    rw [incidence, Equiv.symm_apply_apply]
    rfl
  · rintro rfl
    apply off (finSumFinEquiv (.inr (Arc.slot (B.route a))))
    rw [incidence, Equiv.symm_apply_apply]
    exact B.route.symm_apply_apply a

/-- The source of each local argument is the actual oriented half-wire pointer. -/
structure Source (bits : (a : Arc n d r) → BitString (M.width a))
    (halfBase limit : ℕ) (mem : ℕ → ℕ) : Prop where
  ends : ∀ i : Fin HalfCount, mem (halfBase + i.val) + M.width (incidence B v i) ≤ limit
  values : ∀ (i : Fin HalfCount) (b : Fin (M.width (incidence B v i))),
    mem (mem (halfBase + i.val) + b.val) = (bits (incidence B v i) b).toNat
  offsite : ∀ (e : Arc n d r), (∀ i : Fin HalfCount, incidence B v i ≠ e) →
    ∀ b : Fin (M.width e), bits e b = false

/-- The oriented child arguments stay available when the pointer row and all its pointees are in
the protected interval. The source's upper bound may be widened on the resulting memory. -/
theorem Source.of_interval {K : Type} {n d r : ℕ} {B : Level n d r} {M : B.Network K}
    {v : NumberedPosition n r} {bits : (a : Arc n d r) → BitString (M.width a)}
    {halfBase limit newLimit lo hi : ℕ} {old new : ℕ → ℕ}
    (source : Source M v bits halfBase limit old)
    (pointerStart : lo ≤ halfBase) (pointerEnd : halfBase + (d + d) ≤ hi)
    (pointeeStart : ∀ i : Fin (d + d), lo ≤ old (halfBase + i.val))
    (pointeesBeforeHi : limit ≤ hi) (widen : limit ≤ newLimit)
    (frame : ∀ b, lo ≤ b → b < hi → new b = old b) :
    Source M v bits halfBase newLimit new := by
  have pointer (i : Fin (d + d)) : new (halfBase + i.val) = old (halfBase + i.val) :=
    frame _ (pointerStart.trans (Nat.le_add_right ..))
      ((Nat.add_lt_add_left i.isLt _).trans_le pointerEnd)
  refine ⟨fun i => ?_, fun i b => ?_, source.offsite⟩
  · rw [pointer i]
    exact (source.ends i).trans widen
  · rw [pointer i]
    have before : old (halfBase + i.val) + b.val < hi :=
      (Nat.add_lt_add_left b.isLt _).trans_le ((source.ends i).trans pointeesBeforeHi)
    exact (frame _ ((pointeeStart i).trans (Nat.le_add_right ..)) before).trans
      (source.values i b)

/-- The fixed address preparation cost in the actual child dimensions. -/
def rowsTicks (arcs halfCount : ℕ) : ℕ :=
  (8 * arcs + 2) + ((24 * halfCount + 2) + (7 * halfCount + 2))

private structure RowImage {n : ℕ} (rows low high : ℕ) (mem : ℕ → ℕ)
    (source target width : Fin n → ℕ) : Prop where
  destinationAfter : ∀ i, low ≤ target i
  destinationBefore : ∀ i, target i + width i ≤ high
  sources : ∀ i, mem (rows + 3 * i.val) = source i
  targets : ∀ i, mem (rows + 3 * i.val + 1) = target i
  widths : ∀ i, mem (rows + 3 * i.val + 2) = width i
  disjoint : ∀ i j, i ≠ j → ∀ k : Fin (width i),
    ¬(target j ≤ target i + k.val ∧ target i + k.val < target j + width j)

-- Match the three native register banks with the checked component initializers.

/-- Include the tape initialization, every copied bit and all half-port row visits. -/
def ticks : ℕ :=
  rowsTicks Arcs HalfCount + ((9 * (tape M).extent + 2) +
    (7 * (∑ i : Fin HalfCount, M.width (incidence B v i)) + 13 * HalfCount + 2))

/-- The clock is linear in the numbered arcs, their tape extent bound, and the
site's total possible half-edge width. -/
theorem ticks_le (U : ℕ) (width : ∀ a, M.width a ≤ U) :
    ticks M v ≤ rowsTicks Arcs HalfCount +
      ((9 * (Arcs * U) + 2) + (7 * (HalfCount * U) + 13 * HalfCount + 2)) := by
  have extent := (tape M).extent_le U width
  have localWidths : (∑ i : Fin HalfCount, M.width (incidence B v i)) ≤ HalfCount * U := by
    calc
      (∑ i : Fin HalfCount, M.width (incidence B v i)) ≤ ∑ _ : Fin HalfCount, U :=
        Finset.sum_le_sum (fun i _ => width (incidence B v i))
      _ = HalfCount * U := by simp
  unfold ticks
  omega

-- Normalize the two native banks after the descriptor phases.

end NativeChildSiteTape
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
