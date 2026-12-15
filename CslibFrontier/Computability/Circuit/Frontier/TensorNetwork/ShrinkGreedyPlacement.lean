/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNextBase
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTagScan

/-!
# Canonical mask and tag tables for a numbered shrinking level

The mask scan uses the two incidences per directed slot. The tag scan uses
the numeric order of the stored binary words. These explicit tables separate
the actual endpoint roles for both choices of layout.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

variable {n d k : ℕ} (base : Equiv.Perm (Fin n × Fin d))

/-- Canonical mask color of the directed base, including both incident orientations. -/
def baseColor (v : Fin n) : Fin (2 * d + 1) :=
  Fin.cast (by simp [two_mul]) (greedyColor (incidences base) v)

/-- The directed color sweep separates the ends of each old arc. -/
theorem baseColor_proper (h : ∀ a, (base a).1 ≠ a.1) (a : Fin n × Fin d) :
    baseColor base (base a).1 ≠ baseColor base a.1 := by
  intro he
  apply greedyColor_proper (incidences base) (incidences_loopless base h) a.1 (.inl a.2)
  exact Fin.ext (congrArg (fun c : Fin (2 * d + 1) => c.val) he.symm)

/-- Order on tag vectors used by the least-free word scan. -/
@[instance_reducible] noncomputable def tagWordOrder (k : ℕ) : LinearOrder (Fin k → ZMod 2) :=
  LinearOrder.lift' (tagNumbers k) (tagNumbers k).injective

/-- Reading the tag as a word preserves precisely the scan order. -/
noncomputable def orderedTags (k : ℕ) :
    letI := tagWordOrder k
    (Fin k → ZMod 2) ≃o Fin (2 ^ k) :=
  letI := tagWordOrder k
  { toEquiv := tagNumbers k, map_rel_iff' := Iff.rfl }

/-- The binary tag space has room for every forbidden endpoint comparison. -/
theorem baseOffset_capacity (hk : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k) :
    Fintype.card (Fin d ⊕ Fin d) * ((d + 1) + (d + 1) * (d + 1)) <
      Fintype.card (Fin k → ZMod 2) := by
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, ZMod.card, two_mul, sq] using hk

/-- The actual offsets chosen in base order using numeric tag comparisons. -/
noncomputable def baseOffset (shift : Fin n × Fin d → Fin k → ZMod 2)
    (hk : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k) : Fin n → Fin k → ZMod 2 :=
  letI := tagWordOrder k
  greedyOffsets (incidences base) (incidenceShift base shift) (localShift shift)
    (baseOffset_capacity hk)

/-- The specific numeric offsets satisfy both thick and thin endpoint inequalities. -/
theorem baseOffset_separates (h : ∀ a, (base a).1 ≠ a.1)
    (shift : Fin n × Fin d → Fin k → ZMod 2)
    (hk : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k) :
    let t := baseOffset base shift hk
    (∀ v i a, t v + localShift shift v a ≠ incidenceShift base shift (v, i)) ∧
    ∀ v i a b, t v + localShift shift v a ≠ incidenceShift base shift (v, i) +
      t ((incidences base).neighbor v i) + localShift shift ((incidences base).neighbor v i) b := by
  let := tagWordOrder k
  apply greedyOffsets_endpoints _ (incidences base) (incidences_loopless base h)
    (incidenceShift base shift) (incidenceShift_reverse base shift) (localShift shift)
    (baseOffset_capacity hk)
  intro x
  funext i
  change x i + x i = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

end Cslib.Circuits.Frontier.ShrinkPacking
