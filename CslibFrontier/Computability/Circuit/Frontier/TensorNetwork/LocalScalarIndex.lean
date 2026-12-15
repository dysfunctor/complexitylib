/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridExpansion

/-!
# A common numbering for the scalars read by the local decoder

A finite coefficient field can use its entire enumeration. For an arbitrary field,
a finite bank need only cover the entries of the chosen grid. Both the local decoder
and the native lookup tables use this numbering.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeShrinkLookupBatch.GridCatalog

open ShrinkPacking

variable {K : Type} (S : ShrinkGrid K)

/-- A grid direction specifies the two original demand coordinates. -/
abbrev Direction := Demand → Fin (S.resolution + 1)

variable {k : ℕ} (scalar : Fin k → K)

/-- The shared bank contains all values of the fixed base tables. -/
def CoversGrid : Prop := ∀ (z : Direction S) e, S.scalar z e ∈ Set.range scalar

section FiniteField

variable [Fintype K]

/-- Choose the public bank once from the coefficient field, before any accepted replay. -/
noncomputable def fieldScalar : Fin (Fintype.card K) → K :=
  (Fintype.equivFin K).symm

theorem fieldScalar_injective : Function.Injective (fieldScalar (K := K)) :=
  (Fintype.equivFin K).symm.injective

theorem covers_fieldScalar : CoversGrid S (fieldScalar (K := K)) :=
  fun z e => (Fintype.equivFin K).symm.surjective (S.scalar z e)

/-- The same finite-field enumeration numbers every local shrinking and refresh scalar. -/
noncomputable def fieldScalarBank [CommSemiring K]
    {V E W F : Type} [Finite V] {A : W → Type}
    {src dst : E → V} {src' dst' : F → W} {place : V → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    (eval : PreparedContraction N M place A) (v : W) :
    eval.ScalarBank v (fieldScalar (K := K)) where
  number m a := Fintype.equivFin K ((eval.mapParameters v m).scalar a)
  value_eq m a := (Fintype.equivFin K).symm_apply_apply ((eval.mapParameters v m).scalar a)

end FiniteField

end Cslib.Circuits.Frontier.SixPartyLayout.NativeShrinkLookupBatch.GridCatalog

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open SixPartyLayout NativeShrinkLookupBatch

/-- Scalar labels for a fixed compiler. Values outside the list are never required
to round-trip. This permits infinite fields with a finite list of table entries. -/
class ScalarIndex (K : Type) where
  /-- Number of public counters. -/
  size : ℕ
  /-- Value assigned to a label. -/
  scalar : Fin size → K
  /-- Lookup in the public list. -/
  number : K → Fin size
  /-- Each listed scalar has a unique label. -/
  inv : Function.LeftInverse number scalar

variable {K : Type}

noncomputable instance (priority := low) finiteScalarIndex [Fintype K] : ScalarIndex K where
  size := Fintype.card K
  scalar := GridCatalog.fieldScalar
  number := Fintype.equivFin K
  inv := (Fintype.equivFin K).apply_symm_apply

section

variable [ScalarIndex K]

theorem ScalarIndex.label_scalar (i : Fin (ScalarIndex.size K)) :
    (ScalarIndex.number (ScalarIndex.scalar (K := K) i)).val = i.val :=
  congrArg Fin.val (ScalarIndex.inv i)

namespace ScalarIndex

variable {V E W F : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A : W → Type} {eval : PreparedContraction N M place A} {v : W}

/-- Restrict the common numbering to a vertex whose parameters all occur in the list. -/
noncomputable def bankOfCovers
    (h : ∀ m a, (eval.mapParameters v m).scalar a ∈ Set.range (ScalarIndex.scalar (K := K))) :
    eval.ScalarBank v ScalarIndex.scalar where
  number m a := ScalarIndex.number ((eval.mapParameters v m).scalar a)
  value_eq m a := by
    obtain ⟨i, hi⟩ := h m a
    rw [← hi, ScalarIndex.inv i]

/-- A bank, when it exists, is uniquely determined by the scalar list. -/
theorem bank_unique (a b : eval.ScalarBank v ScalarIndex.scalar) : a = b := by
  have he : a.number = b.number := by
    funext m i
    exact ScalarIndex.inv.injective ((a.value_eq m i).trans (b.value_eq m i).symm)
  cases a
  cases b
  congr

open Classical in
/-- A total traversal on arbitrary selections. Off-grid selections may have no bank.
For a selection with a bank, the fallback branch is unreachable. -/
noncomputable def withBank {α : Type} (f : eval.ScalarBank v ScalarIndex.scalar → α)
    (fallback : α) : α :=
  if h : Nonempty (eval.ScalarBank v ScalarIndex.scalar) then f (Classical.choice h)
  else fallback

theorem withBank_eq (b : eval.ScalarBank v ScalarIndex.scalar) {α : Type}
    (f : eval.ScalarBank v ScalarIndex.scalar → α) (fallback : α) :
    withBank f fallback = f b := by
  unfold withBank
  rw [dite_eq_left (show Nonempty _ from ⟨b⟩)]
  exact congrArg f (bank_unique _ _)

end ScalarIndex

/-- Every scalar lookup in this shrinking grid is covered by the chosen list. -/
class IndexedGrid (S : ShrinkGrid K) : Prop where
  /-- Coverage of all directions and entries. -/
  covers : GridCatalog.CoversGrid S ScalarIndex.scalar

end

instance (priority := low) [Fintype K] (S : ShrinkGrid K) :
    IndexedGrid S :=
  ⟨GridCatalog.covers_fieldScalar S⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
