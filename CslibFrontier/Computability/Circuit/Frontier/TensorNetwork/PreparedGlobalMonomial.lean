/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMixedOccurrenceProduct

/-!
# One global scalar claim for a prepared contraction

Give each fixed local base table its coordinates in the common scalar bank.
For each recursive hidden choice, the claim counts exactly the selected local
parameters, with multiplicity. The original tensor factors are unchanged.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Compressor Finset SixPartyLayout

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A : W → Type} (eval : PreparedContraction N M place A) (v : W) {k : ℕ}

/-- The fixed embedding of each local table into one shared scalar bank. -/
structure ScalarBank (scalar : Fin k → K) where
  /-- The global number of each parameter of each actual occurrence. -/
  number : ∀ m : eval.Map v, (eval.mapParameters v m).Parameter → Fin k
  /-- Its value is the entry in that occurrence's fixed base table. -/
  value_eq : ∀ m a, scalar (number m a) = (eval.mapParameters v m).scalar a

variable {scalar : Fin k → K} (bank : eval.ScalarBank v scalar)
  (h : eval.Hidden v) (bits : (e : F) → BitString (M.width e))

/-- The exponent contribution of one occurrence at one global coordinate. -/
def occurrenceCount (m : eval.Map v) (j : Fin k) : ℕ :=
  (eval.selectParameters v h bits m).elim 0
    (fun labels => exponent (bank.number m ∘ labels) j)

/-- The exact dense counts of the selected terminal map product. -/
noncomputable def claim (j : Fin k) : ℕ :=
  letI := eval.mapFinite v
  letI := Fintype.ofFinite (eval.Map v)
  ∑ m, eval.occurrenceCount v bank h bits m j

/-- The copy count bounds every entry of the actual dense claim. -/
theorem claim_le_copyCount (j : Fin k) :
    letI := eval.mapFinite v
    letI := Fintype.ofFinite (eval.Map v)
    eval.claim v bank h bits j ≤ ∑ m, (eval.mapParameters v m).copies := by
  let : Finite (eval.Map v) := eval.mapFinite v
  let : Fintype (eval.Map v) := Fintype.ofFinite _
  apply sum_le_sum
  intro m _
  unfold occurrenceCount
  cases eval.selectParameters v h bits m with
  | none => exact Nat.zero_le _
  | some labels => exact exponent_le (bank.number m ∘ labels) j

private theorem occurrenceValue_eq (m : eval.Map v)
    (admit : (eval.selectParameters v h bits m).isSome) :
    eval.mapValue v h bits m = ∏ j, scalar j ^ eval.occurrenceCount v bank h bits m j := by
  rw [eval.mapValue_eq]
  cases hs : eval.selectParameters v h bits m with
  | none => simp only [hs, Option.isSome_none, Bool.false_eq_true] at admit
  | some labels =>
    simp only [LocalMapParameters.value, hs, Option.elim_some, occurrenceCount]
    calc
      _ = ∏ i, scalar (bank.number m (labels i)) :=
        prod_congr rfl fun i _ => (bank.value_eq m (labels i)).symm
      _ = _ := OccurrenceSchedule.numberedMonomial scalar (bank.number m ∘ labels)

/-- All selected local maps contribute to the same dense monomial. When a
local check rejects, its zero factor makes the whole map product zero. -/
theorem mapProduct_eq_claim :
    letI := eval.mapFinite v
    letI := Fintype.ofFinite (eval.Map v)
    (∏ m : eval.Map v, eval.mapValue v h bits m) =
      @ite K (∀ m, (eval.selectParameters v h bits m).isSome) (Classical.propDecidable _)
        (∏ j, scalar j ^ eval.claim v bank h bits j) 0 := by
  classical
  let : Finite (eval.Map v) := eval.mapFinite v
  let : Fintype (eval.Map v) := Fintype.ofFinite _
  by_cases admit : ∀ m, (eval.selectParameters v h bits m).isSome
  · rw [ite_eq_left admit]
    calc
      _ = ∏ m : eval.Map v, ∏ j, scalar j ^ eval.occurrenceCount v bank h bits m j :=
        prod_congr rfl fun m _ => eval.occurrenceValue_eq v bank h bits m (admit m)
      _ = ∏ j, ∏ m : eval.Map v, scalar j ^ eval.occurrenceCount v bank h bits m j := prod_comm
      _ = _ := prod_congr rfl fun j _ => prod_pow_eq_pow_sum _ _ _
  · rw [ite_eq_right admit]
    obtain ⟨m, rejects⟩ := not_forall.mp admit
    apply prod_eq_zero (mem_univ m)
    have hNone := Option.not_isSome_iff_eq_none.mp rejects
    rw [eval.mapValue_eq]
    simp only [LocalMapParameters.value, hNone, evalEntry, Option.elim_none]

/-- The dense map claim and the actual old tensor factors reconstruct the
entire coefficient of the same selected terminal network. -/
theorem tensor_eq_claimProducts :
    letI := eval.hiddenFinite v
    letI := Fintype.ofFinite (eval.Hidden v)
    letI := Fintype.ofFinite {u : V // place u = v}
    M.tensor v bits = ∑ z : eval.Hidden v,
      (∏ u : {u : V // place u = v}, N.tensor u.val (eval.oldAssignment v z bits u)) *
        @ite K (∀ m, (eval.selectParameters v z bits m).isSome) (Classical.propDecidable _)
          (∏ j, scalar j ^ eval.claim v bank z bits j) 0 := by
  rw [eval.correct v bits]
  apply sum_congr rfl
  intro z _
  exact congrArg (_ * ·) (eval.mapProduct_eq_claim v bank z bits)

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
