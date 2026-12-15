/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClock

/-!
# Independent native clock witnesses in their actual physical buckets

Only active clock ticks are guessed. Prefix and padding rows are literal and
contribute no extra multiplicity, including when the clock has zero ticks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers RowAdjacency BinaryChoice

variable {h low t : ℕ} (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low))

/-- Physical bucket containing a public clock tick. -/
def lane (j : Fin t) : Lane h := (Batcher.coordinates h low (position pre cap j)).1

/-- Local guesses contain one value for every active tick of this bucket. -/
abbrev Local (C : Type*) (l : Lane h) := {j : Fin t // lane pre cap j = l} → C

/-- Independent bucket guesses are in bijection with one chronological assignment. -/
def histories (C : Type*) : (∀ l, Local pre cap C l) ≃ (Fin t → C) where
  toFun z j := z (lane pre cap j) ⟨j, rfl⟩
  invFun u _ j := u j.val
  left_inv z := by
    funext l ⟨j, hj⟩
    subst l
    rfl
  right_inv _ := rfl

/-- Read an active local witness or the literal field at an inactive public row. -/
def field {C B : Type*} (read : C → B) (literal : Fin (2 ^ (h + low)) → B)
    (l : Lane h) (z : Local pre cap C l) (o : Offset low) : B :=
  let i := Batcher.row l o
  if hi : pre ≤ i.val ∧ i.val < pre + t then
    let j : Fin t := ⟨i.val - pre, by omega⟩
    have he : position pre cap j = i := Fin.ext (by change pre + (i.val - pre) = _; omega)
    have hl : lane pre cap j = l := by simp [lane, he, i]
    read (z ⟨j, hl⟩)
  else literal i

/-- The active local index reads the supplied witness at its exact physical offset. -/
theorem field_at_local {C B : Type*} (read : C → B)
    (literal : Fin (2 ^ (h + low)) → B) (l : Lane h) (z : Local pre cap C l)
    (j : {i : Fin t // lane pre cap i = l}) :
    field pre cap read literal l z (Batcher.coordinates h low (position pre cap j.val)).2 =
      read (z j) := by
  obtain ⟨j, hj⟩ := j
  subst l
  let i := position pre cap j
  let q := Batcher.coordinates h low i
  have hrow : Batcher.row q.1 q.2 = i := (Batcher.coordinates h low).symm_apply_apply i
  have hi : pre ≤ (Batcher.row q.1 q.2).val ∧ (Batcher.row q.1 q.2).val < pre + t := by
    rw [hrow]
    dsimp [i, position]
    omega
  change field pre cap read literal q.1 z q.2 = _
  unfold field
  rw [dite_eq_left hi]
  apply congrArg read
  apply congrArg z
  apply Subtype.ext
  apply Fin.ext
  simp [hrow, i, position]

/-- At an active address the physical source returns exactly its chronological witness. -/
theorem atRow_field {C B : Type*} (read : C → B) (literal : Fin (2 ^ (h + low)) → B)
    (z : ∀ l, Local pre cap C l) (j : Fin t) :
    atRow (field pre cap read literal) z (position pre cap j) =
      read (histories pre cap C z j) := by
  let i := position pre cap j
  let q := Batcher.coordinates h low i
  have he : Batcher.row q.1 q.2 = i := (Batcher.coordinates h low).symm_apply_apply i
  have hi : pre ≤ (Batcher.row q.1 q.2).val ∧ (Batcher.row q.1 q.2).val < pre + t := by
    rw [he]
    dsimp [i, position]
    omega
  change field pre cap read literal q.1 (z q.1) q.2 = _
  unfold field
  rw [dite_eq_left hi]
  apply congrArg read
  apply congrArg (z q.1)
  apply Subtype.ext
  apply Fin.ext
  simp [he, i, position]

/-- Inactive addresses have no guessed witness or free emitted fields. -/
theorem atRow_field_inactive {C B : Type*} (read : C → B)
    (literal : Fin (2 ^ (h + low)) → B) (z : ∀ l, Local pre cap C l)
    (i : Fin (2 ^ (h + low))) (hi : ¬(pre ≤ i.val ∧ i.val < pre + t)) :
    atRow (field pre cap read literal) z i = literal i := by
  let q := Batcher.coordinates h low i
  have he : Batcher.row q.1 q.2 = i := (Batcher.coordinates h low).symm_apply_apply i
  change field pre cap read literal q.1 (z q.1) q.2 = _
  dsimp only [field]
  split
  · rename_i hpos
    exact (hi (he ▸ hpos)).elim
  · exact congrArg literal he

/-- Summing one independent bucket witness per active tick gives the chronological
witness sum with multiplicity one for every assignment. -/
theorem sum_histories {C R : Type*} [Fintype C] [AddCommMonoid R]
    (f : (Fin t → C) → R) :
    (∑ z : ∀ l, Local pre cap C l, f (histories pre cap C z)) = ∑ u, f u := by
  exact (histories pre cap C).sum_comp f

open Circuits Circuits.Boolean Jobs PublicWiring PublicBuses

/-- Guessing a full probe and command word per active tick has multiplicity one.
The unique event sequence is exactly the output of the shared circuit on the same
register and slot guesses, even for a rejected transition or an empty clock. -/
theorem sum_emitted {R : Type*} [AddCommMonoid R] {r k w : ℕ}
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (hw : w ≤ k) (p : List (Instruction .exact r)) (start : Row r k)
    (ys : Fin t → Row r k) (xs : Fin t → BinaryChoice.Slot w)
    (f : (Fin t → BitString (EventOutput.outputWidth w)) → R) :
    let x := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let out := EventOutput.circuitry emit addr sel cmp family alu w k t hw p
    let canonical := BitString.block (out.eval interpretation x ∘ Fin.natAdd (t * ((r + 2) * 1)))
    (∑ es : Fin t → BitString (EventOutput.outputWidth w),
      @ite R (∀ j, let y := PublicBuses.previous start ys j
        List.ofFn (es j) = EventOutput.format w (y .status).val
          (clockSignals family alu w p (readRow y) (xs j)).action)
        (Classical.propDecidable _) (f es) 0) = f canonical := by
  classical
  intro x out canonical
  have spec (j : Fin t) := EventOutput.eval_circuitry_event_state emit addr sel cmp family alu
    hw p start ys xs j
  rw [Finset.sum_eq_single canonical]
  · exact ite_eq_left (fun j => spec j)
  · intro es _ hne
    apply ite_eq_right
    intro h
    exact hne (funext fun j => List.ofFn_injective ((h j).trans (spec j).symm))
  · simp

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
