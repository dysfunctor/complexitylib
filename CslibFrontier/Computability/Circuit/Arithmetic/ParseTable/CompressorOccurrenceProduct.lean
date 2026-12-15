/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMotifInput

/-!
# Exponents for a sequence of checked local compressor occurrences

For fixed exterior and hidden tapes, every admitted motif contributes the
exponents of its actual selected scalar entries. The shared counter bank
adds these exponents in the same order as the native occurrence checks.
Acceptance requires every occurrence to admit, while one dense comparison
supplies the claim for their product.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.OccurrenceProduct

open NativeMotifLayout NativeMotifInput

/-- The decoded scalar entries of one occurrence with a runtime copy count. -/
structure Selected {N : ℕ} (width : Fin N → Supply → ℕ) (target : Demand → ℕ) where
  /-- Number of copies represented by this occurrence. -/
  copies : ℕ
  /-- The exact entries when admitted, or no entries when rejected. -/
  labels : Option (Fin copies → EntryIndex width target)

variable {N : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ}

/-- Interpret one descriptor on the actual shared guess and its exterior bits. -/
def Selected.ofDescriptor {S : Sizes} {v : Party} {outside hidden : ℕ}
    (D : Descriptor S v outside hidden) (bits : BitString outside) (guess : BitString hidden)
    (baseWidth : Fin S.selectors → Supply → ℕ) (baseTarget : Demand → ℕ)
    (hout : S.targetBits = targetWidth baseTarget v) : Selected baseWidth baseTarget :=
  ⟨S.copies, localEntry baseWidth baseTarget v D.payload (D.fields bits guess)
    (D.demandField bits guess baseTarget hout)⟩

/-- A rejected motif leaves the shared exponent counters unchanged. -/
@[expose] def Selected.count (o : Selected width target) (e : EntryIndex width target) : ℕ :=
  o.labels.elim 0 (fun labels => exponent labels e)

/-- The total exponent at one coordinate after all occurrences. -/
@[expose] def total (xs : List (Selected width target)) (e : EntryIndex width target) : ℕ :=
  (xs.map fun o => o.count e).sum

/-- The product of all checked local entries on the fixed hidden and exterior tapes. -/
@[expose] def evaluate {R : Type*} [CommSemiring R] (scalar : EntryIndex width target → R)
    (xs : List (Selected width target)) : R :=
  (xs.map fun o => evalEntry scalar o.labels).prod

/-- The maximum number of scalar contributions bounds each individual native counter. -/
theorem total_le_copies (xs : List (Selected width target)) (e : EntryIndex width target) :
    total xs e ≤ (xs.map Selected.copies).sum := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx : x.count e ≤ x.copies := by
      unfold Selected.count
      cases x.labels with
      | none => exact Nat.zero_le _
      | some labels => exact exponent_le labels e
    exact Nat.add_le_add hx ih

/-- The total degree is exactly the number of copies at the admitted occurrences. -/
theorem sum_total (xs : List (Selected width target)) :
    (∑ e, total xs e) = (xs.map fun o => if o.labels.isSome then o.copies else 0).sum := by
  classical
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx : (∑ e, x.count e) = if x.labels.isSome then x.copies else 0 := by
      cases h : x.labels with
      | none => simp [Selected.count, h]
      | some labels =>
        simp only [Selected.count, h, Option.isSome_some, Option.elim_some, ↓reduceIte]
        exact sum_exponent labels
    change (∑ e, (x.count e + total xs e)) = _
    rw [Finset.sum_add_distrib, hx, ih, List.map_cons, List.sum_cons]

/-- When all occurrences admit, the product is exactly the monomial from the
dense summed counts. A rejected occurrence makes the product zero. -/
theorem evaluate_eq {R : Type*} [CommSemiring R] (scalar : EntryIndex width target → R)
    (xs : List (Selected width target)) :
    evaluate scalar xs =
      open scoped Classical in
      if ∀ o ∈ xs, o.labels.isSome then
        ∏ e, scalar e ^ total xs e
      else 0 := by
  classical
  induction xs with
  | nil =>
    simp [evaluate, total]
  | cons a xs ih =>
    rw [evaluate, List.map_cons, List.prod_cons, ← evaluate, ih]
    cases h : a.labels with
    | none =>
      have hn : ¬∀ o ∈ a :: xs, o.labels.isSome := by
        intro hs
        simpa only [h, Option.isSome_none, Bool.false_eq_true] using
          hs a List.mem_cons_self
      rw [ite_eq_right hn]
      simp [evalEntry]
    | some labels =>
      have hv : (∀ o ∈ a :: xs, o.labels.isSome) ↔ (∀ o ∈ xs, o.labels.isSome) := by
        simp [h]
      by_cases hAll : ∀ o ∈ xs, o.labels.isSome
      · rw [ite_eq_left hAll, ite_eq_left (hv.mpr hAll), evalEntry_eq_monomial,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => ?_
        simp only [total, List.map_cons, List.sum_cons, Selected.count, h, Option.elim_some,
          pow_add]
      · rw [ite_eq_right hAll, ite_eq_right (mt hv.mp hAll), mul_zero]

end Cslib.Circuits.Frontier.SixPartyLayout.OccurrenceProduct

end
