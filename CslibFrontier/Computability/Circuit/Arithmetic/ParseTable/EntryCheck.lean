/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryEvaluator
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# The binary box check for a Cartier entry coordinate

Row and column words store nonnegative coordinates, with the same offset for
the signed time coordinate. The box test and the torus power can therefore be
computed with unsigned binary arithmetic. This is the query-preparation step
of Section 18 of [OpenAI2026HamiltonianPermanent]. The subtraction in the power
formula gives zero when the exponent difference exceeds the group order.
-/

public section

namespace Cslib.CartierRow

open Turing.MultiTapeTM ComputableInPolyTime

/-- One coordinate of an entry query, with both row exponents shifted by the
same offset. An ordinary variable uses offset zero. -/
structure EntryCoordinateQuery where
  /-- The positive integer Frobenius power. -/
  power : ℕ
  /-- The width of the shifted support box. -/
  width : ℕ
  /-- The order of the auxiliary multiplicative group. -/
  unitOrder : ℕ
  /-- The shifted exponent of the source row. -/
  source : ℕ
  /-- The shifted exponent of the destination row. -/
  target : ℕ
  /-- The common shift of both stored words. -/
  offset : ℕ
  /-- The exponent of the queried ordinary monomial, zero in the time coordinate. -/
  monomial : ℕ

/-- All seven fields are stored as framed binary naturals, with the last field unframed. -/
enc_structure encEntryCoordinateQuery : EntryCoordinateQuery where
  power : encNat,
  width : encNat,
  unitOrder : encNat,
  source : encNat,
  target : encNat,
  offset : encNat,
  monomial : encNat

/-- Reject a coordinate outside the box, or return its nonnegative Fourier exponent. -/
@[expose] def EntryCoordinateQuery.checkedPower (r : EntryCoordinateQuery) : Option ℕ :=
  let L := r.power * (r.target + 1) + r.offset
  let R := r.power * (r.offset + r.monomial) + 1 + r.source
  if R ≤ L ∧ L ≤ R + r.width then some (r.unitOrder - (L - R)) else none

/-- The unsigned check computes exactly the translated Laurent-box predicate
and its truncated difference from the group order. -/
theorem EntryCoordinateQuery.checkedPower_eq (r : EntryCoordinateQuery) :
    let δ : ℤ := r.power * ((r.target : ℤ) - r.offset - r.monomial + 1) - 1 -
      ((r.source : ℤ) - r.offset)
    r.checkedPower = if 0 ≤ δ ∧ δ ≤ r.width then some (r.unitOrder - δ.toNat) else none := by
  intro δ
  let L := r.power * (r.target + 1) + r.offset
  let R := r.power * (r.offset + r.monomial) + 1 + r.source
  have he : δ = (L : ℤ) - (R : ℤ) := by
    dsimp [δ, L, R]
    ring
  have hp : (R ≤ L ∧ L ≤ R + r.width) ↔ 0 ≤ δ ∧ δ ≤ r.width := by
    rw [he]
    omega
  change (if R ≤ L ∧ L ≤ R + r.width then some (r.unitOrder - (L - R)) else none) = _
  by_cases ht : 0 ≤ δ ∧ δ ≤ r.width
  · have hRL : R ≤ L := (hp.mpr ht).1
    have hn : (L - R : ℕ) = δ.toNat := by
      rw [he, ← Int.ofNat_sub hRL]
      simp
    simp [ht, hp.mpr ht, hn]
  · have hbox : ¬ (R ≤ L ∧ L ≤ R + r.width) := fun h => ht (hp.mp h)
    simp only [ht, hbox, ↓reduceIte]

/-- The local box check is polynomial-time for the complete binary input. -/
theorem computableInPolyTime_entryCoordinateCheckedPower :
    ComputableInPolyTime EntryCoordinateQuery.checkedPower encEntryCoordinateQuery
      (encOption encNat) := by
  have hp := encEntryCoordinateQuery_power_polyTime (id' (encIn := encEntryCoordinateQuery))
  have hw := encEntryCoordinateQuery_width_polyTime (id' (encIn := encEntryCoordinateQuery))
  have hN := encEntryCoordinateQuery_unitOrder_polyTime (id' (encIn := encEntryCoordinateQuery))
  have hs := encEntryCoordinateQuery_source_polyTime (id' (encIn := encEntryCoordinateQuery))
  have ht := encEntryCoordinateQuery_target_polyTime (id' (encIn := encEntryCoordinateQuery))
  have ho := encEntryCoordinateQuery_offset_polyTime (id' (encIn := encEntryCoordinateQuery))
  have hm := encEntryCoordinateQuery_monomial_polyTime (id' (encIn := encEntryCoordinateQuery))
  have hL := binary_add' (binary_mul' hp (binary_add' ht (const 1))) ho
  have hR := binary_add' (binary_add' (binary_mul' hp (binary_add' ho hm)) (const 1)) hs
  have hvalid := bool_and' (binary_le' hR hL) (binary_le' hL (binary_add' hR hw))
  have hsome := (optionSome encNat).comp (binary_sub' hN (binary_sub' hL hR))
  refine (ite hvalid hsome (const none)).of_enc_eq ?_
  intro r
  simp [EntryCoordinateQuery.checkedPower, Bool.and_eq_true]


variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- Construct the unsigned query from the time-shifted words of the two indices. -/
@[expose] def entryCoordinateOfIndices (q S N H : ℕ)
    (i j : Index ι β H) (μ : Option ι → ℕ) (l : Option ι) : EntryCoordinateQuery :=
  let off := l.elim H (fun _ => 0)
  ⟨q, (q - 1) * S, N, (i.1.val l + off).toNat, (j.1.val l + off).toNat, off, μ l⟩

/-- On the actual test box, the local binary check returns precisely the exponent
used in the ordinary-equation entry evaluator. -/
theorem checkedPower_ofIndices (q S N H : ℕ) (i j : Index ι β H)
    (μ : Option ι → ℕ) (l : Option ι) :
    let θ := readExponent q (j.1.val - fun t => (μ t : ℤ))
    (entryCoordinateOfIndices q S N H i j μ l).checkedPower =
      if i.1.val l ≤ θ l ∧ θ l ≤ i.1.val l + ((q - 1) * S : ℕ) then
        some (N - (θ l - i.1.val l).toNat) else none := by
  intro θ
  let off := l.elim H (fun _ => 0)
  have hnonneg (f : Index ι β H) : 0 ≤ f.1.val l + (off : ℤ) := by
    obtain ⟨hordinary, htime, _⟩ := mem_testBox.mp f.1.property
    cases l with
    | none =>
      change 0 ≤ f.1.val none + H
      omega
    | some t =>
      simpa [off] using hordinary t
  have hi := Int.toNat_of_nonneg (hnonneg i)
  have hj := Int.toNat_of_nonneg (hnonneg j)
  rw [EntryCoordinateQuery.checkedPower_eq]
  let δ : ℤ := q * ((((j.1.val l + (off : ℤ)).toNat : ℕ) : ℤ) - off - μ l + 1) -
    1 - ((((i.1.val l + (off : ℤ)).toNat : ℕ) : ℤ) - off)
  change (if 0 ≤ δ ∧ δ ≤ (((q - 1) * S : ℕ) : ℤ) then some (N - δ.toNat) else none) = _
  have hδ : δ = θ l - i.1.val l := by
    dsimp only [δ]
    rw [hi, hj]
    simp only [θ, readExponent, Pi.sub_apply]
    ring
  have hcond : (0 ≤ θ l - i.1.val l ∧ θ l - i.1.val l ≤ ((q - 1) * S : ℕ)) ↔
      i.1.val l ≤ θ l ∧ θ l ≤ i.1.val l + ((q - 1) * S : ℕ) := by omega
  simp only [hδ, hcond]

end Cslib.CartierRow
