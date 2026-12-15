/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementScan
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeStepLabels

/-!
# Reading forbidden tag words from the directed graph

Each outgoing arc stores its destination base and flat lane displacement.
An incoming slot indexes the same arrays by its inverse dart number. The
tag comparisons use those displacements and the offsets of earlier neighbors.
A fixed numbering lists every unary and binary comparison, including repeats.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows

open ShrinkVertexStep PlacementTable

/-- Addresses shared with the owner pass, together with the inverse dart array. -/
structure Arrays extends Tables where
  inverse : ℕ

/-- Static input rows for the entire sweep. The offset array is filled in base order. -/
structure Graph {n j r : ℕ} (A : Level n (2 ^ j) (shrinkBits j r)) (T : Arrays)
    (mem : ℕ → ℕ) : Prop where
  target (v : Fin n) (i : Fin (2 ^ j)) :
    mem (T.targets + (v.val * 2 ^ j + i.val)) = (A.base (v, i)).1.val
  shift (v : Fin n) (i : Fin (2 ^ j)) :
    mem (T.shifts + (v.val * 2 ^ j + i.val)) = (BitString.equivFin _ (A.shift (v, i))).val
  inverse (v : Fin n) (i : Fin (2 ^ j)) :
    let src := A.base.symm (v, i)
    mem (T.inverse + (v.val * 2 ^ j + i.val)) = src.1.val * 2 ^ j + src.2.val

/-- A base-major dart index is strictly below the total arc count. -/
theorem arcIndex_lt {n j : ℕ} (v : Fin n) (i : Fin (2 ^ j)) :
    v.val * 2 ^ j + i.val < n * 2 ^ j := by
  simpa only [Nat.mul_comm (2 ^ j)] using Nat.mul_add_lt_mul_of_lt_of_lt v.isLt i.isLt

/-- Graph rows survive changes beyond all three arc tables. -/
theorem Graph.of_agree {n j r base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)} {T : Arrays}
    {mem mem' : ℕ → ℕ} (frame : ∀ z < base, mem' z = mem z)
    (targets : T.targets + n * 2 ^ j ≤ base) (inverse : T.inverse + n * 2 ^ j ≤ base)
    (shifts : T.shifts + n * 2 ^ j ≤ base) (graph : Graph A T mem) : Graph A T mem' := by
  constructor <;> intro v i
  · rw [frame _ ((Nat.add_lt_add_left (arcIndex_lt v i) _).trans_le targets)]
    exact graph.target v i
  · rw [frame _ ((Nat.add_lt_add_left (arcIndex_lt v i) _).trans_le shifts)]
    exact graph.shift v i
  · rw [frame _ ((Nat.add_lt_add_left (arcIndex_lt v i) _).trans_le inverse)]
    exact graph.inverse v i

/-- The two directed orientations, and all unary or binary local-index choices. -/
abbrev Entry (d : ℕ) := (Fin d ⊕ Fin d) × (Fin (d + 1) ⊕ Fin (d + 1) × Fin (d + 1))

/-- Number of candidate words per base, with their multiplicities. -/
abbrev length (d : ℕ) := (d + d) * ((d + 1) + (d + 1) * (d + 1))

/-- Base-independent physical ordering of all candidate words. -/
def numbering (d : ℕ) : Entry d ≃ Fin (length d) :=
  (finSumFinEquiv.prodCongr
    (((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finProdFinEquiv

/-- The displacement of one arc in the outgoing array. -/
def shiftWord (T : Arrays) (j : ℕ) (mem : ℕ → ℕ) (arc : ℕ) : ℕ :=
  window (mem (T.shifts + arc)) (2 * 2 ^ j + 1 + j) (tagBits (2 ^ j))

/-- A local choice is either the zero shift or the shift of an outgoing slot. -/
def localWord (T : Arrays) (j : ℕ) (mem : ℕ → ℕ) (v : ℕ) : Fin (2 ^ j + 1) → ℕ :=
  Fin.cases 0 fun a => shiftWord T j mem (v * 2 ^ j + a.val)

/-- Read the outgoing dart and adjacent base using only the numbered graph arrays. -/
def arcWord (T : Arrays) (j : ℕ) (mem : ℕ → ℕ) (v : ℕ) :
    Fin (2 ^ j) ⊕ Fin (2 ^ j) → ℕ × ℕ
  | .inl i =>
    let q := v * 2 ^ j + i.val
    (q, mem (T.targets + q))
  | .inr i =>
    let q := mem (T.inverse + (v * 2 ^ j + i.val))
    (q, q / 2 ^ j)

/-- One forbidden word computed directly from the arc and earlier offset arrays. -/
def entryWord (T : Arrays) (j : ℕ) (mem : ℕ → ℕ) (v : ℕ) (e : Entry (2 ^ j)) : ℕ :=
  let (q, u) := arcWord T j mem v e.1
  let arc := shiftWord T j mem q
  match e.2 with
  | .inl a => arc ^^^ localWord T j mem v a
  | .inr (a, b) =>
    ((arc ^^^ localWord T j mem v a) ^^^ localWord T j mem u b) ^^^
      (if u < v then mem (T.offsets + u) else 0)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {T : Arrays} {mem : ℕ → ℕ}

/-- Local word reads recover the selected local shift. -/
theorem local_eq (graph : Graph A T mem) (v : Fin n) (a : Fin (2 ^ j + 1)) :
    localWord T j mem v.val a = (tagNumbers _ (localShift A.tagShift v a)).val := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact (tag_encode_zero _).symm
  · change window (mem (T.shifts + (v.val * 2 ^ j + i.val))) _ _ = _
    rw [graph.shift]
    exact (tagShift_word (A := A) (v, i)).symm

/-- The indexed dart recovers both the incident displacement and its neighboring base. -/
theorem arc_eq (graph : Graph A T mem) (v : Fin n) (i : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    let e := arcWord T j mem v.val i
    shiftWord T j mem e.1 = (tagNumbers _ (incidenceShift A.base A.tagShift (v, i))).val ∧
      e.2 = ((incidences A.base).neighbor v i).val := by
  cases i with
  | inl i =>
    refine ⟨?_, graph.target v i⟩
    dsimp only [arcWord, shiftWord]
    rw [graph.shift]
    exact (tagShift_word (A := A) (v, i)).symm
  | inr i =>
    dsimp only [arcWord]
    rw [graph.inverse]
    let src := A.base.symm (v, i)
    refine ⟨?_, ?_⟩
    · change window (mem (T.shifts + (src.1.val * 2 ^ j + src.2.val))) _ _ = _
      rw [graph.shift]
      exact (tagShift_word (A := A) src).symm
    · change (src.1.val * 2 ^ j + src.2.val) / 2 ^ j = src.1.val
      rw [Nat.mul_comm src.1.val, Nat.mul_add_div (Nat.two_pow_pos j),
        Nat.div_eq_of_lt src.2.isLt, Nat.add_zero]

private theorem neg_tag (k : ℕ) (t : Fin k → ZMod 2) : -t = t := by
  apply neg_eq_iff_add_eq_zero.mpr
  funext i
  change t i + t i = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Reading this fixed-length row enumerates precisely the forbidden set used by
the selected summand. Cells at and beyond the current vertex may still be dirty. -/
theorem mem_iff (step : ShrinkVertexStep A B) (graph : Graph A T mem) (v : Fin n)
    (earlier : ∀ u : Fin n, u < v → mem (T.offsets + u.val) =
      (tagNumbers _ (step.geometry.offset u)).val) (t : Fin (tagBits (2 ^ j)) → ZMod 2) :
    letI : DecidableEq (Fin (tagBits (2 ^ j)) → ZMod 2) := (tagWordOrder _).toDecidableEq
    let before := fun u => if u < v then step.geometry.offset u else 0
    t ∈ tagForbidden (incidences A.base) (incidenceShift A.base A.tagShift) (localShift A.tagShift)
      v before ↔ ∃ h : Fin (length (2 ^ j)),
        entryWord T j mem v.val ((numbering _).symm h) = (tagNumbers _ t).val := by
  let : DecidableEq (Fin (tagBits (2 ^ j)) → ZMod 2) := (tagWordOrder _).toDecidableEq
  intro before
  let G := incidences A.base
  let value (e : Entry (2 ^ j)) :=
    let shift := incidenceShift A.base A.tagShift (v, e.1)
    let loc := localShift A.tagShift
    match e.2 with
    | .inl a => shift + loc v a
    | .inr (a, b) => shift + loc v a + loc (G.neighbor v e.1) b - before (G.neighbor v e.1)
  have read (e) : entryWord T j mem v.val e = (tagNumbers _ (value e)).val := by
    obtain ⟨i, a | ⟨a, b⟩⟩ := e
    · obtain ⟨arc, _⟩ := arc_eq graph v i
      simp only [entryWord, value, tag_encode_add, arc, local_eq graph]
    · obtain ⟨arc, neighbor⟩ := arc_eq graph v i
      let u := G.neighbor v i
      have prior : (if u.val < v.val then mem (T.offsets + u.val) else 0) =
          (tagNumbers _ (before u)).val := by
        by_cases h : u < v
        · simpa only [before, ite_eq_left h,
          ite_eq_left (show u.val < v.val from h)] using earlier u h
        · simp only [before, ite_eq_right h,
          ite_eq_right (show ¬u.val < v.val from h), tag_encode_zero]
      simp only [entryWord, value, sub_eq_add_neg, neg_tag, tag_encode_add, arc, neighbor,
        local_eq graph]
      exact congrArg (fun z => _ ^^^ z) prior
  simp only [tagForbidden, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, a⟩, he⟩
    refine ⟨numbering _ (i, a), ?_⟩
    rw [Equiv.symm_apply_apply, read]
    cases a with
    | inl a => exact congrArg (fun z => (tagNumbers _ z).val) he
    | inr ab => obtain ⟨a, b⟩ := ab; exact congrArg (fun z => (tagNumbers _ z).val) he
  · rintro ⟨h, hh⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := (numbering _).surjective h
    rw [Equiv.symm_apply_apply] at hh
    have he := (tagNumbers _).injective (Fin.ext ((read (i, a)).symm.trans hh))
    refine ⟨(i, a), ?_⟩
    cases a with
    | inl a => exact he
    | inr ab => obtain ⟨a, b⟩ := ab; exact he

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows
