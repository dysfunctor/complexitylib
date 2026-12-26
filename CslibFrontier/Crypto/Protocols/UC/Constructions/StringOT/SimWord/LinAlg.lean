/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.LinearMask
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.UniformFibers

/-!
# Computable `𝔽₂` Row Reduction and Uniform Fiber Samplers for String OT

Provides executable `List Bool` linear-algebra primitives replacing the `noncomputable`
`Classical.propDecidable (IsSurjOn ...)` and `ProbComp.sampleFinset` calls in `stringOTSim`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/SimCore.lean`):

* `PivotEq`, `RrefState`, `reduceEq`, `insertEq`, and `rref`: incremental full reduced row-echelon
  form (with backward elimination) over augmented `𝔽₂` equations `(row, rhs)` represented as bit
  lists.
* `isSurjWord`: decides `IsSurjOn` of a systematic `StringOT` branch matrix restricted to
  unrevealed coordinates by checking that `rref` produces `l` pivot rows.
* `completeAff` and `completeFib`: deterministic completion maps over a single `uniformBits N` draw
  that sample uniformly from `affSet` and any nonempty linear fiber `fibSet`, respectively.

## Main definitions

* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.revSet`, `revVal`: `Finset (Fin N)` and
  `BitString N` interpretations of a revealed-coordinate association list `List (ℕ × Bool)`.
* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.PivotEq`, `RrefState`, `rref`: augmented
  `𝔽₂` reduced row-echelon state and insertion fold.
* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.branchMatBit`, `branchMaskedRow`,
  `branchEqs`, `isSurjWord`: executable `StringOT` branch matrix and surjectivity test.
* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.completeAff`, `completeFib`: deterministic
  completions of a uniform `N`-bit vector to an affine coset or reduced linear fiber.

## Main results

* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.isSurjWord_eq_true_iff`: exact agreement
  between `isSurjWord` and `StringOT.IsSurjOn`.
* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.rref_branchEqs_consistent_iff`: consistency
  of `rref (branchEqs ...)` holds iff the corresponding `StringOT.fibSet` is nonempty.
* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.eval_completeAff_map_ofList`: mapping
  `ofList N` over `completeAff N rev <$> uniformBits N` yields `PMF.uniformOfFinset (affSet ...)`.
* `Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal.eval_completeFib_map_ofList`: when
  `rref (branchEqs ...)` is consistent, mapping `ofList N` over
  `completeFib N rev pivots <$> uniformBits N` yields `PMF.uniformOfFinset (fibSet ...)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

open Cslib.BitString
open Cslib.BitString.LinearHash
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.StringOT
open Cslib.Probability
open scoped ENNReal

/-! ### Revealed-coordinate association-list interpretation -/

/-- Revealed coordinate set in `Fin N` recorded by an association list `List (ℕ × Bool)`. -/
@[expose] def revSet (N : ℕ) (rev : List (ℕ × Bool)) : Finset (Fin N) :=
  Finset.univ.filter fun i => (rev.lookup i.val).isSome

/-- Revealed coordinate values in `BitString N` (`false` outside `revSet N rev`). -/
@[expose] def revVal (N : ℕ) (rev : List (ℕ × Bool)) : BitString N :=
  fun i => (rev.lookup i.val).getD false

/-- The empty association list records no revealed coordinates. -/
@[simp] theorem revSet_nil (N : ℕ) : revSet N [] = ∅ := by
  ext i
  simp [revSet]

/-- The empty association list records the zero bit vector. -/
@[simp] theorem revVal_nil (N : ℕ) : revVal N [] = 0 :=
  funext fun _ => rfl

/-- Membership characterization for `revSet N rev`. -/
@[simp] theorem mem_revSet {N : ℕ} {rev : List (ℕ × Bool)} {i : Fin N} :
    i ∈ revSet N rev ↔ (rev.lookup i.val).isSome = true := by
  simp [revSet]

/-- Prepending `(idx.val, bit)` inserts `idx` into `revSet N rev`. -/
theorem revSet_cons {N : ℕ} (idx : Fin N) (bit : Bool) (rev : List (ℕ × Bool)) :
    revSet N ((idx.val, bit) :: rev) = insert idx (revSet N rev) := by
  ext i
  by_cases h : i = idx
  · subst h; simp [revSet, List.lookup_cons_eq_ite]
  · simp [revSet, List.lookup_cons_eq_ite, Fin.val_ne_of_ne h, h]

/-- Prepending `(idx.val, bit)` updates `revVal N rev` at `idx` via `Function.update`. -/
theorem revVal_cons {N : ℕ} (idx : Fin N) (bit : Bool) (rev : List (ℕ × Bool)) :
    revVal N ((idx.val, bit) :: rev) = Function.update (revVal N rev) idx bit := by
  funext i
  by_cases h : i = idx
  · subst h; simp [revVal]
  · simp [revVal, List.lookup_cons_eq_ite, Fin.val_ne_of_ne h, Function.update_of_ne h]

/-! ### Augmented `𝔽₂` reduced row-echelon form -/

/-- A single pivot-reduced augmented `𝔽₂` equation `row ⬝ᵥ x = rhs` with pivot column `col`. -/
structure PivotEq : Type where
  /-- Zero-based pivot column index. -/
  col : ℕ
  /-- Row coefficient bits of length `N`. -/
  row : List Bool
  /-- Right-hand-side bit. -/
  rhs : Bool
  deriving DecidableEq, Repr

/-- Incremental augmented `𝔽₂` RREF accumulator. -/
structure RrefState : Type where
  /-- Reduced pivot equations with pairwise distinct pivot columns. -/
  pivots : List PivotEq := []
  /-- `false` once an inconsistent equation `0 = true` has been encountered. -/
  consistent : Bool := true
  deriving DecidableEq, Repr

/-- Subtract pivot equation `p` from `(row, rhs)` when column `p.col` is set. -/
@[expose] def reduceStep (acc : List Bool × Bool) (p : PivotEq) : List Bool × Bool :=
  if acc.1.getD p.col false then (acc.1.zipWith Bool.xor p.row, acc.2 ^^ p.rhs) else acc

/-- Reduce `(row, rhs)` against `pivots` by clearing every existing pivot column. -/
@[expose] def reduceEq (pivots : List PivotEq) (row : List Bool) (rhs : Bool) : List Bool × Bool :=
  pivots.foldl reduceStep (row, rhs)

/-- Clear column `c` from an existing pivot equation `p` using `(row, rhs)`. -/
@[expose] def elimCol (c : ℕ) (row : List Bool) (rhs : Bool) (p : PivotEq) : PivotEq :=
  if p.row.getD c false then { p with row := p.row.zipWith Bool.xor row, rhs := p.rhs ^^ rhs }
  else p

/-- Index of the first `true` bit in `row`, or `none` if all entries are `false`. -/
@[expose] def firstTrueIdx (row : List Bool) : Option ℕ :=
  let k := row.findIdx id
  if k < row.length then some k else none

/-- Insert one augmented equation `eq` into `st`, maintaining full reduced row-echelon form via
backward elimination. -/
@[expose] def insertEq (st : RrefState) (eq : List Bool × Bool) : RrefState :=
  let red := reduceEq st.pivots eq.1 eq.2
  match firstTrueIdx red.1 with
  | none => if red.2 then { st with consistent := false } else st
  | some c =>
    { st with pivots := ⟨c, red.1, red.2⟩ :: st.pivots.map (elimCol c red.1 red.2) }

/-- Compute the full reduced row-echelon form of a list of augmented `𝔽₂` equations. -/
@[expose] def rref (eqs : List (List Bool × Bool)) : RrefState :=
  eqs.foldl insertEq {}

/-! ### `StringOT` systematic branch matrix and computable completions -/

/-- Entry `(j, i)` of `StringOT.branchMat b l M (block (ofList (l * M) seed))`. -/
@[expose] def branchMatBit (b : Bool) (l M : ℕ) (seed : List Bool) (j i : ℕ) : Bool :=
  if i < l then
    if !b then decide (j = i) else false
  else if i < l + M then
    seed.getD (M * j + (i - l)) false
  else
    if b then decide (j = i - (l + M)) else false

/-- Row `j` of the `StringOT` branch matrix of width `2 * l + M`, zeroed on coordinates in `rev`. -/
@[expose] def branchMaskedRow (b : Bool) (l M : ℕ) (seed : List Bool) (rev : List (ℕ × Bool))
    (j : ℕ) : List Bool :=
  (List.range (2 * l + M)).map fun i =>
    if (rev.lookup i).isSome then false else branchMatBit b l M seed j i

/-- Augmented `𝔽₂` system for shifted fiber vectors `x = r + k` where `r ∈ fibSet A S k (ct + msg)`.
-/
@[expose] def branchEqs (b : Bool) (l M : ℕ) (seed ct msg : List Bool)
    (rev : List (ℕ × Bool)) : List (List Bool × Bool) :=
  let N := 2 * l + M
  let valS := (List.range N).map fun i => (rev.lookup i).getD false
  (List.range l).map fun j =>
    let fullRow := (List.range N).map fun i => branchMatBit b l M seed j i
    (branchMaskedRow b l M seed rev j,
      (ct.getD j false ^^ msg.getD j false) ^^ listDot fullRow valS)

/-- Decides `IsSurjOn (branchMat b l M (block (ofList (l * M) seed))) (revSet N rev)` by checking
whether row reduction yields `l` pivots. -/
@[expose] def isSurjWord (b : Bool) (l M : ℕ) (seed : List Bool) (rev : List (ℕ × Bool)) : Bool :=
  (rref ((List.range l).map fun j => (branchMaskedRow b l M seed rev j, false))).pivots.length == l

/-- Complete an arbitrary bit list `u` to an `N`-bit word agreeing with `rev` on revealed indices
and copying `u` on unrevealed indices. -/
@[expose] def completeAff (N : ℕ) (rev : List (ℕ × Bool)) (u : List Bool) : List Bool :=
  (List.range N).map fun i => (rev.lookup i).getD (u.getD i false)

/-- Complete an arbitrary bit list `u` to an `N`-bit word agreeing with `rev` on revealed indices,
copying `u` on free indices, and solving each pivot coordinate from `pivots`. -/
@[expose] def completeFib (N : ℕ) (rev : List (ℕ × Bool)) (pivots : List PivotEq)
    (u : List Bool) : List Bool :=
  (List.range N).map fun i =>
    match rev.lookup i with
    | some bit => bit
    | none =>
      match pivots.find? fun p => p.col == i with
      | some p => p.rhs ^^ listDot p.row u ^^ u.getD i false
      | none => u.getD i false

/-- `completeAff N rev u` always has length `N`. -/
@[simp] theorem length_completeAff (N : ℕ) (rev : List (ℕ × Bool)) (u : List Bool) :
    (completeAff N rev u).length = N := by
  simp [completeAff]

/-- `completeFib N rev pivots u` always has length `N`. -/
@[simp] theorem length_completeFib (N : ℕ) (rev : List (ℕ × Bool)) (pivots : List PivotEq)
    (u : List Bool) : (completeFib N rev pivots u).length = N := by
  simp [completeFib]

/-! ### RREF invariants -/

private structure IsRref (N : ℕ) (pivots : List PivotEq) : Prop where
  col_lt : ∀ p ∈ pivots, p.col < N
  row_len : ∀ p ∈ pivots, p.row.length = N
  diag_true : ∀ p ∈ pivots, p.row.getD p.col false = true
  off_false : ∀ p ∈ pivots, ∀ q ∈ pivots, p.col ≠ q.col → p.row.getD q.col false = false
  nodup : (pivots.map (·.col)).Nodup

private theorem isRref_nil (N : ℕ) : IsRref N [] where
  col_lt _ h := nomatch h
  row_len _ h := nomatch h
  diag_true _ h := nomatch h
  off_false _ h := nomatch h
  nodup := List.nodup_nil

private theorem isRref_tail {N : ℕ} {p : PivotEq} {tl : List PivotEq} (hp : IsRref N (p :: tl)) :
    IsRref N tl where
  col_lt q hq := hp.col_lt q (List.mem_cons_of_mem _ hq)
  row_len q hq := hp.row_len q (List.mem_cons_of_mem _ hq)
  diag_true q hq := hp.diag_true q (List.mem_cons_of_mem _ hq)
  off_false q hq r hr := hp.off_false q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr)
  nodup := (List.nodup_cons.mp hp.nodup).2

private theorem firstTrueIdx_eq_none_iff {row : List Bool} :
    firstTrueIdx row = none ↔ ∀ i < row.length, row.getD i false = false := by
  dsimp only [firstTrueIdx]
  constructor
  · intro h i hi
    have hge : ¬ row.findIdx id < row.length := fun hlt => by simp [hlt] at h
    have hnot := (List.findIdx_lt_length (p := id) (xs := row)).not.mp hge
    have hmem : row[i] ≠ true := fun ht => hnot ⟨row[i], List.getElem_mem hi, ht⟩
    simpa [List.getD, hi] using Bool.eq_false_iff.mpr hmem
  · intro h
    have hnot : ¬ ∃ b ∈ row, id b = true := by
      rintro ⟨b, hb, rfl⟩
      obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hb
      have := h i hi
      simp [List.getD, hi, hri] at this
    simp [mt (List.findIdx_lt_length (p := id) (xs := row)).mp hnot]

private theorem firstTrueIdx_eq_some_spec {row : List Bool} {c : ℕ}
    (h : firstTrueIdx row = some c) : c < row.length ∧ row.getD c false = true := by
  dsimp only [firstTrueIdx] at h
  split_ifs at h with hlt
  · injection h with hc
    subst hc
    exact ⟨hlt, by simpa [List.getD, hlt] using (List.findIdx_getElem (p := id) (w := hlt))⟩

private theorem reduceEq_vanish {ps : List PivotEq} {N i : ℕ}
    (hlen : ∀ p ∈ ps, p.row.length = N) (hvan : ∀ p ∈ ps, p.row.getD i false = false) :
    ∀ {row : List Bool}, row.length = N → row.getD i false = false → ∀ rhs,
      (reduceEq ps row rhs).1.getD i false = false := by
  induction ps with
  | nil => intro _ _ hrv _; exact hrv
  | cons p tl ih =>
    intro row hrow hrv rhs
    have hpl := hlen p List.mem_cons_self
    have hpv := hvan p List.mem_cons_self
    simp only [reduceEq, List.foldl_cons, reduceStep]
    split_ifs
    · exact ih (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
        (fun q hq => hvan q (List.mem_cons_of_mem _ hq)) (by simp [hrow, hpl])
        (by rw [getD_zipWith_xor (hrow.trans hpl.symm), hrv, hpv]; rfl) _
    · exact ih (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
        (fun q hq => hvan q (List.mem_cons_of_mem _ hq)) hrow hrv rhs

private theorem reduceEq_spec {N : ℕ} {ps : List PivotEq} (hp : IsRref N ps)
    {row : List Bool} (hrow : row.length = N) (rhs : Bool) :
    (reduceEq ps row rhs).1.length = N ∧
      ∀ p ∈ ps, (reduceEq ps row rhs).1.getD p.col false = false := by
  induction ps generalizing row rhs with
  | nil => exact ⟨hrow, fun _ h => nomatch h⟩
  | cons p tl ih =>
    have htl := isRref_tail hp
    have hpl := hp.row_len p List.mem_cons_self
    let step := reduceStep (row, rhs) p
    have hslen : step.1.length = N := by
      dsimp only [step, reduceStep]; split_ifs <;> simp [hrow, hpl]
    have hsp : step.1.getD p.col false = false := by
      dsimp only [step, reduceStep]
      split_ifs with h
      · rw [getD_zipWith_xor (hrow.trans hpl.symm), h, hp.diag_true p List.mem_cons_self]; rfl
      · exact Bool.eq_false_iff.mpr h
    obtain ⟨hlen, hall⟩ := ih htl hslen step.2
    refine ⟨hlen, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hqt
    · exact reduceEq_vanish htl.row_len (fun r hr =>
        hp.off_false r (List.mem_cons_of_mem _ hr) q List.mem_cons_self fun heq =>
          (List.nodup_cons.mp hp.nodup).1 (List.mem_map.mpr ⟨r, hr, heq⟩)) hslen hsp step.2
    · exact hall q hqt

private theorem reduceEq_preserves_dot {N : ℕ} {ps : List PivotEq}
    (hlen : ∀ p ∈ ps, p.row.length = N) {x : BitString N}
    (hx : ∀ p ∈ ps, ofList N p.row ⬝ᵥ x = p.rhs) {row : List Bool} (hrow : row.length = N)
    (rhs : Bool) :
    (ofList N (reduceEq ps row rhs).1 ⬝ᵥ x ^^ (reduceEq ps row rhs).2) =
      (ofList N row ⬝ᵥ x ^^ rhs) := by
  induction ps generalizing row rhs with
  | nil => rfl
  | cons p tl ih =>
    have hpl := hlen p List.mem_cons_self
    have hpx := hx p List.mem_cons_self
    simp only [reduceEq, List.foldl_cons, reduceStep]
    split_ifs
    · change (ofList N (reduceEq tl _ _).1 ⬝ᵥ x ^^ (reduceEq tl _ _).2) = _
      rw [ih (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
          (fun q hq => hx q (List.mem_cons_of_mem _ hq)) (by simp [hrow, hpl]) (rhs ^^ p.rhs),
        ofList_zipWith_xor (hrow.trans hpl.symm), add_dotProduct, hpx, Bool.add_eq_xor]
      cases (ofList N row ⬝ᵥ x) <;> cases p.rhs <;> cases rhs <;> rfl
    · exact ih (fun q hq => hlen q (List.mem_cons_of_mem _ hq))
        (fun q hq => hx q (List.mem_cons_of_mem _ hq)) hrow rhs

@[local simp] private theorem elimCol_col (c : ℕ) (r : List Bool) (b : Bool) (p : PivotEq) :
    (elimCol c r b p).col = p.col := by
  dsimp only [elimCol]; split_ifs <;> rfl

private theorem isRref_insertEq {N : ℕ} {st : RrefState} (hst : IsRref N st.pivots)
    {eq : List Bool × Bool} (heq : eq.1.length = N) : IsRref N (insertEq st eq).pivots := by
  obtain ⟨hrlen, hrz⟩ := reduceEq_spec hst heq eq.2
  dsimp only [insertEq]
  set red := reduceEq st.pivots eq.1 eq.2
  cases hf : firstTrueIdx red.1 with
  | none => split_ifs <;> exact hst
  | some c =>
    obtain ⟨hclt, hct⟩ := firstTrueIdx_eq_some_spec hf
    have helim (p : PivotEq) (hp : p ∈ st.pivots) (j : ℕ) :
        (elimCol c red.1 red.2 p).row.getD j false =
          if p.row.getD c false then p.row.getD j false ^^ red.1.getD j false
          else p.row.getD j false := by
      dsimp only [elimCol]
      split_ifs
      · exact getD_zipWith_xor ((hst.row_len p hp).trans hrlen.symm)
      · rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hrlen ▸ hclt
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        simpa using hst.col_lt p hp
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hrlen
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        dsimp only [elimCol]
        split_ifs <;> simp [hst.row_len p hp, hrlen]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hct
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        simp only [elimCol_col, helim p hp, hst.diag_true p hp, hrz p hp,
          Bool.xor_false, ite_self]
    · intro q₁ hq₁ q₂ hq₂ hne
      rcases List.mem_cons.mp hq₁ with rfl | hq₁ <;> rcases List.mem_cons.mp hq₂ with rfl | hq₂
      · exact absurd rfl hne
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq₂
        simpa using hrz p hp
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq₁
        rw [helim p hp, hct]
        cases p.row.getD c false <;> rfl
      · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp hq₁
        obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hq₂
        simp only [elimCol_col] at hne ⊢
        simp only [helim p₁ hp₁, hst.off_false p₁ hp₁ p₂ hp₂ hne, hrz p₂ hp₂,
          Bool.xor_false, ite_self]
    · rw [List.map_cons, List.map_map,
        show ((·.col) ∘ elimCol c red.1 red.2) = (·.col) from funext fun _ => by simp]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, hst.nodup⟩
      obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hm
      have h := hrz p hp
      rw [hpc, hct] at h
      exact Bool.noConfusion h

private theorem insertEq_vanish {N i : ℕ} {st : RrefState} (hst : IsRref N st.pivots)
    (hvan : ∀ p ∈ st.pivots, p.row.getD i false = false) {eq : List Bool × Bool}
    (heq : eq.1.length = N) (hev : eq.1.getD i false = false) :
    ∀ p ∈ (insertEq st eq).pivots, p.row.getD i false = false := by
  have hrlen := (reduceEq_spec hst heq eq.2).1
  have hrv := reduceEq_vanish hst.row_len hvan heq hev eq.2
  dsimp only [insertEq]
  cases firstTrueIdx (reduceEq st.pivots eq.1 eq.2).1 with
  | none => split_ifs <;> exact hvan
  | some c =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hrv
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      dsimp only [elimCol]; split_ifs
      · rw [getD_zipWith_xor ((hst.row_len p hp).trans hrlen.symm), hvan p hp, hrv]; rfl
      · exact hvan p hp

private def RrefState.SolSet (N : ℕ) (st : RrefState) (x : BitString N) : Prop :=
  st.consistent = true ∧ ∀ p ∈ st.pivots, ofList N p.row ⬝ᵥ x = p.rhs

private theorem solSet_insertEq {N : ℕ} {st : RrefState} (hst : IsRref N st.pivots)
    {eq : List Bool × Bool} (heq : eq.1.length = N) (x : BitString N) :
    (insertEq st eq).SolSet N x ↔ st.SolSet N x ∧ ofList N eq.1 ⬝ᵥ x = eq.2 := by
  set red := reduceEq st.pivots eq.1 eq.2
  have hrlen : red.1.length = N := (reduceEq_spec hst heq eq.2).1
  have hred_iff (hx : ∀ p ∈ st.pivots, ofList N p.row ⬝ᵥ x = p.rhs) :
      ofList N red.1 ⬝ᵥ x = red.2 ↔ ofList N eq.1 ⬝ᵥ x = eq.2 := by
    have h : (ofList N red.1 ⬝ᵥ x ^^ red.2) = (ofList N eq.1 ⬝ᵥ x ^^ eq.2) :=
      reduceEq_preserves_dot hst.row_len hx heq eq.2
    generalize ofList N red.1 ⬝ᵥ x = a, red.2 = b, ofList N eq.1 ⬝ᵥ x = c, eq.2 = d at h ⊢
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all
  dsimp only [insertEq]
  cases hf : firstTrueIdx red.1 with
  | none =>
    have hz : ofList N red.1 ⬝ᵥ x = false := by
      have h0 : ofList N red.1 = 0 := funext fun i =>
        firstTrueIdx_eq_none_iff.mp hf i.val (hrlen ▸ i.isLt)
      rw [h0, zero_dotProduct]; rfl
    cases hb : red.2 <;> simp only [Bool.false_eq_true, ↓reduceIte, RrefState.SolSet]
    · exact ⟨fun ⟨hc, hx⟩ => ⟨⟨hc, hx⟩, (hred_iff hx).mp (hz.trans hb.symm)⟩, fun h => h.1⟩
    · exact ⟨fun ⟨hc, _⟩ => hc.elim,
        fun ⟨⟨_, hx⟩, he⟩ => Bool.noConfusion ((hz.symm.trans ((hred_iff hx).mpr he)).trans hb)⟩
  | some c =>
    constructor
    · rintro ⟨hc, hall⟩
      have hnew : ofList N red.1 ⬝ᵥ x = red.2 := hall _ List.mem_cons_self
      have hx : ∀ p ∈ st.pivots, ofList N p.row ⬝ᵥ x = p.rhs := by
        intro p hp
        have hu := hall _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))
        dsimp only [elimCol] at hu; split_ifs at hu
        · rw [ofList_zipWith_xor ((hst.row_len p hp).trans hrlen.symm), add_dotProduct, hnew,
            Bool.add_eq_xor] at hu
          exact Bool.xor_left_inj.mp hu
        · exact hu
      exact ⟨⟨hc, hx⟩, (hred_iff hx).mp hnew⟩
    · rintro ⟨⟨hc, hx⟩, he⟩
      have hnew : ofList N red.1 ⬝ᵥ x = red.2 := (hred_iff hx).mpr he
      refine ⟨hc, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hnew
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        dsimp only [elimCol]; split_ifs
        · rw [ofList_zipWith_xor ((hst.row_len p hp).trans hrlen.symm), add_dotProduct,
            hx p hp, hnew, Bool.add_eq_xor]
        · exact hx p hp

private theorem foldl_insertEq_spec {N : ℕ} (eqs : List (List Bool × Bool))
    (heqs : ∀ eq ∈ eqs, eq.1.length = N) :
    ∀ st : RrefState, IsRref N st.pivots →
      IsRref N (eqs.foldl insertEq st).pivots ∧
      (∀ x : BitString N, (eqs.foldl insertEq st).SolSet N x ↔
        st.SolSet N x ∧ ∀ eq ∈ eqs, ofList N eq.1 ⬝ᵥ x = eq.2) := by
  induction eqs with
  | nil => intro st hst; exact ⟨hst, fun _ => by simp⟩
  | cons eq rest ih =>
    intro st hst
    have h1 := heqs eq List.mem_cons_self
    obtain ⟨hr, hsol⟩ := ih (fun e he => heqs e (List.mem_cons_of_mem _ he)) (insertEq st eq)
      (isRref_insertEq hst h1)
    exact ⟨hr, fun x => (hsol x).trans (by rw [solSet_insertEq hst h1 x, List.forall_mem_cons,
      and_assoc])⟩

private theorem rref_spec {N : ℕ} {eqs : List (List Bool × Bool)}
    (heqs : ∀ eq ∈ eqs, eq.1.length = N) :
    IsRref N (rref eqs).pivots ∧
    (∀ x : BitString N, (rref eqs).SolSet N x ↔ ∀ eq ∈ eqs, ofList N eq.1 ⬝ᵥ x = eq.2) := by
  obtain ⟨hr, hs⟩ := foldl_insertEq_spec eqs heqs {} (isRref_nil N)
  exact ⟨hr, fun x => (hs x).trans (by simp [RrefState.SolSet])⟩

private theorem foldl_insertEq_vanish {N i : ℕ} (eqs : List (List Bool × Bool))
    (heqs : ∀ eq ∈ eqs, eq.1.length = N) (hvan : ∀ eq ∈ eqs, eq.1.getD i false = false) :
    ∀ st : RrefState, IsRref N st.pivots →
      (∀ p ∈ st.pivots, p.row.getD i false = false) →
      ∀ p ∈ (eqs.foldl insertEq st).pivots, p.row.getD i false = false := by
  induction eqs with
  | nil => intro _ _ hsv; exact hsv
  | cons eq rest ih =>
    intro st hst hsv
    have h1 := heqs eq List.mem_cons_self
    exact ih (fun e he => heqs e (List.mem_cons_of_mem _ he))
      (fun e he => hvan e (List.mem_cons_of_mem _ he))
      (insertEq st eq) (isRref_insertEq hst h1)
      (insertEq_vanish hst hsv h1 (hvan eq List.mem_cons_self))

/-! ### Complete-and-uniform sampling lemmas -/

private theorem revLookup_eq_none {N : ℕ} {rev : List (ℕ × Bool)} {i : Fin N}
    (h : i ∉ revSet N rev) : rev.lookup i.val = none := by
  cases hl : rev.lookup i.val with
  | none => rfl
  | some _ => exact absurd (mem_revSet.mpr (by simp [hl])) h

private theorem find_pivot_eq_some {N : ℕ} {ps : List PivotEq} (hp : IsRref N ps) {p : PivotEq}
    (hpm : p ∈ ps) : (ps.find? fun q => q.col == p.col) = some p := by
  cases hf : ps.find? fun q => q.col == p.col with
  | none =>
    have := List.find?_eq_none.mp hf p hpm
    simp at this
  | some q =>
    have hqc : q.col = p.col := beq_iff_eq.mp (by simpa using List.find?_some hf)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpm
    have hij := List.nodup_iff_injective_getElem.mp hp.nodup
      (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using hqc)
    have : i = j := congrArg Fin.val hij
    subst this; rfl

private theorem completeFib_pivot {N : ℕ} {rev : List (ℕ × Bool)} {ps : List PivotEq}
    (hp : IsRref N ps) (hvan : ∀ p ∈ ps, ∀ i ∈ revSet N rev, p.row.getD i.val false = false)
    {p : PivotEq} (hpm : p ∈ ps) (u : BitString N) :
    ofList N (completeFib N rev ps (List.ofFn u)) ⟨p.col, hp.col_lt p hpm⟩ =
      p.rhs + (ofList N p.row ⬝ᵥ u) + u ⟨p.col, hp.col_lt p hpm⟩ := by
  have hnot : (⟨p.col, hp.col_lt p hpm⟩ : Fin N) ∉ revSet N rev := fun hi => by
    have := hvan p hpm _ hi; rw [hp.diag_true p hpm] at this; exact Bool.noConfusion this
  have hdot : listDot p.row (List.ofFn u) = ofList N p.row ⬝ᵥ u := by
    conv_lhs => rw [← ofFn_ofList (hp.row_len p hpm)]
    exact listDot_ofFn _ _
  dsimp only [ofList, completeFib]
  rw [List.getD_map_range _ _ (hp.col_lt p hpm), revLookup_eq_none hnot, find_pivot_eq_some hp hpm]
  dsimp only
  rw [hdot, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (hp.col_lt p hpm)]
  simp only [Option.getD_some, Bool.add_eq_xor]

private theorem completeFib_free {N : ℕ} {rev : List (ℕ × Bool)} {ps : List PivotEq}
    {i : Fin N} (hnot : i ∉ revSet N rev) (hnp : ∀ p ∈ ps, p.col ≠ i.val) (u : BitString N) :
    ofList N (completeFib N rev ps (List.ofFn u)) i = u i := by
  have hf : (ps.find? fun p => p.col == i.val) = none :=
    List.find?_eq_none.mpr fun p hp => by simp [hnp p hp]
  dsimp only [ofList, completeFib]
  rw [List.getD_map_range _ _ i.isLt, revLookup_eq_none hnot, hf]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]

private theorem dot_eq_of_eq_on_free {N : ℕ} {rev : List (ℕ × Bool)} {ps : List PivotEq}
    (hp : IsRref N ps) (hvan : ∀ p ∈ ps, ∀ i ∈ revSet N rev, p.row.getD i.val false = false)
    {p : PivotEq} (hpm : p ∈ ps) {u v : BitString N}
    (huv : ∀ i : Fin N, i ∉ revSet N rev → (∀ q ∈ ps, q.col ≠ i.val) → u i = v i) :
    (ofList N p.row ⬝ᵥ u) + u ⟨p.col, hp.col_lt p hpm⟩ =
      (ofList N p.row ⬝ᵥ v) + v ⟨p.col, hp.col_lt p hpm⟩ := by
  let pi : Fin N := ⟨p.col, hp.col_lt p hpm⟩
  have split (w : BitString N) :
      (ofList N p.row ⬝ᵥ w) + w pi = ∑ i ∈ Finset.univ.erase pi, ofList N p.row i * w i := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ pi),
      show ofList N p.row pi = true from hp.diag_true p hpm, ← Bool.one_eq_true, one_mul,
      add_comm (w pi), add_assoc, Bool.add_eq_xor (w pi), Bool.xor_self, ← Bool.zero_eq_false,
      add_zero]
  rw [split u, split v]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hr : i ∈ revSet N rev
  · rw [show ofList N p.row i = false from hvan p hpm i hr]; simp [Bool.mul_eq_and]
  · by_cases hqp : ∃ q ∈ ps, q.col = i.val
    · obtain ⟨q, hqm, hqc⟩ := hqp
      have hpq : p.col ≠ q.col :=
        fun h => Finset.ne_of_mem_erase hi (Fin.ext (hqc.symm.trans h.symm))
      rw [show ofList N p.row i = false by
        simp only [ofList, ← hqc]; exact hp.off_false p hpm q hqm hpq]
      simp [Bool.mul_eq_and]
    · push Not at hqp; rw [huv i hr hqp]

private theorem completeFib_spec {N : ℕ} {rev : List (ℕ × Bool)} {ps : List PivotEq}
    (hp : IsRref N ps) (hvan : ∀ p ∈ ps, ∀ i ∈ revSet N rev, p.row.getD i.val false = false)
    (u : BitString N) :
    let r := ofList N (completeFib N rev ps (List.ofFn u))
    (∀ i ∈ revSet N rev, r i = revVal N rev i) ∧
    (∀ p ∈ ps, ofList N p.row ⬝ᵥ (r + revVal N rev) = p.rhs) := by
  intro r
  refine ⟨fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_revSet.mp hi)
    simp only [r, ofList, completeFib, revVal]
    rw [List.getD_map_range _ _ i.isLt, hb]; rfl, fun p hpm => ?_⟩
  let pi : Fin N := ⟨p.col, hp.col_lt p hpm⟩
  have hnot_pi : pi ∉ revSet N rev := fun hi => by
    have := hvan p hpm pi hi; rw [hp.diag_true p hpm] at this; exact Bool.noConfusion this
  have hfree : ∀ i : Fin N, i ∉ revSet N rev → (∀ q ∈ ps, q.col ≠ i.val) →
      (r + revVal N rev) i = u i := fun i hi hnp => by
    simp only [r, Pi.add_apply, revVal, revLookup_eq_none hi, Bool.add_eq_xor, Option.getD_none,
      Bool.xor_false]
    exact completeFib_free hi hnp u
  have hdot := dot_eq_of_eq_on_free hp hvan hpm hfree
  have hpiv : r pi = p.rhs + (ofList N p.row ⬝ᵥ u) + u pi := completeFib_pivot hp hvan hpm u
  rw [show (r + revVal N rev) pi = r pi by
      simp [Pi.add_apply, revVal, revLookup_eq_none hnot_pi, Bool.add_eq_xor], hpiv] at hdot
  simp only [Bool.add_eq_xor] at hdot
  generalize ofList N p.row ⬝ᵥ (r + revVal N rev) = a, p.rhs = b, ofList N p.row ⬝ᵥ u = c,
    u pi = d at hdot ⊢
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem completeFib_eq_iff {N : ℕ} {rev : List (ℕ × Bool)} {ps : List PivotEq}
    (hp : IsRref N ps) (hvan : ∀ p ∈ ps, ∀ i ∈ revSet N rev, p.row.getD i.val false = false)
    {r₀ : BitString N} (hr0 : ∀ i ∈ revSet N rev, r₀ i = revVal N rev i)
    (hsol : ∀ p ∈ ps, ofList N p.row ⬝ᵥ (r₀ + revVal N rev) = p.rhs) (u : BitString N) :
    ofList N (completeFib N rev ps (List.ofFn u)) = r₀ ↔
      ∀ i : Fin N, i ∉ revSet N rev → (∀ q ∈ ps, q.col ≠ i.val) → u i = r₀ i := by
  constructor
  · intro heq i hi hnp; rw [← completeFib_free hi hnp u, heq]
  · intro huv
    funext i
    by_cases hi : i ∈ revSet N rev
    · rw [(completeFib_spec hp hvan u).1 i hi, hr0 i hi]
    · by_cases hqp : ∃ q ∈ ps, q.col = i.val
      · obtain ⟨q, hqm, hqc⟩ := hqp
        have hiq : i = ⟨q.col, hp.col_lt q hqm⟩ := Fin.ext hqc.symm
        subst hiq
        have hdot0 : ofList N q.row ⬝ᵥ r₀ = ofList N q.row ⬝ᵥ (r₀ + revVal N rev) :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : j ∈ revSet N rev
            · rw [show ofList N q.row j = false from hvan q hqm j hj]; simp [Bool.mul_eq_and]
            · simp [Pi.add_apply, revVal, revLookup_eq_none hj, Bool.add_eq_xor]
        rw [completeFib_pivot hp hvan hqm u, add_assoc q.rhs,
          dot_eq_of_eq_on_free hp hvan hqm huv, ← add_assoc, hdot0, hsol q hqm, Bool.add_eq_xor,
          Bool.add_eq_xor, Bool.xor_self]
        cases r₀ ⟨q.col, hp.col_lt q hqm⟩ <;> rfl
      · push Not at hqp; rw [completeFib_free hi hqp u, huv i hi hqp]

private theorem eval_completeFib_eq_uniformOfFinset {N : ℕ} {rev : List (ℕ × Bool)}
    {ps : List PivotEq} (hp : IsRref N ps)
    (hvan : ∀ p ∈ ps, ∀ i ∈ revSet N rev, p.row.getD i.val false = false)
    (F : Finset (BitString N)) (hF : F.Nonempty)
    (hF_iff : ∀ r : BitString N, r ∈ F ↔
      (∀ i ∈ revSet N rev, r i = revVal N rev i) ∧
      (∀ p ∈ ps, ofList N p.row ⬝ᵥ (r + revVal N rev) = p.rhs)) :
    ((completeFib N rev ps <$> uniformBits N).eval).map (ofList N) =
      PMF.uniformOfFinset F hF := by
  classical
  let g : BitString N → BitString N := fun u => ofList N (completeFib N rev ps (List.ofFn u))
  have hlaw : ((completeFib N rev ps <$> uniformBits N).eval).map (ofList N) =
      (PMF.uniformOfFintype (BitString N)).map g := by
    simp [ProbComp.eval_map, eval_uniformBits, uniformList, PMF.map_comp, Function.comp_def, g]
  rw [hlaw]
  refine PMF.map_uniformOfFintype_eq_uniformOfFinset g F hF
    (fun u => (hF_iff _).mpr (completeFib_spec hp hvan u)) ?_
  refine ⟨(Finset.univ.filter fun u : BitString N =>
    ∀ i : Fin N, i ∉ revSet N rev → (∀ q ∈ ps, q.col ≠ i.val) → u i = false).card, fun r₀ hr₀ => ?_⟩
  obtain ⟨h0, hs0⟩ := (hF_iff r₀).mp hr₀
  refine Finset.card_bij (fun u _ => u + r₀) (fun u hu => ?_)
    (fun _ _ _ _ h => by simpa [BitString.add_cancel_right] using congrArg (· + r₀) h)
    (fun v hv => ⟨v + r₀, ?_, BitString.add_cancel_right v r₀⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro i hi hnp
    rw [Pi.add_apply, (completeFib_eq_iff hp hvan h0 hs0 u).mp hu i hi hnp, Bool.add_eq_xor,
      Bool.xor_self]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine (completeFib_eq_iff hp hvan h0 hs0 (v + r₀)).mpr fun i hi hnp => ?_
    rw [Pi.add_apply, hv i hi hnp, Bool.add_eq_xor, Bool.false_xor]

/-! ### `StringOT` branch matrix bridges and main theorems -/

private theorem branchMatBit_eq (b : Bool) (l M : ℕ) (seed : List Bool) (j : Fin l)
    (i : Fin (2 * l + M)) :
    branchMatBit b l M seed j.val i.val =
      branchMat b l M (block (ofList (l * M) seed)) j i := by
  dsimp only [branchMatBit, branchMat]
  by_cases h1 : i.val < l
  · simp [h1]
  · by_cases h2 : i.val < l + M
    · simp [h1, h2, block, ofList, finProdFinEquiv, Nat.add_comm]
    · simp [h1, h2]

private theorem ofList_branchMaskedRow (b : Bool) (l M : ℕ) (seed : List Bool)
    (rev : List (ℕ × Bool)) (j : Fin l) (x : BitString (2 * l + M)) :
    ofList (2 * l + M) (branchMaskedRow b l M seed rev j.val) ⬝ᵥ x =
      branchMat b l M (block (ofList (l * M) seed)) j ⬝ᵥ maskAt (revSet (2 * l + M) rev) x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ revSet (2 * l + M) rev
  · simp only [ofList, branchMaskedRow, maskAt_apply, hi, ↓reduceIte]
    rw [List.getD_map_range _ _ i.isLt, mem_revSet.mp hi]
    simp [Bool.mul_eq_and]
  · have hni : (rev.lookup i.val).isSome = false := Bool.eq_false_iff.mpr (mt mem_revSet.mpr hi)
    simp only [ofList, branchMaskedRow, maskAt_apply, hi, ↓reduceIte]
    rw [List.getD_map_range _ _ i.isLt, hni, ← branchMatBit_eq]; rfl

private theorem branchEqs_mem_iff (b : Bool) (l M : ℕ) (seed ct msg : List Bool)
    (rev : List (ℕ × Bool)) (r : BitString (2 * l + M))
    (hr : ∀ i ∈ revSet (2 * l + M) rev, r i = revVal (2 * l + M) rev i) :
    (∀ eq ∈ branchEqs b l M seed ct msg rev,
      ofList (2 * l + M) eq.1 ⬝ᵥ (r + revVal (2 * l + M) rev) = eq.2) ↔
    LinearHash.hash (branchMat b l M (block (ofList (l * M) seed))) r =
      ofList l ct + ofList l msg := by
  have hmask : maskAt (revSet (2 * l + M) rev) (r + revVal (2 * l + M) rev) =
      r + revVal (2 * l + M) rev := funext fun i => by
    by_cases hi : i ∈ revSet (2 * l + M) rev
    · simp [hi, Pi.add_apply, hr i hi, Bool.add_eq_xor]
    · simp [hi]
  have hvalS : (List.range (2 * l + M)).map (fun i => (rev.lookup i).getD false) =
      List.ofFn (revVal (2 * l + M) rev) :=
    List.map_range_eq_ofFn _ _
  have hfull (j : Fin l) :
      (List.range (2 * l + M)).map (fun i => branchMatBit b l M seed j.val i) =
        List.ofFn (branchMat b l M (block (ofList (l * M) seed)) j) :=
    (List.map_range_eq_ofFn _ _).trans (congrArg List.ofFn (funext (branchMatBit_eq b l M seed j)))
  constructor
  · intro h; funext j
    have hj := h _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
    dsimp only at hj
    rw [ofList_branchMaskedRow, hmask, hfull j, hvalS, listDot_ofFn, dotProduct_add] at hj
    simp only [LinearHash.hash, Pi.add_apply, ofList, Bool.add_eq_xor] at hj ⊢
    exact Bool.xor_left_inj.mp hj
  · intro h eq heq
    obtain ⟨jv, hjv, rfl⟩ := List.mem_map.mp heq
    let j : Fin l := ⟨jv, List.mem_range.mp hjv⟩
    have hj := congrFun h j
    dsimp only
    rw [show jv = j.val from rfl, ofList_branchMaskedRow, hmask, hfull j, hvalS, listDot_ofFn,
      dotProduct_add]
    simp only [LinearHash.hash, Pi.add_apply, ofList, Bool.add_eq_xor] at hj ⊢
    rw [hj]

private theorem branchEqs_len_vanish (b : Bool) (l M : ℕ) (seed ct msg : List Bool)
    (rev : List (ℕ × Bool)) :
    (∀ eq ∈ branchEqs b l M seed ct msg rev, eq.1.length = 2 * l + M) ∧
    (∀ i ∈ revSet (2 * l + M) rev,
      ∀ eq ∈ branchEqs b l M seed ct msg rev, eq.1.getD i.val false = false) := by
  refine ⟨fun eq heq => ?_, fun i hi eq heq => ?_⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp heq; simp [branchMaskedRow]
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp heq
    dsimp only [branchMaskedRow]
    rw [List.getD_map_range _ _ i.isLt, mem_revSet.mp hi]; rfl

private theorem insertEq_pivots_length_le (st : RrefState) (eq : List Bool × Bool) :
    (insertEq st eq).pivots.length ≤ st.pivots.length + 1 := by
  dsimp only [insertEq]
  cases firstTrueIdx (reduceEq st.pivots eq.1 eq.2).1 with
  | none => split_ifs <;> simp
  | some _ => simp

private theorem foldl_insertEq_pivots_length_le (eqs : List (List Bool × Bool)) :
    ∀ st : RrefState, (eqs.foldl insertEq st).pivots.length ≤ st.pivots.length + eqs.length := by
  induction eqs with
  | nil => intro st; simp
  | cons eq rest ih =>
    intro st
    have h1 := ih (insertEq st eq)
    have h2 := insertEq_pivots_length_le st eq
    simp only [List.foldl_cons, List.length_cons]; omega

private theorem foldl_insertEq_consistent_false (eqs : List (List Bool × Bool)) :
    ∀ st : RrefState, st.consistent = false → (eqs.foldl insertEq st).consistent = false := by
  induction eqs with
  | nil => intro _ h; exact h
  | cons eq rest ih =>
    intro st hst
    refine ih (insertEq st eq) ?_
    dsimp only [insertEq]
    cases firstTrueIdx (reduceEq st.pivots eq.1 eq.2).1 with
    | none => split_ifs <;> [rfl; exact hst]
    | some _ => exact hst

private theorem foldl_insertEq_consistent_of_full (eqs : List (List Bool × Bool)) :
    ∀ st : RrefState, st.consistent = true →
      (eqs.foldl insertEq st).pivots.length = st.pivots.length + eqs.length →
      (eqs.foldl insertEq st).consistent = true := by
  induction eqs with
  | nil => intro _ h _; exact h
  | cons eq rest ih =>
    intro st hst hlen
    simp only [List.foldl_cons, List.length_cons] at hlen ⊢
    have hrest := foldl_insertEq_pivots_length_le rest (insertEq st eq)
    have hstep := insertEq_pivots_length_le st eq
    have heq : (insertEq st eq).pivots.length = st.pivots.length + 1 := by omega
    refine ih (insertEq st eq) ?_ (by omega)
    dsimp only [insertEq] at heq ⊢
    cases hf : firstTrueIdx (reduceEq st.pivots eq.1 eq.2).1 with
    | none => rw [hf] at heq; split_ifs at heq <;> simp at heq
    | some _ => exact hst

private theorem reduceEq_fst_congr {ps₁ ps₂ : List PivotEq}
    (h : ps₁.map (fun p => (p.col, p.row)) = ps₂.map (fun p => (p.col, p.row)))
    (row : List Bool) (b₁ b₂ : Bool) :
    (reduceEq ps₁ row b₁).1 = (reduceEq ps₂ row b₂).1 := by
  induction ps₁ generalizing ps₂ row b₁ b₂ with
  | nil => cases ps₂ with | nil => rfl | cons _ _ => simp at h
  | cons p₁ tl₁ ih =>
    cases ps₂ with
    | nil => simp at h
    | cons p₂ tl₂ =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hc, hr⟩, htl⟩ := h
      simp only [reduceEq, List.foldl_cons, reduceStep, hc, hr]
      split_ifs <;> exact ih htl _ _ _

private theorem map_elimCol_shape (c : ℕ) (r : List Bool) (b₁ b₂ : Bool) :
    ∀ {ps₁ ps₂ : List PivotEq},
      ps₁.map (fun p => (p.col, p.row)) = ps₂.map (fun p => (p.col, p.row)) →
      (ps₁.map (elimCol c r b₁)).map (fun p => (p.col, p.row)) =
        (ps₂.map (elimCol c r b₂)).map (fun p => (p.col, p.row))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p₁ :: q₁, p₂ :: q₂, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨h1, h2⟩, hq⟩ := h
    exact ⟨by dsimp only [elimCol]; rw [h2]; split_ifs <;> simp [h1, h2],
      map_elimCol_shape c r b₁ b₂ hq⟩

private theorem foldl_insertEq_shape_congr :
    ∀ {eqs₁ eqs₂ : List (List Bool × Bool)}, eqs₁.map Prod.fst = eqs₂.map Prod.fst →
      ∀ {st₁ st₂ : RrefState},
        st₁.pivots.map (fun p => (p.col, p.row)) = st₂.pivots.map (fun p => (p.col, p.row)) →
        (eqs₁.foldl insertEq st₁).pivots.map (fun p => (p.col, p.row)) =
          (eqs₂.foldl insertEq st₂).pivots.map (fun p => (p.col, p.row))
  | [], [], _, _, _, hst => hst
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | e₁ :: t₁, e₂ :: t₂, h, st₁, st₂, hst => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨he, ht⟩ := h
    refine foldl_insertEq_shape_congr ht (st₁ := insertEq st₁ e₁) (st₂ := insertEq st₂ e₂) ?_
    have hr : (reduceEq st₁.pivots e₁.1 e₁.2).1 = (reduceEq st₂.pivots e₂.1 e₂.2).1 :=
      he ▸ reduceEq_fst_congr hst e₁.1 e₁.2 e₂.2
    dsimp only [insertEq]
    rw [← hr]
    cases firstTrueIdx (reduceEq st₁.pivots e₁.1 e₁.2).1 with
    | none => split_ifs <;> exact hst
    | some c =>
      simp only [List.map_cons, List.cons.injEq, true_and]
      exact map_elimCol_shape c _ _ _ hst

private theorem reduceEq_snd_of_zero_rhs {ps : List PivotEq}
    (hz : ∀ p ∈ ps, p.rhs = false) (row : List Bool) (rhs : Bool) :
    (reduceEq ps row rhs).2 = rhs := by
  induction ps generalizing row rhs with
  | nil => rfl
  | cons p tl ih =>
    have hpz := hz p List.mem_cons_self
    simp only [reduceEq, List.foldl_cons, reduceStep]
    split_ifs
    · change (reduceEq tl _ _).2 = rhs
      rw [ih (fun q hq => hz q (List.mem_cons_of_mem _ hq)), hpz, Bool.xor_false]
    · exact ih (fun q hq => hz q (List.mem_cons_of_mem _ hq)) row rhs

private theorem exists_inconsistent_of_lt_length (rows : List (List Bool)) :
    ∀ st : RrefState, (∀ p ∈ st.pivots, p.rhs = false) →
      ((rows.map (·, false)).foldl insertEq st).pivots.length < st.pivots.length + rows.length →
      ∃ ys : List Bool, ys.length = rows.length ∧
        ((rows.zip ys).foldl insertEq st).consistent = false := by
  induction rows with
  | nil => intro st _ h; simp at h
  | cons r rs ih =>
    intro st hzr hlt
    cases hf : firstTrueIdx (reduceEq st.pivots r false).1 with
    | none =>
      refine ⟨true :: List.replicate rs.length false, by simp, ?_⟩
      simp only [List.zip_cons_cons, List.foldl_cons]
      refine foldl_insertEq_consistent_false _ _ ?_
      dsimp only [insertEq]
      rw [← reduceEq_fst_congr rfl r false true, hf, reduceEq_snd_of_zero_rhs hzr]; rfl
    | some c =>
      have hlen' : (insertEq st (r, false)).pivots.length = st.pivots.length + 1 := by
        simp [insertEq, hf]
      have hzr' : ∀ p ∈ (insertEq st (r, false)).pivots, p.rhs = false := by
        intro p hp; simp only [insertEq, hf] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact reduceEq_snd_of_zero_rhs hzr r false
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          dsimp only [elimCol]; split_ifs
          · rw [hzr q hq, reduceEq_snd_of_zero_rhs hzr]; rfl
          · exact hzr q hq
      simp only [List.map_cons, List.foldl_cons, List.length_cons] at hlt
      obtain ⟨ys, hyl, hyc⟩ := ih (insertEq st (r, false)) hzr' (by omega)
      exact ⟨false :: ys, by simp [hyl], hyc⟩

/-- `isSurjWord b l M seed rev = true` iff the systematic branch matrix is surjective outside
`revSet (2 * l + M) rev`. -/
theorem isSurjWord_eq_true_iff (b : Bool) (l M : ℕ) (seed : List Bool) (rev : List (ℕ × Bool)) :
    isSurjWord b l M seed rev = true ↔
      IsSurjOn (branchMat b l M (block (ofList (l * M) seed))) (revSet (2 * l + M) rev) := by
  let rows := (List.range l).map (branchMaskedRow b l M seed rev)
  have hrlen : rows.length = l := by simp [rows]
  have hrowLen : ∀ r ∈ rows, r.length = 2 * l + M := fun r hr => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr; simp [branchMaskedRow]
  have hvan : ∀ i ∈ revSet (2 * l + M) rev, ∀ r ∈ rows, r.getD i.val false = false := by
    intro i hi r hr
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
    dsimp only [branchMaskedRow]
    rw [List.getD_map_range _ _ i.isLt, mem_revSet.mp hi]; rfl
  rw [show isSurjWord b l M seed rev = true ↔ (rref (rows.map (·, false))).pivots.length = l by
    simp [isSurjWord, rows, List.map_map, Function.comp_def]]
  constructor
  · intro hfull y
    let eqs := rows.zip (List.ofFn y)
    have hplen : (rref eqs).pivots.length = l := by
      have hs := congrArg List.length (foldl_insertEq_shape_congr
        (show eqs.map Prod.fst = (rows.map (·, false)).map Prod.fst by
          simp only [eqs, List.map_fst_zip (by simp [hrlen] : rows.length ≤ (List.ofFn y).length),
            List.map_map, Function.comp_def, List.map_id']) (st₁ := {}) (st₂ := {}) rfl)
      simp only [List.length_map] at hs; exact hs.trans hfull
    have hcons : (rref eqs).consistent = true :=
      foldl_insertEq_consistent_of_full eqs {} rfl (by simp [rref, eqs, hrlen] at hplen ⊢; omega)
    have heqsLen : ∀ eq ∈ eqs, eq.1.length = 2 * l + M := fun eq heq =>
      hrowLen eq.1 (List.of_mem_zip heq).1
    obtain ⟨hr, hsol⟩ := rref_spec heqsLen
    have hv := fun p hp i hi => foldl_insertEq_vanish eqs heqsLen
      (fun eq heq => hvan i hi eq.1 (List.of_mem_zip heq).1) {} (isRref_nil _)
      (fun _ h => nomatch h) p hp
    refine ⟨ofList (2 * l + M) (completeFib (2 * l + M) rev (rref eqs).pivots
        (List.ofFn (0 : BitString (2 * l + M)))) + revVal (2 * l + M) rev, funext fun j => ?_⟩
    have hmem : (branchMaskedRow b l M seed rev j.val, y j) ∈ eqs :=
      List.mem_iff_getElem.mpr ⟨j.val, by simp [eqs, hrlen], by simp [eqs, rows]⟩
    have hsat := ((hsol _).mp ⟨hcons, (completeFib_spec hr hv 0).2⟩) _ hmem
    rw [ofList_branchMaskedRow] at hsat
    exact hsat
  · intro hsurj
    by_contra hne
    have hle : (rref (rows.map (·, false))).pivots.length ≤ l := by
      simpa [rref, hrlen] using foldl_insertEq_pivots_length_le (rows.map (·, false)) {}
    obtain ⟨ys, hyl, hyc⟩ := exists_inconsistent_of_lt_length rows {} (fun _ h => nomatch h)
      (by simp only [List.length_nil, zero_add, hrlen]; exact Nat.lt_of_le_of_ne hle hne)
    obtain ⟨x, hx⟩ := hsurj (ofList l ys)
    have heqsLen : ∀ eq ∈ rows.zip ys, eq.1.length = 2 * l + M := fun eq heq =>
      hrowLen eq.1 (List.of_mem_zip heq).1
    have hsat : (rref (rows.zip ys)).SolSet (2 * l + M) x :=
      ((rref_spec heqsLen).2 x).mpr fun eq heq => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp heq
        have hjl : j < l := by simp [hrlen, hyl] at hj; omega
        simp only [rows, List.getElem_zip, List.getElem_map, List.getElem_range]
        have hjy : j < ys.length := by omega
        have hsat := (ofList_branchMaskedRow b l M seed rev ⟨j, hjl⟩ x).trans (congrFun hx ⟨j, hjl⟩)
        simpa only [ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy,
          Option.getD_some] using hsat
    exact Bool.noConfusion (hyc.symm.trans hsat.1)

/-- `rref (branchEqs b l M seed ct msg rev)` is consistent iff the corresponding `StringOT.fibSet`
is nonempty. -/
theorem rref_branchEqs_consistent_iff (b : Bool) (l M : ℕ) (seed ct msg : List Bool)
    (rev : List (ℕ × Bool)) :
    (rref (branchEqs b l M seed ct msg rev)).consistent = true ↔
      (fibSet (branchMat b l M (block (ofList (l * M) seed))) (revSet (2 * l + M) rev)
        (revVal (2 * l + M) rev) (ofList l ct + ofList l msg)).Nonempty := by
  obtain ⟨heqsLen, heqsVan⟩ := branchEqs_len_vanish b l M seed ct msg rev
  obtain ⟨hr, hsol⟩ := rref_spec heqsLen
  have hv := fun p hp i hi => foldl_insertEq_vanish _ heqsLen (heqsVan i hi) {} (isRref_nil _)
    (fun _ h => nomatch h) p hp
  constructor
  · intro hc
    let r := ofList (2 * l + M) (completeFib (2 * l + M) rev
      (rref (branchEqs b l M seed ct msg rev)).pivots (List.ofFn (0 : BitString (2 * l + M))))
    have hsp := completeFib_spec hr hv 0
    exact ⟨r, mem_fibSet.mpr ⟨hsp.1,
      (branchEqs_mem_iff b l M seed ct msg rev r hsp.1).mp ((hsol _).mp ⟨hc, hsp.2⟩)⟩⟩
  · rintro ⟨r, hr_mem⟩
    obtain ⟨hrev, hhash⟩ := mem_fibSet.mp hr_mem
    exact ((hsol (r + revVal (2 * l + M) rev)).mpr
      ((branchEqs_mem_iff b l M seed ct msg rev r hrev).mpr hhash)).1

/-- Mapping `ofList N` over `completeAff N rev <$> uniformBits N` yields
`PMF.uniformOfFinset (affSet (revSet N rev) (revVal N rev))`. -/
theorem eval_completeAff_map_ofList (N : ℕ) (rev : List (ℕ × Bool)) :
    ((completeAff N rev <$> uniformBits N).eval).map (ofList N) =
      PMF.uniformOfFinset (affSet (revSet N rev) (revVal N rev))
        (affSet_nonempty (revSet N rev) (revVal N rev)) := by
  have heq : completeAff N rev = completeFib N rev [] := funext fun u => by
    simp only [completeAff, completeFib, List.find?_nil, List.map_inj_left]
    intro a _; cases rev.lookup a <;> rfl
  rw [heq]
  exact eval_completeFib_eq_uniformOfFinset (isRref_nil N) (fun _ h => nomatch h)
    _ (affSet_nonempty _ _) fun r => by simp [affSet]

/-- When `rref (branchEqs ...)` is consistent, mapping `ofList N` over
`completeFib N rev st.pivots <$> uniformBits N` yields `PMF.uniformOfFinset (fibSet ...)`. -/
theorem eval_completeFib_map_ofList (b : Bool) (l M : ℕ) (seed ct msg : List Bool)
    (rev : List (ℕ × Bool))
    (hc : (rref (branchEqs b l M seed ct msg rev)).consistent = true) :
    ((completeFib (2 * l + M) rev (rref (branchEqs b l M seed ct msg rev)).pivots <$>
        uniformBits (2 * l + M)).eval).map (ofList (2 * l + M)) =
      PMF.uniformOfFinset
        (fibSet (branchMat b l M (block (ofList (l * M) seed))) (revSet (2 * l + M) rev)
          (revVal (2 * l + M) rev) (ofList l ct + ofList l msg))
        ((rref_branchEqs_consistent_iff b l M seed ct msg rev).mp hc) := by
  obtain ⟨heqsLen, heqsVan⟩ := branchEqs_len_vanish b l M seed ct msg rev
  obtain ⟨hr, hsol⟩ := rref_spec heqsLen
  have hv := fun p hp i hi => foldl_insertEq_vanish _ heqsLen (heqsVan i hi) {} (isRref_nil _)
    (fun _ h => nomatch h) p hp
  refine eval_completeFib_eq_uniformOfFinset hr hv _ _ fun r => ?_
  rw [mem_fibSet]
  refine and_congr_right fun hrev => ?_
  rw [← branchEqs_mem_iff b l M seed ct msg rev r hrev, ← hsol, RrefState.SolSet, hc, eq_self,
    true_and]

end Cslib.Crypto.Protocols.UC.StringOTSimWord.Internal

end
