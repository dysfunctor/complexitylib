/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time–space lower bounds for finite-field matrix multiplication

This module proves unconditional `T · S = Ω(n³)` time–space lower bounds (uniformly
`n² · p ≤ C · T · S` for multiplying an `n × n` matrix by an `n × p` matrix) over every finite
field `F` (including `ZMod 2`), reusing the canonical
`Cslib.BranchingPrograms.MultiOutputBranchingProgram` model and native `Turing.MultiTapeTM`
compilation (`Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`) from
`CslibFrontier.Computability.BranchingProgram.BorodinCookSorting` ([BorodinCook1982]), following
the rank-independence and branching-program phase-counting framework of [Grigoriev1976],
[Yesha1984], and [Abrahamson1991].

## Scope

* **All-field arbitrary-order labeled branching programs**: every `MultiOutputBranchingProgram`
  over a finite field `F` (`q := Fintype.card F`) emitting labeled pairs `((i, j), (A * B) i j)`
  in arbitrary input-dependent order obeys `n ^ 2 * p ≤ 96 * T * Nat.clog q P.size` for all
  `n, p : ℕ` (and `n ^ 3 ≤ 96 * T * Nat.clog q P.size` for `p = n`), with no upper bound on `S`.
* **Totally regular matrix sharpening**: for any totally regular `n × n` matrix `A` over a finite
  field `F` (in particular, explicit Cauchy matrices `Matrix.cauchyNat (ZMod q) n` for prime
  `q ≥ 2 * n` via `Matrix.isTotallyRegular_cauchyNat_zmod`, [Valiant1977], [Yesha1984]), the
  constant sharpens to `12` (`n ^ 2 * p ≤ 12 * T * Nat.clog q P.size`) with no probabilistic
  matrix selection.
* **All-field unlabeled ordered streams and native `Turing.MultiTapeTM`**: sequential row-major
  output obeys `n ^ 2 * p ≤ 144 * T * Nat.clog q P.size` (with the phase-offset term absorbed via
  `evalTime_lt_size`), lowering directly to native binary `Turing.MultiTapeTM` computing `ZMod 2`
  `n × n` matrix multiplication (`n ^ 3 ≤ 144 * T * S`, in both `BoundedStorage`-card and explicit
  linear-space-parameter forms).
* **Matching streaming upper bound**: `exists_schoolbook_matMul_program` realizes `n × n`
  matrix multiplication over any finite semiring `F` in `T = 2 * n ^ 3` queries and DAG size
  `1 + n ^ 3 * (q + q ^ 2)` (`n ≥ 1`, and `T = 0`, `size = 1` at `n = 0`).
* **Randomized labeled programs with finite coins**: an original generalization
  (`fixedMatMul_labeled_phase_bound_of_success`,
  `matMul_labeled_rect_timeSpace_lower_bound_of_randomized`) extends the arbitrary-order
  `n ^ 2 * p ≤ 96 * T * Nat.clog |F| M` lower bound (for all `n, p : ℕ`) to finite-coin
  families whose size `M`, time `T`, and exact labeled-product correctness hold jointly on
  strictly more than `1 / |F|` of the coins for every input. Integer/real arithmetic
  straight-line programs and red-blue pebbling I/O bounds are outside scope.

## Main definitions

* `Cslib.BranchingPrograms.HasSubmatrixRankProperty`: division-free `(h, c)`-submatrix rank
  property (`|E| ≤ c * rank(A[E, U])` whenever `n - h ≤ |U|`).
* `Cslib.BranchingPrograms.matPairInput`, `Cslib.BranchingPrograms.rowMajorList`: canonical input
  pairing and row-major output stream.
* `Cslib.BranchingPrograms.encodeMatPair`, `Cslib.BranchingPrograms.encodeMatBits`: flat binary
  encodings of `ZMod 2` matrix pairs (`2 * n * n` bits) and products (`n * p` bits).

## Main results

* `Cslib.BranchingPrograms.hasSubmatrixRankProperty_of_isTotallyRegular`: totally regular matrices
  satisfy `HasSubmatrixRankProperty (n / 2) 2`.
* `Cslib.BranchingPrograms.exists_hasSubmatrixRankProperty`: for every finite field `F` and every
  `n ≥ 24`, existence of `A : Matrix (Fin n) (Fin n) F` with `HasSubmatrixRankProperty (n / 8) 5`.
* `Cslib.BranchingPrograms.fixedMatMul_labeled_phase_bound`,
  `Cslib.BranchingPrograms.matMul_labeled_rect_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.matMul_labeled_timeSpace_lower_bound`: arbitrary-order labeled `q`-way
  branching-program lower bounds (`C = 96`).
* `Cslib.BranchingPrograms.fixedMatMul_labeled_phase_bound_of_success`,
  `Cslib.BranchingPrograms.matMul_labeled_rect_timeSpace_lower_bound_of_randomized`: original
  success-set phase bound and all-field finite-coin randomized `T · S = Ω(n² · p)` lower bound
  (`C = 96`) above the sharp `1 / |F|` success threshold.
* `Cslib.BranchingPrograms.fixedMatMul_labeled_timeSpace_lower_bound_of_isTotallyRegular`:
  sharpened fixed-matrix bound (`C = 12`) for any totally regular matrix over a finite field `F`.
* `Cslib.BranchingPrograms.matMul_ordered_rect_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.matMul_ordered_timeSpace_lower_bound`: unlabeled ordered row-major
  stream bounds (`C = 144`).
* `Cslib.BranchingPrograms.exists_schoolbook_matMul_program`: matching schoolbook streaming
  upper bound.
* `Turing.MultiTapeTM.matMul_timeSpace_lower_bound`,
  `Turing.MultiTapeTM.matMul_linearSpace_lower_bound`: native `MultiTapeTM` write-only `ZMod 2`
  matrix-multiplication lower bounds (`C = 144`).

## References

* [K. R. Abrahamson, *Time-space tradeoffs for algebraic problems on general sequential
  machines*][Abrahamson1991]
* [A. Borodin, S. A. Cook, *A Time-Space Tradeoff for Sorting on a General Sequential Model of
  Computation*][BorodinCook1982]
* [D. Yu. Grigoriev, *An application of separability and independence notions for proving lower
  bounds of circuit complexity*][Grigoriev1976]
* [L. G. Valiant, *Graph-Theoretic Arguments in Low-Level Complexity*][Valiant1977]
* [Y. Yesha, *Time-space tradeoffs for matrix multiplication and the discrete Fourier transform on
  any general sequential random-access computer*][Yesha1984]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix
open scoped BigOperators

/-! ### 1. Encodings and the `(h, c)`-submatrix rank property -/

/-- Pair two matrices `A : n × n` and `B : n × p` as a function on the disjoint sum of indices. -/
def matPairInput {n p : ℕ} {α : Type*}
    (A : Matrix (Fin n) (Fin n) α) (B : Matrix (Fin n) (Fin p) α) :
    (Fin n × Fin n) ⊕ (Fin n × Fin p) → α
  | .inl (i, k) => A i k
  | .inr (k, j) => B k j

/-- Unfolding lemma for `matPairInput` on left coordinates. -/
@[simp]
theorem matPairInput_inl {n p : ℕ} {α : Type*}
    (A : Matrix (Fin n) (Fin n) α) (B : Matrix (Fin n) (Fin p) α) (i k : Fin n) :
    matPairInput A B (.inl (i, k)) = A i k := by rfl

/-- Unfolding lemma for `matPairInput` on right coordinates. -/
@[simp]
theorem matPairInput_inr {n p : ℕ} {α : Type*}
    (A : Matrix (Fin n) (Fin n) α) (B : Matrix (Fin n) (Fin p) α) (k : Fin n) (j : Fin p) :
    matPairInput A B (.inr (k, j)) = B k j := by rfl

/-- Row-major flattening of an `n × p` matrix into a list of length `n * p`. -/
def rowMajorList {n p : ℕ} {α : Type*} (C : Matrix (Fin n) (Fin p) α) : List α :=
  (List.finRange n).flatMap fun i => (List.finRange p).map fun j => C i j

/-- Unfolding lemma for `rowMajorList`. -/
theorem rowMajorList_eq {n p : ℕ} {α : Type*} (C : Matrix (Fin n) (Fin p) α) :
    rowMajorList C =
      (List.finRange n).flatMap fun i => (List.finRange p).map fun j => C i j := by rfl

/-- Length of `rowMajorList`. -/
@[simp]
theorem length_rowMajorList {n p : ℕ} {α : Type*} (C : Matrix (Fin n) (Fin p) α) :
    (rowMajorList C).length = n * p := by
  simp [rowMajorList, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate]

/-- Entrywise lookup of `rowMajorList` at flat index `idx < n * p`. -/
theorem getElem_rowMajorList {n p : ℕ} {α : Type*} (C : Matrix (Fin n) (Fin p) α)
    (idx : ℕ) (hidx : idx < n * p) :
    (rowMajorList C)[idx]'(by rw [length_rowMajorList]; exact hidx) =
      C ⟨idx / p, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)⟩
        ⟨idx % p, Nat.mod_lt idx (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hidx))⟩ := by
  have hp : 0 < p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hidx)
  have haux : ∀ (l : List (Fin n)) (k : ℕ) (hk : k < l.length * p),
      (l.flatMap fun i => (List.finRange p).map fun j => C i j)[k]'(by
          simp [List.length_flatMap, List.length_map, List.length_finRange,
            List.map_const', List.sum_replicate, hk]) =
        C (l[k / p]'(Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)))
          ⟨k % p, Nat.mod_lt k hp⟩ := by
    intro l
    induction l with
    | nil =>
      intro k hk
      simp at hk
    | cons a as ih =>
      intro k hk
      simp only [List.flatMap_cons]
      by_cases hkp : k < p
      · rw [List.getElem_append_left (by simp [List.length_map, List.length_finRange, hkp])]
        simp [Nat.div_eq_of_lt hkp, Nat.mod_eq_of_lt hkp]
      · have hlen : ((List.finRange p).map fun j => C a j).length = p := by
          simp [List.length_map, List.length_finRange]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen]
        have hk' : k - p < as.length * p := by
          simp only [List.length_cons, add_mul, one_mul] at hk
          omega
        rw [ih (k - p) hk']
        have hdiv : k / p = (k - p) / p + 1 := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : p ≤ k)]
          rw [Nat.add_div_right _ hp]
        have hmod : (k - p) % p = k % p := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : p ≤ k)]
          rw [Nat.add_mod_right]
        simp [hdiv, hmod]
  simpa [rowMajorList, List.getElem_finRange] using haux (List.finRange n) idx
    (by simpa [List.length_finRange] using hidx)

/-- Flat row-major binary encoding of a `ZMod 2` matrix (`n * p` bits). -/
def encodeMatBits {n p : ℕ} (C : Matrix (Fin n) (Fin p) (ZMod 2)) : List Bool :=
  (rowMajorList C).map fun c => Cslib.BitString.bitEquiv c

/-- Unfolding lemma for `encodeMatBits`. -/
theorem encodeMatBits_eq {n p : ℕ} (C : Matrix (Fin n) (Fin p) (ZMod 2)) :
    encodeMatBits C = (rowMajorList C).map fun c => decide (c = 1) := by rfl

/-- Length of `encodeMatBits`. -/
@[simp]
theorem length_encodeMatBits {n p : ℕ} (C : Matrix (Fin n) (Fin p) (ZMod 2)) :
    (encodeMatBits C).length = n * p := by
  simp [encodeMatBits, length_rowMajorList]

/-- Flat row-major binary encoding of a pair `(A, B)` of `n × n` `ZMod 2` matrices
(`2 * n * n` bits: `A` followed by `B`). -/
def encodeMatPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) : List Bool :=
  encodeMatBits A ++ encodeMatBits B

/-- Unfolding lemma for `encodeMatPair`. -/
theorem encodeMatPair_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    encodeMatPair A B = encodeMatBits A ++ encodeMatBits B := by rfl

/-- Division-free `(h, c)`-submatrix rank property: removing at most `h` columns leaves every row
subset `E` with `E.card ≤ c * rank(A[E, U])` ([Grigoriev1976], [Abrahamson1991]). -/
def HasSubmatrixRankProperty {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (h c : ℕ) : Prop :=
  ∀ (E U : Finset (Fin n)), n - h ≤ U.card →
    E.card ≤ c * (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank

/-- Unfolding lemma for `HasSubmatrixRankProperty`. -/
theorem hasSubmatrixRankProperty_iff {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (h c : ℕ) :
    HasSubmatrixRankProperty A h c ↔
      ∀ (E U : Finset (Fin n)), n - h ≤ U.card →
        E.card ≤ c * (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank := by
  rfl

private theorem rank_submatrix_mono {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) {E₁ E₂ U₁ U₂ : Finset (Fin n)}
    (hE : E₁ ⊆ E₂) (hU : U₁ ⊆ U₂) :
    (A.submatrix (fun i : E₁ => i.val) (fun k : U₁ => k.val)).rank ≤
      (A.submatrix (fun i : E₂ => i.val) (fun k : U₂ => k.val)).rank := by
  have heq : A.submatrix (fun i : E₁ => i.val) (fun k : U₁ => k.val) =
      (A.submatrix (fun i : E₂ => i.val) (fun k : U₂ => k.val)).submatrix
        (fun i : E₁ => ⟨i.val, hE i.property⟩) (fun k : U₁ => ⟨k.val, hU k.property⟩) := rfl
  rw [heq]
  exact Matrix.rank_submatrix_le _ _ _

/-- Every totally regular `n × n` matrix satisfies `HasSubmatrixRankProperty (n / 2) 2`. -/
theorem hasSubmatrixRankProperty_of_isTotallyRegular {n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hA : A.IsTotallyRegular) :
    HasSubmatrixRankProperty A (n / 2) 2 := by
  classical
  intro E U hU
  set r := min E.card U.card
  obtain ⟨E', hE'E, hE'c⟩ := Finset.exists_subset_card_eq (min_le_left E.card U.card)
  obtain ⟨U', hU'U, hU'c⟩ := Finset.exists_subset_card_eq (min_le_right E.card U.card)
  let eE : Fin r ≃ E' := (Fintype.equivFinOfCardEq ((Fintype.card_coe E').trans hE'c)).symm
  let eU : Fin r ≃ U' := (Fintype.equivFinOfCardEq ((Fintype.card_coe U').trans hU'c)).symm
  let M : Matrix (Fin r) (Fin r) F := A.submatrix (fun i => (eE i).val) (fun k => (eU k).val)
  have hdet : M.det ≠ 0 :=
    hA r (fun i => (eE i).val) (fun k => (eU k).val)
      (Subtype.val_injective.comp eE.injective) (Subtype.val_injective.comp eU.injective)
  have hinj : Function.Injective M.mulVecLin := fun x y hxy =>
    sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet
      (by rw [← Matrix.mulVecLin_apply, map_sub, hxy, sub_self]))
  have hrankM : M.rank = r := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun]
  have hr_le : r ≤ (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank := by
    calc r = M.rank := hrankM.symm
      _ ≤ (A.submatrix (fun i : E' => i.val) (fun k : U' => k.val)).rank :=
          Matrix.rank_submatrix_le (A.submatrix (fun i : E' => i.val) (fun k : U' => k.val)) eE eU
      _ ≤ (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank :=
          rank_submatrix_mono A hE'E hU'U
  have hEn : E.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ E
  have : E.card ≤ 2 * r := by omega
  exact this.trans (Nat.mul_le_mul_left 2 hr_le)

/-! ### 2. All-finite-field probabilistic existence of `(n / 8, 5)`-rank matrices -/

private theorem card_matrix_fin_eq {r s : ℕ} {F : Type*} [Fintype F] :
    Fintype.card (Matrix (Fin r) (Fin s) F) = Fintype.card F ^ (r * s) := by
  change Fintype.card (Fin r → Fin s → F) = _
  simp [Fintype.card_fin, ← pow_mul, mul_comm]

/-- Factorization upper bound: at most `|F| ^ (k * (r + s))` matrices of size `r × s` have rank
at most `k`. -/
private theorem card_matrix_rank_le {F : Type*} [Field F] [Fintype F]
    (r s k : ℕ) :
    (Finset.univ.filter fun M : Matrix (Fin r) (Fin s) F => M.rank ≤ k).card ≤
      (Fintype.card F) ^ (k * (r + s)) := by
  classical
  let mulPair : Matrix (Fin r) (Fin k) F × Matrix (Fin k) (Fin s) F →
      Matrix (Fin r) (Fin s) F := fun p => p.1 * p.2
  have hsub : (Finset.univ.filter fun M : Matrix (Fin r) (Fin s) F => M.rank ≤ k) ⊆
      Finset.univ.image mulPair := by
    intro M hM
    have hrk : Module.finrank F (LinearMap.range M.mulVecLin) ≤ k := by
      rw [Matrix.finrank_range_mulVecLin]
      exact (Finset.mem_filter.mp hM).2
    let d := Module.finrank F (LinearMap.range M.mulVecLin)
    let b := Module.finBasis F (LinearMap.range M.mulVecLin)
    let L : Matrix (Fin r) (Fin k) F := fun i l =>
      if h : l.val < d then (b ⟨l.val, h⟩).val i else 0
    have hcol (j : Fin s) : M.col j ∈ LinearMap.range M.mulVecLin :=
      ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.col_apply]⟩
    let R : Matrix (Fin k) (Fin s) F := fun l j =>
      if h : l.val < d then b.repr ⟨M.col j, hcol j⟩ ⟨l.val, h⟩ else 0
    refine Finset.mem_image.mpr ⟨(L, R), Finset.mem_univ _, ?_⟩
    ext i j
    simp only [mulPair, Matrix.mul_apply, L, R]
    have hsum := congrFun (congrArg Subtype.val (b.sum_repr ⟨M.col j, hcol j⟩)) i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hsum
    rw [← hsum]
    have hsplit : ∀ l : Fin k,
        (if h : l.val < d then (b ⟨l.val, h⟩).val i else 0) *
          (if h : l.val < d then b.repr ⟨M.col j, hcol j⟩ ⟨l.val, h⟩ else 0) =
        if l.val < d then
          (if h : l.val < d then b.repr ⟨M.col j, hcol j⟩ ⟨l.val, h⟩ * (b ⟨l.val, h⟩).val i else 0)
        else 0 := fun l => by by_cases h : l.val < d <;> simp [h, mul_comm]
    simp_rw [hsplit, ← Finset.sum_filter]
    refine Finset.sum_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun l₁ _ l₂ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      (fun l _ => ⟨⟨l.val, lt_of_lt_of_le l.isLt hrk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
      (fun l hl => by
        have hlt : l.val < d := (Finset.mem_filter.mp hl).2
        simp [hlt])
  calc (Finset.univ.filter fun M : Matrix (Fin r) (Fin s) F => M.rank ≤ k).card
      ≤ (Finset.univ.image mulPair).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Matrix (Fin r) (Fin k) F × Matrix (Fin k) (Fin s) F)).card :=
        Finset.card_image_le
    _ = (Fintype.card F) ^ (r * k) * (Fintype.card F) ^ (k * s) := by
        rw [Finset.card_univ, Fintype.card_prod, card_matrix_fin_eq, card_matrix_fin_eq]
    _ = (Fintype.card F) ^ (k * (r + s)) := by
        rw [← pow_add]
        congr 1
        ring

private noncomputable def splitSubmatrixEquiv {F : Type*} {n : ℕ} (E U : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) F ≃
      Matrix (Fin E.card) (Fin U.card) F × ({p : Fin n × Fin n // ¬ (p.1 ∈ E ∧ p.2 ∈ U)} → F) :=
  open scoped Classical in
  let eE : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  { toFun := fun A =>
      (A.submatrix (fun i => (eE i).val) (fun j => (eU j).val), fun p => A p.val.1 p.val.2)
    invFun := fun ⟨M, g⟩ i j =>
      if h : i ∈ E ∧ j ∈ U then M (eE.symm ⟨i, h.1⟩) (eU.symm ⟨j, h.2⟩)
      else g ⟨(i, j), h⟩
    left_inv := fun A => by
      ext i j
      dsimp only
      split_ifs <;> simp
    right_inv := fun ⟨M, g⟩ => by
      ext i j
      · change (if h : (eE i).val ∈ E ∧ (eU j).val ∈ U then
            M (eE.symm ⟨(eE i).val, h.1⟩) (eU.symm ⟨(eU j).val, h.2⟩)
          else g ⟨((eE i).val, (eU j).val), h⟩) = M i j
        rw [dite_eq_left ⟨(eE i).property, (eU j).property⟩]
        simp
      · simp [i.property] }

private theorem card_submatrix_rank_le {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (E U : Finset (Fin n)) (k : ℕ) :
    (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F =>
        (A.submatrix (fun i : E => i.val) (fun j : U => j.val)).rank ≤ k).card ≤
      (Fintype.card F) ^ (k * (E.card + U.card)) *
        (Fintype.card F) ^ (n * n - E.card * U.card) := by
  classical
  let outIdx := {p : Fin n × Fin n // ¬ (p.1 ∈ E ∧ p.2 ∈ U)}
  let eE : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let splitEquiv := splitSubmatrixEquiv (F := F) E U
  have hout : Fintype.card outIdx = n * n - E.card * U.card := by
    rw [Fintype.card_subtype_compl]
    have hcard_in : Fintype.card {p : Fin n × Fin n // p.1 ∈ E ∧ p.2 ∈ U} = E.card * U.card := by
      rw [← Finset.card_product E U, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_product.mpr hp⟩
          invFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_product.mp hp⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard_in, Fintype.card_prod, Fintype.card_fin]
  have hrank_eq (A : Matrix (Fin n) (Fin n) F) :
      (A.submatrix (fun i : E => i.val) (fun j : U => j.val)).rank =
        (A.submatrix (fun i => (eE i).val) (fun j => (eU j).val)).rank :=
    (Matrix.rank_submatrix _ eE eU).symm
  let low := Finset.univ.filter fun M : Matrix (Fin E.card) (Fin U.card) F => M.rank ≤ k
  have hcard_eq :
      (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F =>
          (A.submatrix (fun i : E => i.val) (fun j : U => j.val)).rank ≤ k).card =
        (low ×ˢ (Finset.univ : Finset (outIdx → F))).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨A, hA⟩ => ⟨splitEquiv A, by
          simp only [Finset.mem_product, Finset.mem_univ, and_true, low, Finset.mem_filter,
            true_and]
          change (A.submatrix (fun i => (eE i).val) (fun j => (eU j).val)).rank ≤ k
          rw [← hrank_eq A]
          exact (Finset.mem_filter.mp hA).2⟩
        invFun := fun ⟨p, hp⟩ => ⟨splitEquiv.symm p, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrank_eq]
          have h1 : ((splitEquiv.symm p).submatrix
              (fun i => (eE i).val) (fun j => (eU j).val)) = p.1 :=
            congrArg Prod.fst (splitEquiv.apply_symm_apply p)
          rw [h1]
          exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2⟩
        left_inv := fun ⟨A, _⟩ => Subtype.ext (splitEquiv.symm_apply_apply A)
        right_inv := fun ⟨p, _⟩ => Subtype.ext (splitEquiv.apply_symm_apply p) }
  rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun, hout]
  exact Nat.mul_le_mul_right _ (card_matrix_rank_le E.card U.card k)

private theorem choose_div_eight_le_rpow (n : ℕ) :
    (n.choose (n / 8) : ℝ) ≤ (2 : ℝ) ^ (5 * (n : ℝ) / 8) := by
  have hsum : (n.choose (n / 8) : ℝ) ≤
      ∑ j ∈ Finset.range (n / 8 + 1), (n.choose j : ℝ) :=
    Finset.single_le_sum (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hgf := Cslib.sum_choose_le_exp_mul_pow n (n / 8) 8 (by norm_num)
  have ht_le : ((n / 8 : ℕ) : ℝ) ≤ (n : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le n 8)
  have hexp_eq : Real.exp ((n : ℝ) / 8) = (Real.exp 1) ^ ((n : ℝ) / 8) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  have h8 : (8 : ℝ) ^ (n / 8) ≤ (8 : ℝ) ^ ((n : ℝ) / 8) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_le
  have hbase : Real.exp 1 * 8 ≤ (2 : ℝ) ^ (5 : ℝ) := by
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    norm_num
    linarith
  calc (n.choose (n / 8) : ℝ)
      ≤ Real.exp ((n : ℝ) / 8) * (8 : ℝ) ^ (n / 8) := hsum.trans hgf
    _ ≤ (Real.exp 1) ^ ((n : ℝ) / 8) * (8 : ℝ) ^ ((n : ℝ) / 8) := by
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = (Real.exp 1 * 8) ^ ((n : ℝ) / 8) :=
        (Real.mul_rpow (Real.exp_pos 1).le (by norm_num)).symm
    _ ≤ ((2 : ℝ) ^ (5 : ℝ)) ^ ((n : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = (2 : ℝ) ^ (5 * (n : ℝ) / 8) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1
        ring

private theorem pow_inv_le_two_rpow {q : ℕ} (hq2 : 2 ≤ q) (m : ℕ) :
    ((q : ℝ) ^ m)⁻¹ ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
  have h2q : (2 : ℝ) ^ m ≤ (q : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq2) m
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  exact inv_anti₀ (by positivity) h2q

private theorem seven_eighths_le_sub_div_eight (n : ℕ) :
    7 * (n : ℝ) / 8 ≤ ((n - n / 8 : ℕ) : ℝ) := by
  have ht_le : ((n / 8 : ℕ) : ℝ) ≤ (n : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le n 8)
  have hsub : ((n - n / 8 : ℕ) : ℝ) = (n : ℝ) - ((n / 8 : ℕ) : ℝ) :=
    Nat.cast_sub (Nat.div_le_self n 8)
  linarith

private theorem pow4_lt_two_pow {m : ℕ} (hm : 24 ≤ m) : (2 * m) ^ 4 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hm' : (24 : ℤ) ≤ m := by exact_mod_cast hm
    have hstep4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
      have h1 : (474 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 4) - 6 := by nlinarith
      have h2 : (474 : ℤ) * (m : ℤ) ^ 2 ≤
          (m : ℤ) ^ 4 - 4 * (m : ℤ) ^ 3 - 6 * (m : ℤ) ^ 2 := by
        nlinarith [sq_nonneg (m : ℤ)]
      have h3 : 4 * (m : ℤ) + 1 ≤ 474 * (m : ℤ) ^ 2 := by nlinarith
      exact_mod_cast (by linarith : ((m : ℤ) + 1) ^ 4 ≤ 2 * (m : ℤ) ^ 4)
    calc (2 * (m + 1)) ^ 4 = 16 * (m + 1) ^ 4 := by ring
      _ ≤ 16 * (2 * m ^ 4) := Nat.mul_le_mul_left 16 hstep4
      _ = 2 * (2 * m) ^ 4 := by ring
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih two_pos
      _ = 2 ^ (m + 1) := by rw [pow_succ']

private noncomputable def badRowSet (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Finset (Matrix (Fin n) (Fin n) F) :=
  open scoped Classical in
  (Finset.univ : Finset (Fin n)).biUnion fun i =>
    ((Finset.univ : Finset (Fin n)).powersetCard (n - n / 8)).biUnion fun U =>
      Finset.univ.filter fun A =>
        (A.submatrix (fun a : ({i} : Finset (Fin n)) => a.val) (fun b : U => b.val)).rank ≤ 0

private noncomputable def badHighSet (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Finset (Matrix (Fin n) (Fin n) F) :=
  open scoped Classical in
  ((Finset.univ : Finset (Finset (Fin n))).filter fun E => 5 ≤ E.card ∧ E.card ≤ n - n / 8).biUnion
    fun E =>
      ((Finset.univ : Finset (Fin n)).powersetCard (n - n / 8)).biUnion fun U =>
        Finset.univ.filter fun A =>
          (A.submatrix (fun a : E => a.val) (fun b : U => b.val)).rank ≤ (E.card - 1) / 4

private theorem card_badRowSet_div_lt {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 24 ≤ n) :
    ((badRowSet n F).card : ℝ) / (Fintype.card F : ℝ) ^ (n * n) < 1 / 2 := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (n * n) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  set t := n / 8
  set s := n - t
  have hle : (badRowSet n F).card ≤ n * n.choose s * q ^ (n * n - s) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i : Fin n, _ ≤ ∑ _i : Fin n, (n.choose s * q ^ (n * n - s)) := by
          refine Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard s, q ^ (n * n - s) := by
                refine Finset.sum_le_sum fun U hU => ?_
                have hUc := (Finset.mem_powersetCard.mp hU).2
                simpa [hUc] using card_submatrix_rank_le (F := F) {i} U 0
            _ = n.choose s * q ^ (n * n - s) := by
                simp [Finset.card_powersetCard, Fintype.card_fin]
      _ = n * (n.choose s * q ^ (n * n - s)) := by simp
      _ = n * n.choose s * q ^ (n * n - s) := by ring
  have hdiv_eq : ((q : ℝ) ^ (n * n - s)) / (q : ℝ) ^ (n * n) = ((q : ℝ) ^ s)⁻¹ := by
    have hsn : s ≤ n * n := (Nat.sub_le n t).trans (Nat.le_mul_self n)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have : (q : ℝ) ^ (n * n) = (q : ℝ) ^ (n * n - s) * (q : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsn]
    rw [this, div_mul_eq_div_div, div_self (by positivity), one_div]
  have hstep : ((badRowSet n F).card : ℝ) / (q : ℝ) ^ (n * n) ≤
      (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 4) := by
    have hs_ge := seven_eighths_le_sub_div_eight n
    calc ((badRowSet n F).card : ℝ) / (q : ℝ) ^ (n * n)
        ≤ ((n : ℝ) * (n.choose t : ℝ)) * (((q : ℝ) ^ (n * n - s)) / (q : ℝ) ^ (n * n)) := by
          rw [← Nat.choose_symm (Nat.div_le_self n 8), ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hden_pos.le
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (5 * (n : ℝ) / 8) * (2 : ℝ) ^ (-(s : ℝ)) := by
          rw [hdiv_eq]
          gcongr
          · exact choose_div_eight_le_rpow n
          · exact pow_inv_le_two_rpow hq2 s
      _ = (n : ℝ) * (2 : ℝ) ^ (5 * (n : ℝ) / 8 - (s : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add two_pos, ← sub_eq_add_neg]
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 4) := by
          gcongr
          · norm_num
          · linarith
  refine hstep.trans_lt ?_
  have h4 : (2 * (n : ℝ)) ^ 4 < (2 : ℝ) ^ n := by exact_mod_cast pow4_lt_two_pow hn
  have h2n : 2 * (n : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 4) := by
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ (by positivity) hge 4
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at hpow
    have hexp : (n : ℝ) / 4 * (4 : ℕ) = (n : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast] at hpow
    linarith
  rw [neg_div, Real.rpow_neg (by norm_num), ← div_eq_mul_inv,
    div_lt_div_iff₀ (by positivity) two_pos]
  linarith

private theorem card_badHigh_pair_div_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (E : Finset (Fin n)) (hE5 : 5 ≤ E.card) (hEs : E.card ≤ n - n / 8)
    (U : Finset (Fin n)) (hUs : U.card = n - n / 8) :
    ((Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F =>
        (A.submatrix (fun a : E => a.val) (fun b : U => b.val)).rank ≤ (E.card - 1) / 4).card :
        ℝ) / (Fintype.card F : ℝ) ^ (n * n) ≤
      (2 : ℝ) ^ (-(35 * (n : ℝ) / 16)) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (n * n) := by positivity
  set s := n - n / 8
  set r := E.card
  set k := (r - 1) / 4
  have h4k : 4 * k ≤ r := by omega
  have h2diff : r * s ≤ 2 * (r * s - k * (r + s)) := by
    have hle1 : 2 * (k * (r + s)) ≤ r * s := by nlinarith
    omega
  have hkrs : k * (r + s) ≤ r * s := by nlinarith
  have hrsn : r * s ≤ n * n :=
    Nat.mul_le_mul (hEs.trans (Nat.sub_le n (n / 8))) (Nat.sub_le n (n / 8))
  have hc := card_submatrix_rank_le (F := F) E U k
  rw [hUs] at hc
  have hqeq : ((q : ℝ) ^ (k * (r + s)) * (q : ℝ) ^ (n * n - r * s)) / (q : ℝ) ^ (n * n) =
      ((q : ℝ) ^ (r * s - k * (r + s)))⁻¹ := by
    have hadd : k * (r + s) + (n * n - r * s) + (r * s - k * (r + s)) = n * n := by omega
    rw [← pow_add]
    have hden : (q : ℝ) ^ (n * n) =
        (q : ℝ) ^ (k * (r + s) + (n * n - r * s)) * (q : ℝ) ^ (r * s - k * (r + s)) := by
      rw [← pow_add, hadd]
    rw [hden, div_mul_eq_div_div, div_self (by positivity), one_div]
  calc _ ≤ ((q : ℝ) ^ (k * (r + s)) * (q : ℝ) ^ (n * n - r * s)) / (q : ℝ) ^ (n * n) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc) hden_pos.le
    _ = ((q : ℝ) ^ (r * s - k * (r + s)))⁻¹ := hqeq
    _ ≤ (2 : ℝ) ^ (-((r * s - k * (r + s) : ℕ) : ℝ)) := pow_inv_le_two_rpow hq2 _
    _ ≤ (2 : ℝ) ^ (-(35 * (n : ℝ) / 16)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hE5
        have h2r : (r : ℝ) * (s : ℝ) ≤ 2 * ((r * s - k * (r + s) : ℕ) : ℝ) := by
          exact_mod_cast h2diff
        have hs_ge := seven_eighths_le_sub_div_eight n
        nlinarith

private theorem card_badHighSet_div_lt {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 24 ≤ n) :
    ((badHighSet n F).card : ℝ) / (Fintype.card F : ℝ) ^ (n * n) < 1 / 4 := by
  classical
  set q := Fintype.card F
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (n * n) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fintype.card_pos (α := F))
    positivity
  set s := n - n / 8
  have hbi : ((badHighSet n F).card : ℝ) / (q : ℝ) ^ (n * n) ≤
      ((2 : ℝ) ^ n * (n.choose (n / 8) : ℝ)) * (2 : ℝ) ^ (-(35 * (n : ℝ) / 16)) := by
    have hnat : (badHighSet n F).card ≤
        ∑ E ∈ (Finset.univ.filter fun E : Finset (Fin n) => 5 ≤ E.card ∧ E.card ≤ s),
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F =>
              (A.submatrix (fun a : E => a.val) (fun b : U => b.val)).rank ≤
                (E.card - 1) / 4).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    have hdiv : ((badHighSet n F).card : ℝ) / (q : ℝ) ^ (n * n) ≤
        ∑ E ∈ (Finset.univ.filter fun E : Finset (Fin n) => 5 ≤ E.card ∧ E.card ≤ s),
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (2 : ℝ) ^ (-(35 * (n : ℝ) / 16)) := by
      have hstep := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hnat) hden_pos.le
      push_cast at hstep
      rw [Finset.sum_div] at hstep
      refine hstep.trans (Finset.sum_le_sum fun E hE => ?_)
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun U hU => ?_
      have ⟨hE5, hEs⟩ := (Finset.mem_filter.mp hE).2
      exact card_badHigh_pair_div_le E hE5 hEs U (Finset.mem_powersetCard.mp hU).2
    refine hdiv.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    rw [Nat.choose_symm (Nat.div_le_self n 8)]
    have hEcnt :
        ((Finset.univ.filter fun E : Finset (Fin n) => 5 ≤ E.card ∧ E.card ≤ s).card : ℝ) ≤
          (2 : ℝ) ^ n := by
      exact_mod_cast (Finset.card_filter_le _ _).trans
        (by simp [Fintype.card_finset, Fintype.card_fin])
    nlinarith [mul_le_mul_of_nonneg_right hEcnt (by positivity :
      (0 : ℝ) ≤ (n.choose (n / 8) : ℝ) * (2 : ℝ) ^ (-(35 * (n : ℝ) / 16)))]
  calc ((badHighSet n F).card : ℝ) / (q : ℝ) ^ (n * n)
      ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (5 * (n : ℝ) / 8) * (2 : ℝ) ^ (-(35 * (n : ℝ) / 16)) := by
        refine hbi.trans ?_
        rw [Real.rpow_natCast]
        gcongr
        exact choose_div_eight_le_rpow n
    _ = (2 : ℝ) ^ (-(9 * (n : ℝ) / 16)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring
    _ < (2 : ℝ) ^ (-(2 : ℝ)) := by
        apply Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        cast_linarith
    _ = 1 / 4 := by norm_num

private theorem hasSubmatrixRankProperty_of_notMem_bad {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 24 ≤ n) {A : Matrix (Fin n) (Fin n) F}
    (hnotRow : A ∉ badRowSet n F) (hnotHigh : A ∉ badHighSet n F) :
    HasSubmatrixRankProperty A (n / 8) 5 := by
  classical
  set s := n - n / 8
  intro E U hU
  obtain ⟨U', hU'U, hU'c⟩ := Finset.exists_subset_card_eq hU
  have hmono := rank_submatrix_mono A (subset_refl E) hU'U
  by_cases hE0 : E.card = 0
  · omega
  · by_cases hE4 : E.card ≤ 4
    · obtain ⟨i, hiE⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
      have hpos : 1 ≤ (A.submatrix (fun a : ({i} : Finset (Fin n)) => a.val)
          (fun b : U' => b.val)).rank := by
        by_contra h0
        apply hnotRow
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨U', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU'c⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩⟩
      have hle := hpos.trans (rank_submatrix_mono A (Finset.singleton_subset_iff.mpr hiE) hU'U)
      omega
    · by_cases hEs : E.card ≤ s
      · have hgt : (E.card - 1) / 4 <
            (A.submatrix (fun a : E => a.val) (fun b : U' => b.val)).rank := by
          by_contra hle
          push Not at hle
          apply hnotHigh
          exact Finset.mem_biUnion.mpr
            ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hEs⟩,
              Finset.mem_biUnion.mpr
                ⟨U', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU'c⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩⟩
        omega
      · obtain ⟨E', hE'E, hE'c⟩ := Finset.exists_subset_card_eq (by omega : s ≤ E.card)
        have hgt : (s - 1) / 4 <
            (A.submatrix (fun a : E' => a.val) (fun b : U' => b.val)).rank := by
          by_contra hle
          push Not at hle
          apply hnotHigh
          exact Finset.mem_biUnion.mpr
            ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩,
              Finset.mem_biUnion.mpr
                ⟨U', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU'c⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hE'c]⟩⟩⟩
        have hle := rank_submatrix_mono A hE'E hU'U
        have hEn : E.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ E
        omega

/-- **All-finite-field existence of `(n / 8, 5)`-rank matrices**
([Grigoriev1976], [Abrahamson1991]): holds for every finite field `F` (including `ZMod 2`) and
every `n ≥ 24`. -/
theorem exists_hasSubmatrixRankProperty {F : Type*} [Field F] [Finite F]
    {n : ℕ} (hn : 24 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) F, HasSubmatrixRankProperty A (n / 8) 5 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (n * n) := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fintype.card_pos (α := F))
    positivity
  let totalBad := badRowSet n F ∪ badHighSet n F
  have hfrac : (totalBad.card : ℝ) / (q : ℝ) ^ (n * n) < 1 := by
    have hu : (totalBad.card : ℝ) ≤ (badRowSet n F).card + (badHighSet n F).card := by
      exact_mod_cast Finset.card_union_le (badRowSet n F) (badHighSet n F)
    calc (totalBad.card : ℝ) / (q : ℝ) ^ (n * n)
        ≤ ((badRowSet n F).card : ℝ) / (q : ℝ) ^ (n * n) +
            ((badHighSet n F).card : ℝ) / (q : ℝ) ^ (n * n) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hu hden_pos.le
      _ < 1 / 2 + 1 / 4 := add_lt_add (card_badRowSet_div_lt hn) (card_badHighSet_div_lt hn)
      _ < 1 := by norm_num
  have hnat_lt : totalBad.card < (Finset.univ : Finset (Matrix (Fin n) (Fin n) F)).card := by
    have hreal : (totalBad.card : ℝ) < (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := by
      rw [card_matrix_fin_eq]
      push_cast
      exact (div_lt_one hden_pos).mp hfrac
    rw [Finset.card_univ]
    exact_mod_cast hreal
  obtain ⟨A, hA⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ totalBad)]
    omega : 0 < (Finset.univ \ totalBad).card)
  rw [Finset.mem_sdiff] at hA
  exact ⟨A, hasSubmatrixRankProperty_of_notMem_bad hn
    (fun h => hA.2 (Finset.mem_union_left _ h)) (fun h => hA.2 (Finset.mem_union_right _ h))⟩

/-! ### 3. Phase decomposition, queried-coordinate lower bound, and kernel-shift counting -/

/-- Execute up to `rem` branch steps from node `v`, returning `(emitted, nextNode, hitSink)`.
Includes the sink emission if a sink is encountered at any step including `rem = 0`. -/
private def phaseEmitDone {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) : ℕ → Fin P.size → List Out × Fin P.size × Bool
  | 0, v =>
    match P.nodes.stepOf v with
    | .sink out => (out, v, true)
    | .branch _ _ _ => ([], v, false)
  | rem + 1, v =>
    match P.nodes.stepOf v with
    | .sink out => (out, v, true)
    | .branch i em next =>
      let r := phaseEmitDone P x rem (next (x i))
      (em (x i) ++ r.1, r.2.1, r.2.2)

private theorem phaseEmitDone_spec {ι α Out : Type*} (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) :
    ∀ (rem : ℕ) (v : Fin P.size),
      let r := phaseEmitDone P x rem v
      (r.2.2 = true → P.nodes.eval x v = r.1) ∧
      (r.2.2 = false → P.nodes.eval x v = r.1 ++ P.nodes.eval x r.2.1 ∧
        P.nodes.evalTime x v = rem + P.nodes.evalTime x r.2.1)
  | 0, v => by
    dsimp only [phaseEmitDone]
    cases hs : P.nodes.stepOf v with
    | sink out =>
      refine ⟨fun _ => (P.nodes.eval_of_stepOf_sink x hs).1, fun h => ?_⟩
      cases h
    | branch _ _ _ =>
      refine ⟨fun h => ?_, fun _ => ⟨by simp, by simp⟩⟩
      cases h
  | rem + 1, v => by
    dsimp only [phaseEmitDone]
    cases hs : P.nodes.stepOf v with
    | sink out =>
      refine ⟨fun _ => (P.nodes.eval_of_stepOf_sink x hs).1, fun h => ?_⟩
      cases h
    | branch i em next =>
      have ⟨he, ht⟩ := P.nodes.eval_of_stepOf_branch x hs
      have ⟨ihT, ihF⟩ := phaseEmitDone_spec P x rem (next (x i))
      simp only
      refine ⟨fun h => by rw [he, ihT h], fun h => ?_⟩
      have ⟨he', ht'⟩ := ihF h
      exact ⟨by rw [he, he', List.append_assoc], by omega⟩

private theorem phaseEmitDone_done_of_le {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) :
    ∀ {rem : ℕ} {v : Fin P.size}, P.nodes.evalTime x v ≤ rem →
      (phaseEmitDone P x rem v).2.2 = true
  | 0, v, hle => by
    dsimp only [phaseEmitDone]
    cases hs : P.nodes.stepOf v with
    | sink _ => rfl
    | branch _ _ _ =>
      have := (P.nodes.eval_of_stepOf_branch x hs).2
      omega
  | rem + 1, v, hle => by
    dsimp only [phaseEmitDone]
    cases hs : P.nodes.stepOf v with
    | sink _ => rfl
    | branch _ _ _ =>
      have := (P.nodes.eval_of_stepOf_branch x hs).2
      exact phaseEmitDone_done_of_le P x (by omega)

/-- Decompose `P.nodes.eval x v` (with `evalTime ≤ (qBlk + 1) * h`) into at most `qBlk + 1`
exact phase slices `(startNode, emitted)`. -/
private theorem exists_phase_decomp {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (h : ℕ) :
    ∀ (qBlk : ℕ) (v : Fin P.size), P.nodes.evalTime x v ≤ (qBlk + 1) * h →
      ∃ slices : List (Fin P.size × List Out),
        slices.length ≤ qBlk + 1 ∧
        (slices.map Prod.snd).flatten = P.nodes.eval x v ∧
        ∀ p ∈ slices, p.2 = (phaseEmitDone P x h p.1).1
  | 0, v, hle => by
    have hd := phaseEmitDone_done_of_le P x (by simpa using hle)
    have he := (phaseEmitDone_spec P x h v).1 hd
    exact ⟨[(v, (phaseEmitDone P x h v).1)], by simp, by simp [he], by simp⟩
  | qBlk + 1, v, hle => by
    have ⟨hT, hF⟩ := phaseEmitDone_spec P x h v
    cases hd : (phaseEmitDone P x h v).2.2 with
    | true =>
      exact ⟨[(v, (phaseEmitDone P x h v).1)], by simp, by simp [hT hd], by simp⟩
    | false =>
      have ⟨he, ht⟩ := hF hd
      have hle' : P.nodes.evalTime x (phaseEmitDone P x h v).2.1 ≤ (qBlk + 1) * h := by
        rw [add_mul, one_mul] at hle
        omega
      obtain ⟨rest, hlen, hflat, hmem⟩ := exists_phase_decomp P x h qBlk _ hle'
      refine ⟨(v, (phaseEmitDone P x h v).1) :: rest, by simp; omega, ?_, ?_⟩
      · simp [hflat, he]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hmem p hp'

private noncomputable def subcube {n p : ℕ} {F : Type*} [Fintype F]
    (ρ : Fin n × Fin p → Option F) : Finset (Matrix (Fin n) (Fin p) F) :=
  open scoped Classical in
  Finset.univ.filter fun B => ∀ u a, ρ u = some a → B u.1 u.2 = a

private theorem mem_subcube_iff {n p : ℕ} {F : Type*} [Fintype F]
    {ρ : Fin n × Fin p → Option F} {B : Matrix (Fin n) (Fin p) F} :
    B ∈ subcube ρ ↔ ∀ u a, ρ u = some a → B u.1 u.2 = a := by
  classical
  simp [subcube]

private def domCard {n p : ℕ} {F : Type*} (ρ : Fin n × Fin p → Option F) : ℕ :=
  (Finset.univ.filter fun u : Fin n × Fin p => (ρ u).isSome).card

private theorem card_subcube_eq_prod {n p : ℕ} {F : Type*} [Fintype F]
    (ρ : Fin n × Fin p → Option F) :
    (subcube ρ).card =
      ∏ j : Fin p,
        (Fintype.card F) ^ (Finset.univ.filter fun k : Fin n => ρ (k, j) = none).card := by
  classical
  let freeCol (j : Fin p) := {k : Fin n // ρ (k, j) = none}
  let e : {B : Matrix (Fin n) (Fin p) F // B ∈ subcube ρ} ≃ ∀ j : Fin p, freeCol j → F :=
    { toFun := fun ⟨B, _⟩ j k => B k.val j
      invFun := fun g =>
        ⟨fun k j => match h : ρ (k, j) with
            | none => g j ⟨k, h⟩
            | some a => a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨k, j⟩ a ha => by
            dsimp only
            split <;> simp_all⟩⟩
      left_inv := fun ⟨B, hB⟩ => Subtype.ext <| by
        ext k j
        dsimp only
        split
        · rfl
        · next a ha => exact ((Finset.mem_filter.mp hB).2 (k, j) a ha).symm
      right_inv := fun g => funext fun j => funext fun ⟨k, hk⟩ => by
        dsimp only
        split
        · rfl
        · next a ha => exact absurd ha (by rw [hk]; simp) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.card_fun, Fintype.card_subtype]

private theorem card_subcube_col_free_ge {n p h : ℕ} {F : Type*}
    (ρ : Fin n × Fin p → Option F) (hdom : domCard ρ ≤ h) (j : Fin p) :
    n - h ≤ (Finset.univ.filter fun k : Fin n => ρ (k, j) = none).card := by
  classical
  have hcomp : (Finset.univ.filter fun k : Fin n => (ρ (k, j)).isSome).card ≤ domCard ρ := by
    let f : Fin n → Fin n × Fin p := fun k => (k, j)
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    calc _ = ((Finset.univ.filter fun k : Fin n => (ρ (k, j)).isSome).image f).card :=
          (Finset.card_image_of_injective _ hf).symm
      _ ≤ domCard ρ := Finset.card_le_card fun u hu => by
          rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  have hpart :
      (Finset.univ.filter fun k : Fin n => ρ (k, j) = none).card +
        (Finset.univ.filter fun k : Fin n => (ρ (k, j)).isSome).card = n := by
    have : (Finset.univ.filter fun k : Fin n => (ρ (k, j)).isSome) =
        (Finset.univ.filter fun k : Fin n => ρ (k, j) = none)ᶜ := by
      ext k
      cases hρ : ρ (k, j) <;> simp [hρ]
    rw [this, Finset.card_add_card_compl, Fintype.card_fin]
  omega

private theorem sum_card_slice_rows_eq {n p : ℕ} (E : Finset (Fin n × Fin p)) :
    ∑ j : Fin p, (Finset.univ.filter fun i : Fin n => (i, j) ∈ E).card = E.card := by
  classical
  have hbij : E.card = ∑ j : Fin p, (E.filter fun u => u.2 = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hbij]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.card_bij (fun i _ => (i, j))
    (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩)
    (fun _ _ _ _ h => congrArg Prod.fst h)
    (fun ⟨i, j'⟩ hu => by
      have ⟨hE', hj'⟩ := Finset.mem_filter.mp hu
      subst hj'
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE'⟩, rfl⟩)

open scoped Classical in
private theorem sub_col_mem_ker_of_sound {n p : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} {ρ : Fin n × Fin p → Option F}
    {L : List ((Fin n × Fin p) × F)} {B B₀ : Matrix (Fin n) (Fin p) F}
    (hBρ : B ∈ subcube ρ) (hB₀ρ : B₀ ∈ subcube ρ)
    (hBL : ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2)
    (hB₀L : ∀ pair ∈ L, pair.2 = (A * B₀) pair.1.1 pair.1.2) (j : Fin p) :
    let Ej : Finset (Fin n) := Finset.univ.filter fun i => (i, j) ∈ (L.map Prod.fst).toFinset
    let Uj : Finset (Fin n) := Finset.univ.filter fun k => ρ (k, j) = none
    (fun k : Uj => B k.val j - B₀ k.val j) ∈
      LinearMap.ker (A.submatrix (fun i : Ej => i.val) (fun k : Uj => k.val)).mulVecLin := by
  intro Ej Uj
  rw [LinearMap.mem_ker]
  ext ⟨i, hi⟩
  have hiE : (i, j) ∈ (L.map Prod.fst).toFinset := (Finset.mem_filter.mp hi).2
  rcases List.mem_map.mp (List.mem_toFinset.mp hiE) with ⟨⟨⟨i', j'⟩, val⟩, hpL, heq⟩
  dsimp only at heq
  cases heq
  have hdiff : ∑ k : Fin n, A i k * (B k j - B₀ k j) = 0 := by
    have : (A * B) i j - (A * B₀) i j = 0 := by
      rw [← hBL _ hpL, ← hB₀L _ hpL, sub_self]
    simpa [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib] using this
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Pi.zero_apply]
  rw [← hdiff]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ Uj)]
  · exact (Finset.sum_coe_sort Uj fun k => A i k * (B k j - B₀ k j)).symm
  · intro k _ hkU
    cases hρ : ρ (k, j) with
    | none => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hρ⟩ : k ∈ Uj) hkU
    | some a =>
      have hb1 := mem_subcube_iff.mp hBρ (k, j) a hρ
      have hb0 := mem_subcube_iff.mp hB₀ρ (k, j) a hρ
      simp [hb1, hb0]

open scoped Classical in
private theorem card_good_le_prod_ker {n p : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (ρ : Fin n × Fin p → Option F)
    (L : List ((Fin n × Fin p) × F)) {B₀ : Matrix (Fin n) (Fin p) F}
    (hB₀ : B₀ ∈ (subcube ρ).filter fun B => ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2) :
    let Ej (j : Fin p) : Finset (Fin n) :=
      Finset.univ.filter fun i => (i, j) ∈ (L.map Prod.fst).toFinset
    let Uj (j : Fin p) : Finset (Fin n) := Finset.univ.filter fun k => ρ (k, j) = none
    ((subcube ρ).filter fun B => ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2).card ≤
      ∏ j : Fin p,
        (Fintype.card F) ^
          ((Uj j).card - (A.submatrix (fun i : Ej j => i.val) (fun k : Uj j => k.val)).rank) := by
  classical
  intro Ej Uj
  set good := (subcube ρ).filter fun B => ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2
  let Mj (j : Fin p) : Matrix (Ej j) (Uj j) F := A.submatrix (fun i => i.val) (fun k => k.val)
  have hB₀_mem := Finset.mem_filter.mp hB₀
  let toKer : {B // B ∈ good} → ∀ j : Fin p, LinearMap.ker (Mj j).mulVecLin :=
    fun ⟨B, hB⟩ j =>
      ⟨fun k => B k.val j - B₀ k.val j,
        sub_col_mem_ker_of_sound (Finset.mem_filter.mp hB).1 hB₀_mem.1
          (Finset.mem_filter.mp hB).2 hB₀_mem.2 j⟩
  have hinj : Function.Injective toKer := by
    intro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ heq
    apply Subtype.ext
    dsimp only
    ext k j
    cases hρ : ρ (k, j) with
    | some a =>
      rw [mem_subcube_iff.mp (Finset.mem_filter.mp hB₁).1 (k, j) a hρ,
        mem_subcube_iff.mp (Finset.mem_filter.mp hB₂).1 (k, j) a hρ]
    | none =>
      have hk := congrFun (congrArg Subtype.val (congrFun heq j))
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩⟩
      dsimp only [toKer] at hk
      exact sub_left_inj.mp hk
  rw [← Fintype.card_coe]
  calc Fintype.card {B // B ∈ good}
      ≤ Fintype.card (∀ j : Fin p, LinearMap.ker (Mj j).mulVecLin) :=
        Fintype.card_le_of_injective toKer hinj
    _ = ∏ j : Fin p, Fintype.card (LinearMap.ker (Mj j).mulVecLin) := Fintype.card_pi
    _ = ∏ j : Fin p, (Fintype.card F) ^ ((Uj j).card - (Mj j).rank) :=
        Finset.prod_congr rfl fun j _ => by
          rw [LinearMap.card_ker_eq_pow_sub_finrank, Matrix.finrank_range_mulVecLin,
            Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

open scoped Classical in
/-- Single-leaf column-by-column kernel-shift bound (pure `ℕ`). -/
private theorem card_subcube_sound_mul_pow_le {n p h c K : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c) (hc : 1 ≤ c)
    (ρ : Fin n × Fin p → Option F) (hdom : domCard ρ ≤ h)
    (L : List ((Fin n × Fin p) × F)) (hL : c * K ≤ (L.map Prod.fst).toFinset.card) :
    ((subcube ρ).filter fun B => ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2).card *
        (Fintype.card F) ^ K ≤
      (subcube ρ).card := by
  classical
  set good := (subcube ρ).filter fun B => ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2
  rcases good.eq_empty_or_nonempty with hemp | ⟨B₀, hB₀⟩
  · simp [hemp]
  let Ej (j : Fin p) : Finset (Fin n) :=
    Finset.univ.filter fun i => (i, j) ∈ (L.map Prod.fst).toFinset
  let Uj (j : Fin p) : Finset (Fin n) := Finset.univ.filter fun k => ρ (k, j) = none
  let Mj (j : Fin p) : Matrix (Ej j) (Uj j) F := A.submatrix (fun i => i.val) (fun k => k.val)
  have hK_le : K ≤ ∑ j : Fin p, (Mj j).rank := by
    have : c * K ≤ c * ∑ j : Fin p, (Mj j).rank := by
      calc c * K ≤ (L.map Prod.fst).toFinset.card := hL
        _ = ∑ j : Fin p, (Ej j).card := (sum_card_slice_rows_eq _).symm
        _ ≤ ∑ j : Fin p, c * (Mj j).rank :=
            Finset.sum_le_sum fun j _ => hA (Ej j) (Uj j) (card_subcube_col_free_ge ρ hdom j)
        _ = c * ∑ j : Fin p, (Mj j).rank := (Finset.mul_sum _ _ _).symm
    exact Nat.le_of_mul_le_mul_left this (by omega)
  calc good.card * (Fintype.card F) ^ K
      ≤ good.card * (Fintype.card F) ^ (∑ j : Fin p, (Mj j).rank) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hK_le)
    _ ≤ (∏ j : Fin p, (Fintype.card F) ^ ((Uj j).card - (Mj j).rank)) *
          (∏ j : Fin p, (Fintype.card F) ^ (Mj j).rank) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Nat.mul_le_mul_right _ (card_good_le_prod_ker ρ L hB₀)
    _ = ∏ j : Fin p, (Fintype.card F) ^ (Uj j).card := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_add]
        have hle : (Mj j).rank ≤ (Uj j).card := by
          simpa [Fintype.card_coe] using Matrix.rank_le_card_width (Mj j)
        rw [Nat.sub_add_cancel hle]
    _ = (subcube ρ).card := (card_subcube_eq_prod ρ).symm

private theorem domCard_update_some {n p : ℕ} {F : Type*}
    (ρ : Fin n × Fin p → Option F) {u : Fin n × Fin p} (hu : ρ u = none) (a : F) :
    domCard (Function.update ρ u (some a)) = domCard ρ + 1 := by
  classical
  have hset : (Finset.univ.filter fun w => (Function.update ρ u (some a) w).isSome) =
      insert u (Finset.univ.filter fun w => (ρ w).isSome) := by
    ext w
    by_cases hwu : w = u
    · subst hwu
      simp
    · simp [hwu]
  rw [domCard, hset, Finset.card_insert_of_notMem (by simp [hu])]
  rfl

private theorem card_subcube_partition {n p : ℕ} {F : Type*} [Fintype F]
    (ρ : Fin n × Fin p → Option F) (u : Fin n × Fin p) (hu : ρ u = none) :
    ∀ (P : Matrix (Fin n) (Fin p) F → Prop) [DecidablePred P],
      ((subcube ρ).filter P).card =
        ∑ a : F, ((subcube (Function.update ρ u (some a))).filter P).card := by
  classical
  intro P _
  rw [← Finset.card_biUnion]
  · congr 1
    ext B
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, subcube]
    constructor
    · rintro ⟨hB, hPB⟩
      refine ⟨B u.1 u.2, fun w a ha => ?_, hPB⟩
      by_cases hwu : w = u
      · subst hwu
        simp only [Function.update_self, Option.some.injEq] at ha
        exact ha
      · rw [Function.update_of_ne hwu] at ha
        exact hB w a ha
    · rintro ⟨_, hB, hPB⟩
      refine ⟨fun w a ha => ?_, hPB⟩
      by_cases hwu : w = u
      · subst hwu
        simp [hu] at ha
      · exact hB w a (by rwa [Function.update_of_ne hwu])
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun B h1 h2 => by
      have e1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 u a₁ (by simp)
      have e2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 u a₂ (by simp)
      exact hne (e1.symm.trans e2)

private theorem filter_subcube_branch_inr_eq {n p : ℕ} {F Out : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F Out)
    (Ok : List Out → Matrix (Fin n) (Fin p) F → Prop) [∀ L, DecidablePred (Ok L)]
    (em : F → List Out) (next : F → Fin P.size) (rem : ℕ) (acc : List Out)
    {ρ : Fin n × Fin p → Option F} {u : Fin n × Fin p} {a : F} (hρ : ρ u = some a) :
    ((subcube ρ).filter fun B =>
        Ok (acc ++ (em (matPairInput A B (.inr u)) ++
          (phaseEmitDone P (matPairInput A B) rem (next (matPairInput A B (.inr u)))).1)) B) =
      ((subcube ρ).filter fun B =>
        Ok ((acc ++ em a) ++ (phaseEmitDone P (matPairInput A B) rem (next a)).1) B) := by
  ext B
  simp only [Finset.mem_filter]
  refine and_congr_right fun hB => ?_
  rw [matPairInput_inr, mem_subcube_iff.mp hB u a hρ, List.append_assoc]

/-- Unified decision-tree phase-counting induction over an arbitrary slice predicate `Ok`. -/
private theorem card_phase_bad_pair_of_leaf {n p h K : ℕ} {F Out : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F Out)
    (Ok : List Out → Matrix (Fin n) (Fin p) F → Prop) [∀ L, DecidablePred (Ok L)]
    (hleaf : ∀ (ρ : Fin n × Fin p → Option F), domCard ρ ≤ h → ∀ L : List Out,
      ((subcube ρ).filter fun B => Ok L B).card * (Fintype.card F) ^ K ≤ (subcube ρ).card) :
    ∀ (rem : ℕ) (v : Fin P.size) (ρ : Fin n × Fin p → Option F) (acc : List Out),
      domCard ρ + rem ≤ h →
      ((subcube ρ).filter fun B =>
          Ok (acc ++ (phaseEmitDone P (matPairInput A B) rem v).1) B).card *
        (Fintype.card F) ^ K ≤
      (subcube ρ).card
  | 0, v, ρ, acc, hdom => by
    cases hst : P.nodes.stepOf v with
    | sink out =>
      have hcongr : ∀ B : Matrix (Fin n) (Fin p) F,
          (phaseEmitDone P (matPairInput A B) 0 v).1 = out := fun B => by
        simp [phaseEmitDone, hst]
      simp_rw [hcongr]
      exact hleaf ρ (by omega) (acc ++ out)
    | branch _ _ _ =>
      have hcongr : ∀ B : Matrix (Fin n) (Fin p) F,
          (phaseEmitDone P (matPairInput A B) 0 v).1 = [] := fun B => by
        simp [phaseEmitDone, hst]
      simp_rw [hcongr, List.append_nil]
      exact hleaf ρ (by omega) acc
  | rem + 1, v, ρ, acc, hdom => by
    cases hst : P.nodes.stepOf v with
    | sink out =>
      have hcongr : ∀ B : Matrix (Fin n) (Fin p) F,
          (phaseEmitDone P (matPairInput A B) (rem + 1) v).1 = out := fun B => by
        simp [phaseEmitDone, hst]
      simp_rw [hcongr]
      exact hleaf ρ (by omega) (acc ++ out)
    | branch idx em next =>
      have hstep : ∀ B : Matrix (Fin n) (Fin p) F,
          (phaseEmitDone P (matPairInput A B) (rem + 1) v).1 =
            em (matPairInput A B idx) ++
              (phaseEmitDone P (matPairInput A B) rem (next (matPairInput A B idx))).1 :=
        fun B => by simp [phaseEmitDone, hst]
      simp_rw [hstep]
      cases idx with
      | inl ik =>
        simp only [matPairInput, ← List.append_assoc]
        exact card_phase_bad_pair_of_leaf A P Ok hleaf rem (next (A ik.1 ik.2)) ρ
          (acc ++ em (A ik.1 ik.2)) (by omega)
      | inr u =>
        cases hρ : ρ u with
        | some a =>
          rw [filter_subcube_branch_inr_eq A P Ok em next rem acc hρ]
          exact card_phase_bad_pair_of_leaf A P Ok hleaf rem (next a) ρ (acc ++ em a) (by omega)
        | none =>
          rw [card_subcube_partition ρ u hρ, Finset.sum_mul]
          calc ∑ a : F, _ ≤ ∑ a : F, (subcube (Function.update ρ u (some a))).card := by
                refine Finset.sum_le_sum fun a _ => ?_
                rw [filter_subcube_branch_inr_eq A P Ok em next rem acc
                  (Function.update_self u (some a) ρ)]
                exact card_phase_bad_pair_of_leaf A P Ok hleaf rem (next a)
                  (Function.update ρ u (some a)) (acc ++ em a)
                  (by rw [domCard_update_some ρ hρ a]; omega)
            _ = (subcube ρ).card := by
                simpa using (card_subcube_partition ρ u hρ (fun _ => True)).symm

private theorem card_phase_bad_univ_of_leaf {n p h K : ℕ} {F Out : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F Out)
    (Ok : List Out → Matrix (Fin n) (Fin p) F → Prop) [∀ L, DecidablePred (Ok L)]
    (hleaf : ∀ (ρ : Fin n × Fin p → Option F), domCard ρ ≤ h → ∀ L : List Out,
      ((subcube ρ).filter fun B => Ok L B).card * (Fintype.card F) ^ K ≤ (subcube ρ).card)
    (v : Fin P.size) :
    (Finset.univ.filter fun B : Matrix (Fin n) (Fin p) F =>
        Ok (phaseEmitDone P (matPairInput A B) h v).1 B).card *
      (Fintype.card F) ^ K ≤
    (Fintype.card F) ^ (n * p) := by
  have hsub_none : subcube (n := n) (p := p) (F := F) (fun _ => none) = Finset.univ := by
    ext B
    simp [subcube]
  have hdom_none : domCard (n := n) (p := p) (F := F) (fun _ => none) = 0 := by simp [domCard]
  have hv := card_phase_bad_pair_of_leaf A P Ok hleaf h v (fun _ => none) []
    (by rw [hdom_none]; omega)
  simpa only [List.nil_append, hsub_none, Finset.card_univ, card_matrix_fin_eq] using hv

/-- Label a contiguous row-major slice `L : List F` starting at offset `off` (when
`off + L.length ≤ n * p`), producing `L.length` distinct coordinates. -/
private def labelSlice {n p : ℕ} {F : Type*} (off : ℕ) (L : List F)
    (h : off + L.length ≤ n * p) : List ((Fin n × Fin p) × F) :=
  List.ofFn fun idx : Fin L.length =>
    have hlt : off + idx.val < n * p := by omega
    have hp : 0 < p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt)
    ((⟨(off + idx.val) / p, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩,
      ⟨(off + idx.val) % p, Nat.mod_lt _ hp⟩), L[idx.val])

private theorem card_labelSlice_fst {n p : ℕ} {F : Type*} (off : ℕ) (L : List F)
    (h : off + L.length ≤ n * p) :
    ((labelSlice (n := n) (p := p) off L h).map Prod.fst).toFinset.card = L.length := by
  classical
  have hnd : ((labelSlice (n := n) (p := p) off L h).map Prod.fst).Nodup := by
    simp only [labelSlice, List.map_ofFn, Function.comp_def]
    refine (List.nodup_ofFn).mpr fun i j hij => ?_
    have h1 : (off + i.val) / p = (off + j.val) / p := congrArg (fun x => x.1.val) hij
    have h2 : (off + i.val) % p = (off + j.val) % p := congrArg (fun x => x.2.val) hij
    have hi := Nat.div_add_mod (off + i.val) p
    have hj := Nat.div_add_mod (off + j.val) p
    rw [h1, h2] at hi
    exact Fin.ext (by omega)
  rw [List.toFinset_card_of_nodup hnd, List.length_map, labelSlice, List.length_ofFn]

open scoped Classical in
/-- Single-leaf labeled-slice kernel bound, reusing `card_subcube_sound_mul_pow_le`. -/
private theorem card_subcube_labeled_mul_pow_le {n p h c K : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c) (hc : 1 ≤ c)
    (ρ : Fin n × Fin p → Option F) (hdom : domCard ρ ≤ h) (L : List ((Fin n × Fin p) × F)) :
    ((subcube ρ).filter fun B =>
        c * K ≤ (L.map Prod.fst).toFinset.card ∧
        ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2).card * (Fintype.card F) ^ K ≤
      (subcube ρ).card := by
  by_cases hsz : c * K ≤ (L.map Prod.fst).toFinset.card
  · have hsub : ((subcube ρ).filter fun B =>
        c * K ≤ (L.map Prod.fst).toFinset.card ∧
        ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2) ⊆
        (subcube ρ).filter fun B => ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2 := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBρ, _, hok⟩
      exact Finset.mem_filter.mpr ⟨hBρ, hok⟩
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
      (card_subcube_sound_mul_pow_le hA hc ρ hdom L hsz)
  · simp [hsz]

open scoped Classical in
/-- Single-leaf ordered-slice kernel bound, reusing `card_subcube_sound_mul_pow_le`. -/
private theorem card_subcube_ordered_mul_pow_le {n p h c K : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c) (hc : 1 ≤ c)
    (ρ : Fin n × Fin p → Option F) (hdom : domCard ρ ≤ h) (off : ℕ) (L : List F) :
    ((subcube ρ).filter fun B =>
        c * K ≤ L.length ∧
        ∃ hbound : off + L.length ≤ n * p,
          ∀ (idx : Fin L.length),
            L[idx.val] = (rowMajorList (A * B))[off + idx.val]'(by
              rw [length_rowMajorList]; omega)).card * (Fintype.card F) ^ K ≤
      (subcube ρ).card := by
  classical
  set bad := (subcube ρ).filter fun B =>
    c * K ≤ L.length ∧ ∃ hb : off + L.length ≤ n * p, ∀ idx : Fin L.length,
      L[idx.val] = (rowMajorList (A * B))[off + idx.val]'(by rw [length_rowMajorList]; omega)
  by_cases hcond : c * K ≤ L.length ∧ off + L.length ≤ n * p
  · obtain ⟨hsz, hbound⟩ := hcond
    have hsub : bad ⊆ (subcube ρ).filter fun B =>
        ∀ pair ∈ labelSlice (n := n) (p := p) off L hbound,
          pair.2 = (A * B) pair.1.1 pair.1.2 := by
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBρ, _, _, hget⟩
      refine Finset.mem_filter.mpr ⟨hBρ, fun pair hp => ?_⟩
      rcases List.mem_ofFn.mp hp with ⟨idx, rfl⟩
      exact (hget idx).trans (getElem_rowMajorList (A * B) (off + idx.val) (by omega))
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
      (card_subcube_sound_mul_pow_le hA hc ρ hdom (labelSlice off L hbound)
        (by rw [card_labelSlice_fst]; exact hsz))
  · have hemp : bad = ∅ := by
      ext B
      simp only [bad, Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro ⟨_, h1, h2, _⟩
      exact hcond ⟨h1, h2⟩
    change bad.card * (Fintype.card F) ^ K ≤ (subcube ρ).card
    simp [hemp]

/-! ### 4. Core time–space inequalities (labeled & ordered) -/

/-- Shared query-time and DAG-size floor `n * p ≤ T` and `n * p + 1 ≤ P.size` whenever toggling
any single entry `(k, j)` of `B = 0` to `1` alters `P.eval`. -/
private theorem queriedCoords_time_and_size_ge {n p T : ℕ} {F Out : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F}
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F Out)
    (hT : P.RunsInTime T)
    (hdiff : ∀ k : Fin n, ∀ j : Fin p,
      P.eval (matPairInput A (fun r c => if r = k ∧ c = j then 1 else 0)) ≠
        P.eval (matPairInput A 0)) :
    n * p ≤ T ∧ n * p + 1 ≤ P.size := by
  classical
  let x₀ := matPairInput A (0 : Matrix (Fin n) (Fin p) F)
  let Q := P.nodes.queriedCoords x₀ P.start
  have hsub : (Finset.univ : Finset (Fin n × Fin p)).image Sum.inr ⊆ Q := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨k, j⟩, _, rfl⟩
    by_contra hnot
    let B' : Matrix (Fin n) (Fin p) F := fun r c => if r = k ∧ c = j then 1 else 0
    have heq : P.eval (matPairInput A B') = P.eval x₀ :=
      P.nodes.eval_eq_of_eq_on_queriedCoords P.start fun u hu => by
        cases u with
        | inl _ => rfl
        | inr rc =>
          have hne : rc ≠ (k, j) := fun h => hnot (h ▸ hu)
          dsimp only [matPairInput, x₀, B']
          split_ifs with hrc
          · exact absurd (Prod.ext hrc.1 hrc.2) hne
          · rfl
    exact hdiff k j heq
  have hcard : n * p ≤ P.evalTime x₀ := by
    calc n * p = (Finset.univ : Finset (Fin n × Fin p)).card := by simp
      _ = ((Finset.univ : Finset (Fin n × Fin p)).image
            (Sum.inr : Fin n × Fin p → (Fin n × Fin n) ⊕ (Fin n × Fin p))).card :=
          (Finset.card_image_of_injective _ Sum.inr_injective).symm
      _ ≤ Q.card := Finset.card_le_card hsub
      _ ≤ P.evalTime x₀ := P.nodes.card_queriedCoords_le x₀ P.start
  exact ⟨hcard.trans (hT x₀), Nat.succ_le_of_lt (lt_of_le_of_lt hcard (P.evalTime_lt_size x₀))⟩

private theorem pow_lt_card_mul_univ {n p : ℕ} {F : Type*} [Field F] [Fintype F] :
    Fintype.card F ^ (n * p) <
      Fintype.card F * (Finset.univ : Finset (Matrix (Fin n) (Fin p) F)).card := by
  rw [Finset.card_univ, card_matrix_fin_eq]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
    (show 1 < Fintype.card F from Fintype.one_lt_card)
    (show 0 < Fintype.card F ^ (n * p) by positivity)

private theorem labeled_time_and_size_ge_of_success {n p T : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hcol : ∀ k : Fin n, ∃ i : Fin n, A i k ≠ 0)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (good : Finset (Matrix (Fin n) (Fin p) F))
    (hmass : Fintype.card F ^ (n * p) < Fintype.card F * good.card)
    (hT : ∀ B ∈ good, P.evalTime (matPairInput A B) ≤ T)
    (hspec : ∀ B ∈ good, ∀ i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n * p ≤ T ∧ n * p + 1 ≤ P.size := by
  classical
  by_cases hnp : n * p = 0
  · exact ⟨by omega, by simpa [hnp] using Nat.succ_le_of_lt (Fin.pos P.start)⟩
  have hex : ∃ B ∈ good, n * p ≤ P.evalTime (matPairInput A B) := by
    by_contra! hlt
    set t := n * p - 1
    let Ok (L : List ((Fin n × Fin p) × F)) (B : Matrix (Fin n) (Fin p) F) : Prop :=
      ∀ i j v, ((i, j), v) ∈ L ↔ v = (A * B) i j
    have hleaf : ∀ (ρ : Fin n × Fin p → Option F), domCard ρ ≤ t →
        ∀ L : List ((Fin n × Fin p) × F),
          ((subcube ρ).filter fun B => Ok L B).card * (Fintype.card F) ^ 1 ≤ (subcube ρ).card := by
      intro ρ hdom L
      obtain ⟨⟨k₀, j₀⟩, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show domCard ρ < (Finset.univ : Finset (Fin n × Fin p)).card by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          omega)
      have hρ0 : ρ (k₀, j₀) = none := by
        cases hval : ρ (k₀, j₀) with
        | none => rfl
        | some a => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hval]⟩) hnot
      obtain ⟨i₀, hi₀⟩ := hcol k₀
      let S := (subcube ρ).filter fun B => Ok L B
      let bump : {B // B ∈ S} × F → {B // B ∈ subcube ρ} := fun ⟨⟨B, hB⟩, c⟩ =>
        ⟨fun k j => if k = k₀ ∧ j = j₀ then B k j + c else B k j,
          mem_subcube_iff.mpr fun w a ha => by
            have hne : ¬ (w.1 = k₀ ∧ w.2 = j₀) := fun ⟨h1, h2⟩ => by
              rw [show w = (k₀, j₀) from Prod.ext h1 h2, hρ0] at ha
              cases ha
            simpa [hne] using mem_subcube_iff.mp (Finset.mem_filter.mp hB).1 w a ha⟩
      have hinj : Function.Injective bump := by
        rintro ⟨⟨B₁, hB₁⟩, c₁⟩ ⟨⟨B₂, hB₂⟩, c₂⟩ heq
        have hmat (k : Fin n) (j : Fin p) := congrFun (congrFun (congrArg Subtype.val heq) k) j
        have hne {k j} (h : ¬ (k = k₀ ∧ j = j₀)) : B₁ k j = B₂ k j := by
          simpa [bump, h] using hmat k j
        have hmul : (A * B₁) i₀ j₀ = (A * B₂) i₀ j₀ :=
          ((Finset.mem_filter.mp hB₂).2 i₀ j₀ _).mp (((Finset.mem_filter.mp hB₁).2 i₀ j₀ _).mpr rfl)
        have hsub : ∑ k : Fin n, A i₀ k * (B₁ k j₀ - B₂ k j₀) = 0 := by
          simpa [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hmul
        rw [Finset.sum_eq_single k₀
          (fun k _ hk => by rw [hne fun h => hk h.1, sub_self, mul_zero])
          (fun hk => absurd (Finset.mem_univ _) hk)] at hsub
        have hk0 : B₁ k₀ j₀ = B₂ k₀ j₀ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hi₀)
        have hBeq : B₁ = B₂ := Matrix.ext fun k j =>
          if h : k = k₀ ∧ j = j₀ then by rw [h.1, h.2, hk0] else hne h
        exact Prod.ext (Subtype.ext hBeq) (by simpa [bump, hBeq] using hmat k₀ j₀)
      have hcard := Fintype.card_le_of_injective bump hinj
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hcard
      simpa only [S, pow_one] using hcard
    have hsub : good ⊆ Finset.univ.filter fun B : Matrix (Fin n) (Fin p) F =>
        Ok (phaseEmitDone P (matPairInput A B) t P.start).1 B := fun B hB => by
      have hev := (phaseEmitDone_spec P (matPairInput A B) t P.start).1
        (phaseEmitDone_done_of_le P (matPairInput A B) (Nat.le_sub_one_of_lt (hlt B hB)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j v => hev ▸ hspec B hB i j v⟩
    have hbd := (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
      (card_phase_bad_univ_of_leaf A P Ok hleaf P.start)
    simp only [pow_one, mul_comm good.card] at hbd
    exact absurd hmass hbd.not_gt
  obtain ⟨B, hB, hge⟩ := hex
  exact ⟨hge.trans (hT B hB), Nat.succ_le_of_lt (lt_of_le_of_lt hge (P.evalTime_lt_size _))⟩

private theorem ordered_time_and_size_ge {n p T : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (hcol : ∀ k : Fin n, ∃ i : Fin n, A i k ≠ 0)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F F)
    (hT : P.RunsInTime T)
    (hspec : ∀ B : Matrix (Fin n) (Fin p) F,
      P.eval (matPairInput A B) = rowMajorList (A * B)) :
    n * p ≤ T ∧ n * p + 1 ≤ P.size := by
  refine queriedCoords_time_and_size_ge (A := A) P hT fun k j heq => ?_
  obtain ⟨i, hik⟩ := hcol k
  let B' : Matrix (Fin n) (Fin p) F := fun r c => if r = k ∧ c = j then 1 else 0
  rw [hspec B', hspec 0] at heq
  have hidx : i.val * p + j.val < n * p := by
    have : (i.val + 1) * p ≤ n * p := Nat.mul_le_mul_right p i.isLt
    rw [add_mul, one_mul] at this
    omega
  have hget := congrArg (fun l : List F => l[i.val * p + j.val]?) heq
  rw [List.getElem?_eq_getElem (by rw [length_rowMajorList]; exact hidx),
    List.getElem?_eq_getElem (by rw [length_rowMajorList]; exact hidx),
    Option.some.injEq] at hget
  rw [getElem_rowMajorList _ _ hidx, getElem_rowMajorList _ _ hidx] at hget
  have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 => by
    subst hp0
    exact j.elim0
  have hdiv : (i.val * p + j.val) / p = i.val := by
    rw [mul_comm i.val p, Nat.mul_add_div hp, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * p + j.val) % p = j.val := by
    rw [mul_comm i.val p, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [hdiv, hmod, Fin.eta, Matrix.mul_zero, Matrix.zero_apply] at hget
  have hprod : (A * B') i j = A i k := by
    rw [Matrix.mul_apply]
    simp [B']
  exact hik (hprod.symm.trans hget)

private theorem exists_notMem_biUnion_of_card_mul_lt {n p K : ℕ} {F Idx : Type*} [Fintype F]
    [Fintype Idx] (good : Finset (Matrix (Fin n) (Fin p) F))
    (hK : Fintype.card Idx * Fintype.card F ^ (n * p) < good.card * Fintype.card F ^ K)
    (bad : Idx → Finset (Matrix (Fin n) (Fin p) F))
    (hle : ∀ idx : Idx, (bad idx).card * (Fintype.card F) ^ K ≤ (Fintype.card F) ^ (n * p)) :
    ∃ B ∈ good, ∀ idx : Idx, B ∉ bad idx := by
  classical
  set q := Fintype.card F
  let totalBad := (Finset.univ : Finset Idx).biUnion bad
  have htot : totalBad.card * q ^ K < good.card * q ^ K := by
    calc totalBad.card * q ^ K
        ≤ (∑ idx : Idx, (bad idx).card) * q ^ K :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ idx : Idx, (bad idx).card * q ^ K := Finset.sum_mul _ _ _
      _ ≤ ∑ _idx : Idx, q ^ (n * p) := Finset.sum_le_sum fun idx _ => hle idx
      _ = Fintype.card Idx * q ^ (n * p) := by simp
      _ < good.card * q ^ K := hK
  obtain ⟨B, hg, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_right htot)
  exact ⟨B, hg, fun idx hmem =>
    hb (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hmem⟩)⟩

private theorem evalTime_le_mul_div_succ {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) {T h : ℕ} (hh : 0 < h)
    (x : ι → α) (h1 : P.evalTime x ≤ T) : P.nodes.evalTime x P.start ≤ (T / h + 1) * h := by
  dsimp only [MultiOutputBranchingProgram.evalTime] at h1
  have h2 := Nat.div_add_mod T h
  have h3 := Nat.mod_lt T hh
  rw [add_mul, one_mul, mul_comm (T / h) h]
  omega

private theorem scale_div_eight_tradeoff {n p T S C W : ℕ} (hn64 : 64 ≤ n) (hp : 0 < p)
    (hT : n * p ≤ T) (hphase : n * p ≤ (T / (n / 8) + 1) * W) (hWC : 81 * W ≤ 8 * C * S) :
    n ^ 2 * p ≤ C * T * S := by
  set h := n / 8
  have hmul_h : h * (n * p) ≤ (T + h) * W := by
    calc h * (n * p) ≤ h * ((T / h + 1) * W) := Nat.mul_le_mul_left h hphase
      _ = (h * (T / h) + h) * W := by ring
      _ ≤ (T + h) * W :=
          Nat.mul_le_mul_right W (Nat.add_le_add_right (Nat.mul_div_le T h) h)
  have h9h : n ≤ 9 * h := by omega
  have hTh : 8 * (T + h) ≤ 9 * T := by
    have : n ≤ n * p := Nat.le_mul_of_pos_right n hp
    omega
  have h8 : 8 * (n ^ 2 * p) ≤ 8 * (C * T * S) := by
    calc 8 * (n ^ 2 * p) = 8 * (n * (n * p)) := by ring
      _ ≤ 8 * ((9 * h) * (n * p)) := by gcongr
      _ = 9 * (8 * (h * (n * p))) := by ring
      _ ≤ 9 * (8 * ((T + h) * W)) := by gcongr
      _ = (8 * (T + h)) * (9 * W) := by ring
      _ ≤ (9 * T) * (9 * W) := by gcongr
      _ = (81 * W) * T := by ring
      _ ≤ (8 * C * S) * T := by gcongr
      _ = 8 * (C * T * S) := by ring
  omega

private theorem small_n_tradeoff {n p T sz q C : ℕ} (hq1 : 1 < q)
    (hn : 0 < n) (hp : 0 < p) (hnC : n ≤ C) (hT : n * p ≤ T) (hsz : n * p + 1 ≤ sz) :
    n ^ 2 * p ≤ C * T * Nat.clog q sz := by
  have hS1 : 1 ≤ Nat.clog q sz := Nat.clog_pos hq1 (by have := Nat.mul_pos hn hp; omega)
  calc n ^ 2 * p = n * (n * p) := by ring
    _ ≤ C * T := Nat.mul_le_mul hnC hT
    _ ≤ C * T * Nat.clog q sz := Nat.le_mul_of_pos_right _ (by omega)

private theorem matMul_rect_reduce {n p T sz q Ncut C : ℕ} (hq1 : 1 < q) (hNC : Ncut ≤ C)
    (hfloor : 0 < n → 0 < p → n * p ≤ T ∧ n * p + 1 ≤ sz)
    (hlarge : Ncut ≤ n → 0 < p → 1 ≤ Nat.clog q sz → n * p ≤ T → n * p + 1 ≤ sz →
      n ^ 2 * p ≤ C * T * Nat.clog q sz) :
    n ^ 2 * p ≤ C * T * Nat.clog q sz := by
  by_cases hnp : n = 0 ∨ p = 0
  · rcases hnp with rfl | rfl <;> simp
  push Not at hnp
  have hn : 0 < n := Nat.pos_of_ne_zero hnp.1
  have hp : 0 < p := Nat.pos_of_ne_zero hnp.2
  have ⟨hT_ge, hsz_ge⟩ := hfloor hn hp
  by_cases hnCut : n < Ncut
  · exact small_n_tradeoff hq1 hn hp (by omega) hT_ge hsz_ge
  · exact hlarge (by omega) hp (Nat.clog_pos hq1 (by have := Nat.mul_pos hn hp; omega))
      hT_ge hsz_ge

/-- Original success-set phase bound for a fixed rank-expanding matrix. A fraction
strictly above `1 / |F|` of right factors must yield the entire labeled product within
the time budget. Both errors and slower executions are allowed on the remaining inputs. -/
theorem fixedMatMul_labeled_phase_bound_of_success {n p h c T : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c)
    (hh : 1 ≤ h)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (good : Finset (Matrix (Fin n) (Fin p) F))
    (hmass : Fintype.card F ^ (n * p) < Fintype.card F * good.card)
    (hT : ∀ B ∈ good, P.evalTime (matPairInput A B) ≤ T)
    (hspec : ∀ B ∈ good, ∀ i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n * p ≤ (T / h + 1) * (c * (Nat.clog (Fintype.card F) P.size + 1) - 1) := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hn0 : n = 0 := by
      have h0 := hA Finset.univ Finset.univ (by simp)
      simpa using h0
    simp [hn0]
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  set K := Nat.clog q P.size + 1
  have hP_lt : Fintype.card (Fin P.size) * q ^ (n * p) < good.card * q ^ K := by
    rw [Fintype.card_fin]
    calc
      P.size * q ^ (n * p) ≤ q ^ Nat.clog q P.size * q ^ (n * p) :=
        Nat.mul_le_mul_right _ (Nat.le_pow_clog hq1 _)
      _ < q ^ Nat.clog q P.size * (q * good.card) :=
        Nat.mul_lt_mul_of_pos_left hmass (by positivity)
      _ = good.card * q ^ K := by
        rw [show K = Nat.clog q P.size + 1 from rfl, pow_succ]
        ring
  let Ok (L : List ((Fin n × Fin p) × F)) (B : Matrix (Fin n) (Fin p) F) : Prop :=
    c * K ≤ (L.map Prod.fst).toFinset.card ∧ ∀ pair ∈ L, pair.2 = (A * B) pair.1.1 pair.1.2
  let badV (v : Fin P.size) : Finset (Matrix (Fin n) (Fin p) F) :=
    Finset.univ.filter fun B => Ok (phaseEmitDone P (matPairInput A B) h v).1 B
  obtain ⟨B, hg, hB⟩ := exists_notMem_biUnion_of_card_mul_lt good hP_lt badV fun v =>
    card_phase_bad_univ_of_leaf A P Ok
      (fun ρ hdom L => card_subcube_labeled_mul_pow_le hA hc ρ hdom L) v
  obtain ⟨slices, hsl_len, hflat, hsl_eq⟩ := exists_phase_decomp P (matPairInput A B) h (T / h)
    P.start (evalTime_le_mul_div_succ P hh _ (hT B hg))
  have hcover : (Finset.univ : Finset (Fin n × Fin p)) ⊆
      slices.toFinset.biUnion fun sl => (sl.2.map Prod.fst).toFinset := by
    intro ⟨i, j⟩ _
    have hmem : ((i, j), (A * B) i j) ∈ P.eval (matPairInput A B) := (hspec B hg i j _).mpr rfl
    rw [MultiOutputBranchingProgram.eval, ← hflat, List.mem_flatten] at hmem
    obtain ⟨L, hL, hpair⟩ := hmem
    rcases List.mem_map.mp hL with ⟨sl, hsl, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨sl, List.mem_toFinset.mpr hsl,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨((i, j), (A * B) i j), hpair, rfl⟩)⟩
  have hslice_lt : ∀ sl ∈ slices, (sl.2.map Prod.fst).toFinset.card ≤ c * K - 1 := by
    intro sl hsl
    have hsound : ∀ pair ∈ sl.2, pair.2 = (A * B) pair.1.1 pair.1.2 := fun ⟨⟨i, j⟩, v⟩ hp =>
      (hspec B hg i j v).mp (by
        rw [MultiOutputBranchingProgram.eval, ← hflat, List.mem_flatten]
        exact ⟨sl.2, List.mem_map_of_mem hsl, hp⟩)
    have : ¬ (c * K ≤ (sl.2.map Prod.fst).toFinset.card) := fun hge =>
      hB sl.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hsl_eq sl hsl],
        by rwa [← hsl_eq sl hsl]⟩)
    omega
  calc n * p = (Finset.univ : Finset (Fin n × Fin p)).card := by simp
    _ ≤ (slices.toFinset.biUnion fun sl => (sl.2.map Prod.fst).toFinset).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ sl ∈ slices.toFinset, (sl.2.map Prod.fst).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _sl ∈ slices.toFinset, (c * K - 1) :=
        Finset.sum_le_sum fun sl hsl => hslice_lt sl (List.mem_toFinset.mp hsl)
    _ = slices.toFinset.card * (c * K - 1) := by simp
    _ ≤ slices.length * (c * K - 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le slices)
    _ ≤ (T / h + 1) * (c * K - 1) := Nat.mul_le_mul_right _ hsl_len

/-- **Abstract arbitrary-order phase-counting tradeoff**: for any fixed matrix `A` satisfying
`HasSubmatrixRankProperty A h c` (`1 ≤ h`), every labeled `MultiOutputBranchingProgram`
`P` computing `B ↦ A * B` in time `T` satisfies
`n * p ≤ (T / h + 1) * (c * (Nat.clog |F| P.size + 1) - 1)`. -/
theorem fixedMatMul_labeled_phase_bound {n p h c T : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c)
    (hh : 1 ≤ h)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (hT : P.RunsInTime T)
    (hspec : ∀ B : Matrix (Fin n) (Fin p) F, ∀ i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n * p ≤ (T / h + 1) * (c * (Nat.clog (Fintype.card F) P.size + 1) - 1) :=
  fixedMatMul_labeled_phase_bound_of_success hA hh P Finset.univ pow_lt_card_mul_univ
    (fun _ _ => hT _) (fun B _ => hspec B)

open scoped Classical in
private theorem exists_coin_good_of_success {n p : ℕ} {F Ω : Type*} [Fintype F] [Nonempty F]
    [Fintype Ω] {coins : Matrix (Fin n) (Fin p) F → Finset Ω}
    (hmass : ∀ B, Fintype.card Ω < Fintype.card F * (coins B).card) :
    ∃ r : Ω, Fintype.card F ^ (n * p) <
      Fintype.card F * (Finset.univ.filter fun B => r ∈ coins B).card := by
  set q := Fintype.card F
  let good (r : Ω) := Finset.univ.filter fun B => r ∈ coins B
  by_contra! h
  have hne : (Finset.univ : Finset (Matrix (Fin n) (Fin p) F)).Nonempty :=
    ⟨fun _ _ => Classical.arbitrary F, Finset.mem_univ _⟩
  have lo : (∑ _ : Matrix (Fin n) (Fin p) F, Fintype.card Ω) < ∑ B, q * (coins B).card :=
    Finset.sum_lt_sum_of_nonempty hne fun B _ => hmass B
  have hi : (∑ r, q * (good r).card) ≤ ∑ _ : Ω, q ^ (n * p) :=
    Finset.sum_le_sum fun r _ => h r
  have heq : (∑ r, (good r).card) = ∑ B, (coins B).card := by
    simp only [good, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  rw [← Finset.mul_sum, heq, Finset.mul_sum] at hi
  have hlt := lo.trans_le hi
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_matrix_fin_eq] at hlt
  rw [Nat.mul_comm (Fintype.card Ω)] at hlt
  exact (Nat.lt_irrefl _) hlt

/-- Original finite-coin randomized `T · S = Ω(n² · p)` lower bound for arbitrary-order labeled
`MultiOutputBranchingProgram`s: for all `n, p : ℕ` and every finite field `F` (`q := |F|`), if a
finite family `P : Ω → ...` of branching programs has strictly more than a `1 / q` fraction of coins
on every input `(A, B)` that simultaneously have size at most `M`, finish within `T` steps, and emit
the exact labeled product `A * B`, then `n ^ 2 * p ≤ 96 * T * Nat.clog q M`. Errors, slow runs, and
larger programs are allowed outside each input's successful coin set. -/
theorem matMul_labeled_rect_timeSpace_lower_bound_of_randomized {n p T M : ℕ} {F Ω : Type*}
    [Field F] [Fintype F] [Fintype Ω]
    (P : Ω → MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (hsuccess : ∀ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin p) F),
      ∃ coins : Finset Ω, Fintype.card Ω < Fintype.card F * coins.card ∧
        ∀ r ∈ coins, (P r).size ≤ M ∧ (P r).evalTime (matPairInput A B) ≤ T ∧
          ∀ i j v, ((i, j), v) ∈ (P r).eval (matPairInput A B) ↔ v = (A * B) i j) :
    n ^ 2 * p ≤ 96 * T * Nat.clog (Fintype.card F) M := by
  classical
  have h1col : ∀ k : Fin n, ∃ i : Fin n, (1 : Matrix (Fin n) (Fin n) F) i k ≠ 0 :=
    fun k => ⟨k, by simp⟩
  refine matMul_rect_reduce (q := Fintype.card F) (Ncut := 64) Fintype.one_lt_card (by decide)
    (fun _ _ => by
      choose coins hmass hspec using hsuccess 1
      obtain ⟨r, hr⟩ := exists_coin_good_of_success hmass
      obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hr))
      have hsz : (P r).size ≤ M := (hspec B₀ r (Finset.mem_filter.mp hB₀).2).1
      have ⟨hT, hP⟩ := labeled_time_and_size_ge_of_success h1col (P r) _ hr
        (fun B h => (hspec B r (Finset.mem_filter.mp h).2).2.1)
        (fun B h => (hspec B r (Finset.mem_filter.mp h).2).2.2)
      exact ⟨hT, hP.trans hsz⟩)
    fun hn64 hp hS1 hT_ge _ => ?_
  obtain ⟨A, hA⟩ := exists_hasSubmatrixRankProperty (F := F) (by omega : 24 ≤ n)
  choose coins hmass hspec using hsuccess A
  obtain ⟨r, hr⟩ := exists_coin_good_of_success hmass
  obtain ⟨B₀, hB₀⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hr))
  have hsz : (P r).size ≤ M := (hspec B₀ r (Finset.mem_filter.mp hB₀).2).1
  have hphase := fixedMatMul_labeled_phase_bound_of_success (T := T) hA (by omega : 1 ≤ n / 8)
    (P r) _ hr (fun B h => (hspec B r (Finset.mem_filter.mp h).2).2.1)
    (fun B h => (hspec B r (Finset.mem_filter.mp h).2).2.2)
  have hphaseM : n * p ≤ (T / (n / 8) + 1) * (5 * (Nat.clog (Fintype.card F) M + 1) - 1) :=
    hphase.trans (Nat.mul_le_mul_left _ (by
      have := Nat.clog_mono_right (Fintype.card F) hsz
      omega))
  exact scale_div_eight_tradeoff hn64 hp hT_ge hphaseM (by omega)

/-- **All-finite-field arbitrary-order labeled `MultiOutputBranchingProgram` lower bound**
(rectangular `n × n` times `n × p`, after [Grigoriev1976], [Yesha1984], [Abrahamson1991]):
for all `n, p : ℕ` and every finite field `F` (including `ZMod 2`), any labeled
`MultiOutputBranchingProgram` computing `A * B` in time `T` obeys
`n ^ 2 * p ≤ 96 * T * Nat.clog |F| P.size`. -/
theorem matMul_labeled_rect_timeSpace_lower_bound {n p T : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (hT : P.RunsInTime T)
    (hspec : ∀ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin p) F) i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n ^ 2 * p ≤ 96 * T * Nat.clog (Fintype.card F) P.size :=
  matMul_labeled_rect_timeSpace_lower_bound_of_randomized (Ω := Unit) (fun _ => P) fun A B =>
    ⟨Finset.univ, by simpa using Fintype.one_lt_card (α := F),
      fun _ _ => ⟨le_rfl, hT _, hspec A B⟩⟩

-- Boundary witness: strict `<` in `fixedMatMul_labeled_phase_bound_of_success` is sharp;
-- at equality `|F|^(n*p) = |F| * good.card` (`F = ZMod 2`, `n = 2`, `p = 1`, `h = 1`, `c = 2`,
-- `A = all-ones`), a 1-node sink succeeds on half of `B` while `n * p ≤ c - 1` (`2 ≤ 1`) fails.
private example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ _ => 1
    let P : MultiOutputBranchingProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 1)) (ZMod 2)
        ((Fin 2 × Fin 1) × ZMod 2) :=
      ⟨.node .empty (.sink [((0, 0), 0), ((1, 0), 0)]), 0⟩
    let good : Finset (Matrix (Fin 2) (Fin 1) (ZMod 2)) :=
      Finset.univ.filter fun B => B 0 0 = B 1 0
    HasSubmatrixRankProperty A 1 2 ∧
    Fintype.card (ZMod 2) ^ (2 * 1) = Fintype.card (ZMod 2) * good.card ∧
    (∀ B ∈ good, P.evalTime (matPairInput A B) ≤ 0 ∧
      ∀ i j v, ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) ∧
    ¬ (2 * 1 ≤ (0 / 1 + 1) * (2 * (Nat.clog (Fintype.card (ZMod 2)) P.size + 1) - 1)) := by
  intro A P good
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E U hU
    by_cases hE : E.card = 0
    · omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hE)
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hrk : 1 ≤ (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).rank := by
      by_contra h0
      have hbot : LinearMap.range
          (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp
          ((Matrix.finrank_range_mulVecLin _).trans (by omega))
      have hmem : (A.submatrix (fun i : E => i.val) (fun k : U => k.val)).mulVecLin
          (Pi.single ⟨k, hk⟩ 1) ∈ (⊥ : Submodule (ZMod 2) (E → ZMod 2)) :=
        hbot ▸ LinearMap.mem_range_self _ _
      rw [Submodule.mem_bot] at hmem
      have hz := congrFun hmem ⟨i, hi⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hz
      exact one_ne_zero hz
    have hE2 : E.card ≤ 2 := by simpa [Fintype.card_fin] using Finset.card_le_univ E
    omega
  · have hgood : good.card = 2 := by
      rw [← Fintype.card_coe, Fintype.card_congr
        { toFun := fun ⟨B, _⟩ => B 0 0
          invFun := fun c => ⟨fun _ _ => c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          left_inv := fun ⟨B, hB⟩ => Subtype.ext <| Matrix.ext fun i j => by
            have h01 := (Finset.mem_filter.mp hB).2
            fin_cases i <;> fin_cases j <;> simp [h01]
          right_inv := fun _ => rfl }, ZMod.card 2]
    rw [hgood, ZMod.card 2]
    rfl
  · intro B hB
    have h01 : B 0 0 = B 1 0 := (Finset.mem_filter.mp hB).2
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    refine ⟨by
      simp only [P, MultiOutputBranchingProgram.evalTime,
        MultiOutputBranchingProgram.Nodes.evalTime]
      rw [h0, Fin.lastCases_last], fun i j v => ?_⟩
    simp only [P, MultiOutputBranchingProgram.eval, MultiOutputBranchingProgram.Nodes.eval]
    rw [h0, Fin.lastCases_last]
    have hsum : B 0 0 + B 1 0 = 0 := by
      rw [h01]
      generalize B 1 0 = z
      fin_cases z <;> decide
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, hsum]
  · rw [ZMod.card 2]
    decide

-- Boundary witness: strict `<` in `matMul_labeled_rect_timeSpace_lower_bound_of_randomized` is
-- sharp; at equality `|Ω| = |F| * coins.card` (`F = Ω = ZMod 2`, `n = p = 1`, `T = 0`, `M = 1`),
-- constant 1-node sinks achieve probability `1 / 2` while `1^2 * 1 ≤ 96 * 0 * Nat.clog 2 1` fails.
private example :
    let P : ZMod 2 → MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2)
        ((Fin 1 × Fin 1) × ZMod 2) := fun r =>
      ⟨.node .empty (.sink [((0, 0), r)]), 0⟩
    (∀ (A B : Matrix (Fin 1) (Fin 1) (ZMod 2)),
      ∃ coins : Finset (ZMod 2), Fintype.card (ZMod 2) = Fintype.card (ZMod 2) * coins.card ∧
        ∀ r ∈ coins, (P r).size ≤ 1 ∧ (P r).evalTime (matPairInput A B) ≤ 0 ∧
          ∀ i j v, ((i, j), v) ∈ (P r).eval (matPairInput A B) ↔ v = (A * B) i j) ∧
    ¬ (1 ^ 2 * 1 ≤ 96 * 0 * Nat.clog (Fintype.card (ZMod 2)) 1) := by
  intro P
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  refine ⟨fun A B => ⟨{(A * B) 0 0}, by simp, fun r hr => ?_⟩, by decide⟩
  rcases Finset.mem_singleton.mp hr with rfl
  refine ⟨le_rfl, by
    simp only [P, MultiOutputBranchingProgram.evalTime, MultiOutputBranchingProgram.Nodes.evalTime]
    rw [h0, Fin.lastCases_last], fun i j v => ?_⟩
  simp only [P, MultiOutputBranchingProgram.eval, MultiOutputBranchingProgram.Nodes.eval]
  rw [h0, Fin.lastCases_last]
  fin_cases i
  fin_cases j
  simp

-- Non-vacuity witness: over `ZMod 2` with `Ω = Fin 3`, a genuine randomized family (two exact
-- 3-node programs and one broken 1-node sink emitting `[]`) satisfies the `2 / 3 > 1 / 2` success
-- hypothesis of `matMul_labeled_rect_timeSpace_lower_bound_of_randomized`.
private example :
    ∃ P : Fin 3 → MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2)
        ((Fin 1 × Fin 1) × ZMod 2),
      (∀ (A B : Matrix (Fin 1) (Fin 1) (ZMod 2)),
        ∃ coins : Finset (Fin 3), Fintype.card (Fin 3) < Fintype.card (ZMod 2) * coins.card ∧
          ∀ r ∈ coins, (P r).size ≤ 3 ∧ (P r).evalTime (matPairInput A B) ≤ 2 ∧
            ∀ i j v, ((i, j), v) ∈ (P r).eval (matPairInput A B) ↔ v = (A * B) i j) ∧
      (∀ A B, (P 2).eval (matPairInput A B) = []) ∧
      1 ^ 2 * 1 ≤ 96 * 2 * Nat.clog (Fintype.card (ZMod 2)) 3 := by
  let exact1 : MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2)
      ((Fin 1 × Fin 1) × ZMod 2) :=
    ⟨.node (.node (.node .empty (.sink []))
        (.branch (.inr (0, 0)) (fun b => [((0, 0), b)]) fun _ => 0))
      (.branch (.inl (0, 0)) (fun a => if a = 0 then [((0, 0), 0)] else [])
        fun a => if a = 0 then 0 else 1), 2⟩
  let broken : MultiOutputBranchingProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (ZMod 2)
      ((Fin 1 × Fin 1) × ZMod 2) :=
    ⟨.node .empty (.sink []), 0⟩
  let P : Fin 3 → _ := fun r => if r = 2 then broken else exact1
  have h0_1 : (0 : Fin 1) = Fin.last 0 := rfl
  have h0_2 : (0 : Fin 2) = (Fin.last 0).castSucc := rfl
  have h1_2 : (1 : Fin 2) = Fin.last 1 := rfl
  have h2_3 : (2 : Fin 3) = Fin.last 2 := rfl
  have hsucc : ∀ (A B : Matrix (Fin 1) (Fin 1) (ZMod 2)),
      ∃ coins : Finset (Fin 3), Fintype.card (Fin 3) < Fintype.card (ZMod 2) * coins.card ∧
        ∀ r ∈ coins, (P r).size ≤ 3 ∧ (P r).evalTime (matPairInput A B) ≤ 2 ∧
          ∀ i j v, ((i, j), v) ∈ (P r).eval (matPairInput A B) ↔ v = (A * B) i j := by
    intro A B
    have ha : A 0 0 = 0 ∨ A 0 0 = 1 := by
      generalize A 0 0 = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨{0, 1}, by simp [ZMod.card], fun r hr => ?_⟩
    have hr2 : r ≠ 2 := by fin_cases r <;> simp_all
    simp only [P, hr2, ↓reduceIte]
    refine ⟨le_rfl, ?_, fun i j v => ?_⟩
    · dsimp only [exact1, MultiOutputBranchingProgram.evalTime,
        MultiOutputBranchingProgram.Nodes.evalTime]
      rw [h2_3, Fin.lastCases_last]
      rcases ha with ha0 | ha1
      · simp only [matPairInput_inl, ha0, ↓reduceIte]
        rw [h0_2, Fin.lastCases_castSucc, Fin.lastCases_last]
        omega
      · simp only [matPairInput_inl, ha1, one_ne_zero, ↓reduceIte]
        rw [h1_2, Fin.lastCases_last, h0_1, Fin.lastCases_last]
    · fin_cases i
      fin_cases j
      dsimp only [exact1, MultiOutputBranchingProgram.eval, MultiOutputBranchingProgram.Nodes.eval]
      rw [h2_3, Fin.lastCases_last]
      rcases ha with ha0 | ha1
      · simp only [matPairInput_inl, ha0, ↓reduceIte]
        rw [h0_2, Fin.lastCases_castSucc, Fin.lastCases_last]
        simp [Matrix.mul_apply, ha0, Prod.ext_iff]
      · simp only [matPairInput_inl, ha1, one_ne_zero, ↓reduceIte]
        rw [h1_2, Fin.lastCases_last, h0_1, Fin.lastCases_last]
        simp [Matrix.mul_apply, ha1, Prod.ext_iff]
  exact ⟨P, hsucc, fun A B => by
    change broken.eval (matPairInput A B) = []
    simp only [broken, MultiOutputBranchingProgram.eval, MultiOutputBranchingProgram.Nodes.eval]
    rw [h0_1, Fin.lastCases_last],
    matMul_labeled_rect_timeSpace_lower_bound_of_randomized P hsucc⟩

-- Quantitative regime witness: over `ZMod 2` at `n = p = 4096` with schoolbook streaming DAG size
-- `M = 1 + 4096 ^ 3 * (2 + 2 ^ 2)` (matching `exists_schoolbook_matMul_program`), the admitted
-- size floor `n * p + 1 ≤ M` holds and `Nat.clog 2 M = 39` (`96 * 39 = 3744 < 4096`), so the
-- lower bound `4096 ^ 2 * 4096 ≤ 96 * T * Nat.clog 2 M` forces `4096 * 4096 < T` strictly above
-- the `n * p` input-reading floor.
private example :
    let q := Fintype.card (ZMod 2)
    let M := 1 + 4096 ^ 3 * (q + q ^ 2)
    4096 * 4096 + 1 ≤ M ∧
    Nat.clog q M = 39 ∧
    (∀ T : ℕ, 4096 ^ 2 * 4096 ≤ 96 * T * Nat.clog q M → 4096 * 4096 < T) := by
  intro q M
  have hq : q = 2 := ZMod.card 2
  have hle : Nat.clog q M ≤ 39 := by
    rw [hq, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    dsimp only [M]
    rw [hq]
    norm_num
  have hlt : 38 < Nat.clog q M := by
    rw [hq, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    dsimp only [M]
    rw [hq]
    norm_num
  have hclog : Nat.clog q M = 39 := by omega
  refine ⟨by dsimp only [M]; rw [hq]; norm_num, hclog, fun T hT => ?_⟩
  rw [hclog] at hT
  omega

/-- **Square `n × n` all-finite-field arbitrary-order `T · S = Ω(n³)` lower bound**
([Grigoriev1976], [Yesha1984], [Abrahamson1991]): for every `n : ℕ` and finite field `F`, any
labeled `MultiOutputBranchingProgram` computing `A * B` in time `T` obeys
`n ^ 3 ≤ 96 * T * Nat.clog |F| P.size`. -/
theorem matMul_labeled_timeSpace_lower_bound {n T : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F
      ((Fin n × Fin n) × F))
    (hT : P.RunsInTime T)
    (hspec : ∀ (A B : Matrix (Fin n) (Fin n) F) i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n ^ 3 ≤ 96 * T * Nat.clog (Fintype.card F) P.size := by
  simpa [pow_succ] using matMul_labeled_rect_timeSpace_lower_bound (p := n) P hT hspec

/-- **Totally regular fixed-matrix sharpening (`C = 12`) over any finite field `F`**
([Yesha1984], [Valiant1977]): for any totally regular `n × n` matrix `A` over a finite field `F`
(for example `Matrix.cauchyNat (ZMod q) n` via `Matrix.isTotallyRegular_cauchyNat_zmod` when `q`
is prime and `2 * n ≤ q`), any labeled `MultiOutputBranchingProgram` computing `B ↦ A * B` in
time `T` obeys `n ^ 2 * p ≤ 12 * T * Nat.clog |F| P.size` with no probabilistic matrix selection. -/
theorem fixedMatMul_labeled_timeSpace_lower_bound_of_isTotallyRegular {n p T : ℕ}
    {F : Type*} [Field F] [Fintype F] {A : Matrix (Fin n) (Fin n) F}
    (hA : A.IsTotallyRegular)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F
      ((Fin n × Fin p) × F))
    (hT : P.RunsInTime T)
    (hspec : ∀ B : Matrix (Fin n) (Fin p) F, ∀ i j v,
      ((i, j), v) ∈ P.eval (matPairInput A B) ↔ v = (A * B) i j) :
    n ^ 2 * p ≤ 12 * T * Nat.clog (Fintype.card F) P.size := by
  set q := Fintype.card F
  refine matMul_rect_reduce (q := q) (Ncut := 12) Fintype.one_lt_card le_rfl
    (fun hn _ => labeled_time_and_size_ge_of_success (fun k => ⟨⟨0, hn⟩, hA.apply_ne_zero _ k⟩)
      P Finset.univ pow_lt_card_mul_univ (fun _ _ => hT _) (fun B _ => hspec B))
    fun hn12 hp hS1 _ _ => ?_
  have hA_rk := hasSubmatrixRankProperty_of_isTotallyRegular hA
  set S := Nat.clog q P.size
  set h := n / 2
  have hphase := fixedMatMul_labeled_phase_bound hA_rk (by omega) P hT hspec
  have hmul_h : h * (n * p) ≤ (T + h) * (2 * (S + 1) - 1) := by
    calc h * (n * p) ≤ h * ((T / h + 1) * (2 * (S + 1) - 1)) := Nat.mul_le_mul_left h hphase
      _ = (h * (T / h) + h) * (2 * (S + 1) - 1) := by ring
      _ ≤ (T + h) * (2 * (S + 1) - 1) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_div_le T h) h)
  have h13h : 6 * n ≤ 13 * h := by omega
  have hTh : 2 * (T + h) ≤ 3 * T := by
    have : n ≤ n * p := Nat.le_mul_of_pos_right n hp
    omega
  have h2S : 2 * (S + 1) - 1 ≤ 3 * S := by omega
  have h12 : 12 * (n ^ 2 * p) ≤ 12 * (12 * T * S) := by
    calc 12 * (n ^ 2 * p) = 2 * ((6 * n) * (n * p)) := by ring
      _ ≤ 2 * ((13 * h) * (n * p)) := by gcongr
      _ = 13 * (2 * (h * (n * p))) := by ring
      _ ≤ 13 * (2 * ((T + h) * (2 * (S + 1) - 1))) := by gcongr
      _ = 13 * ((2 * (T + h)) * (2 * (S + 1) - 1)) := by ring
      _ ≤ 13 * ((3 * T) * (3 * S)) := by gcongr
      _ = 117 * T * S := by ring
      _ ≤ 144 * T * S := by gcongr; decide
      _ = 12 * (12 * T * S) := by ring
  omega

private theorem slice_len_le_of_notMem_badVO {n p h K : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin n) F}
    {P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F F}
    {B : Matrix (Fin n) (Fin p) F} {slices : List (Fin P.size × List F)}
    (hflat : (slices.map Prod.snd).flatten = rowMajorList (A * B))
    (hsl_eq : ∀ sl ∈ slices, sl.2 = (phaseEmitDone P (matPairInput A B) h sl.1).1)
    (hB : ∀ vo : Fin P.size × Fin (n * p + 1),
      ¬ (5 * K ≤ (phaseEmitDone P (matPairInput A B) h vo.1).1.length ∧
        ∃ hb : vo.2.val + (phaseEmitDone P (matPairInput A B) h vo.1).1.length ≤ n * p,
          ∀ idx : Fin (phaseEmitDone P (matPairInput A B) h vo.1).1.length,
            (phaseEmitDone P (matPairInput A B) h vo.1).1[idx.val] =
              (rowMajorList (A * B))[vo.2.val + idx.val]'(by rw [length_rowMajorList]; omega))) :
    ∀ sl ∈ slices, sl.2.length ≤ 5 * K - 1 := by
  intro sl hsl
  obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hsl
  set off := (pre.map Prod.snd).flatten.length
  have hcat : (pre.map Prod.snd).flatten ++ sl.2 ++ (suf.map Prod.snd).flatten =
      rowMajorList (A * B) := by
    simpa [hsplit, List.append_assoc] using hflat
  have hbound : off + sl.2.length ≤ n * p := by
    have := congrArg List.length hcat
    simp only [List.length_append, length_rowMajorList] at this
    omega
  have hget (idx : Fin sl.2.length) :
      sl.2[idx.val] = (rowMajorList (A * B))[off + idx.val]'(by
        rw [length_rowMajorList]; omega) := by
    have h1 := congrArg (fun l : List F => l[off + idx.val]?) hcat
    rw [List.getElem?_append_left (by
          simp only [List.length_append, off, Nat.add_lt_add_iff_left]; exact idx.isLt),
      List.getElem?_append_right (by simp [off]),
      Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem idx.isLt,
      List.getElem?_eq_getElem (by rw [length_rowMajorList]; omega),
      Option.some.injEq] at h1
    exact h1
  by_contra hge
  push Not at hge
  have hL : (phaseEmitDone P (matPairInput A B) h sl.1).1 = sl.2 := (hsl_eq sl hsl).symm
  apply hB (sl.1, ⟨off, by omega⟩)
  refine ⟨by rw [hL]; omega, by rw [hL]; exact hbound, fun idx => ?_⟩
  have hidx' : idx.val < sl.2.length := hL ▸ idx.isLt
  have hg := hget ⟨idx.val, hidx'⟩
  simpa [hL] using hg

private theorem sum_slice_lengths_le {α β : Type*} (ls : List (α × List β)) (B : ℕ)
    (hls : ∀ sl ∈ ls, sl.2.length ≤ B) :
    (ls.map fun sl => sl.2.length).sum ≤ ls.length * B := by
  induction ls with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]
    have h1 := hls a (by simp)
    have h2 := ih fun x hx => hls x (List.mem_cons_of_mem a hx)
    omega

/-- **All-finite-field unlabeled ordered row-major stream lower bound (`C = 144`)**
([Grigoriev1976], [Yesha1984], [Abrahamson1991]): for all `n, p : ℕ` and every finite field `F`,
any `MultiOutputBranchingProgram` emitting `rowMajorList (A * B)` in time `T` obeys
`n ^ 2 * p ≤ 144 * T * Nat.clog |F| P.size` (absorbing the phase-offset count `n * p + 1 ≤ P.size`
from `evalTime_lt_size`). -/
theorem matMul_ordered_rect_timeSpace_lower_bound {n p T : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F F)
    (hT : P.RunsInTime T)
    (hspec : ∀ (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n) (Fin p) F),
      P.eval (matPairInput A B) = rowMajorList (A * B)) :
    n ^ 2 * p ≤ 144 * T * Nat.clog (Fintype.card F) P.size := by
  classical
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  have h1col : ∀ k : Fin n, ∃ i : Fin n, (1 : Matrix (Fin n) (Fin n) F) i k ≠ 0 :=
    fun k => ⟨k, by simp⟩
  refine matMul_rect_reduce (q := q) (Ncut := 64) hq1 (by decide)
    (fun _ _ => ordered_time_and_size_ge h1col P hT (hspec 1))
    fun hn64 hp hS1 hT_ge hsz_ge => ?_
  set S := Nat.clog q P.size
  obtain ⟨A, hA_rk⟩ := exists_hasSubmatrixRankProperty (F := F) (by omega : 24 ≤ n)
  set h := n / 8
  set K := 2 * S + 1
  have hpair_lt : Fintype.card (Fin P.size × Fin (n * p + 1)) < q ^ K := by
    have hPq : P.size ≤ q ^ S := Nat.le_pow_clog hq1 P.size
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc P.size * (n * p + 1) ≤ P.size * P.size := Nat.mul_le_mul_left _ hsz_ge
      _ ≤ q ^ S * q ^ S := Nat.mul_le_mul hPq hPq
      _ = q ^ (2 * S) := by rw [← pow_add, two_mul]
      _ < q ^ K := Nat.pow_lt_pow_right hq1 (Nat.lt_succ_self _)
  let Ok (off : ℕ) (L : List F) (B : Matrix (Fin n) (Fin p) F) : Prop :=
    5 * K ≤ L.length ∧
    ∃ hb : off + L.length ≤ n * p, ∀ idx : Fin L.length,
      L[idx.val] = (rowMajorList (A * B))[off + idx.val]'(by
        rw [length_rowMajorList]; omega)
  let badVO (vo : Fin P.size × Fin (n * p + 1)) : Finset (Matrix (Fin n) (Fin p) F) :=
    Finset.univ.filter fun B => Ok vo.2.val (phaseEmitDone P (matPairInput A B) h vo.1).1 B
  have hmass : Fintype.card (Fin P.size × Fin (n * p + 1)) * q ^ (n * p) <
      (Finset.univ : Finset (Matrix (Fin n) (Fin p) F)).card * q ^ K := by
    rw [Finset.card_univ, card_matrix_fin_eq, mul_comm _ (q ^ K)]
    exact Nat.mul_lt_mul_of_pos_right hpair_lt (by positivity)
  obtain ⟨B, _, hB⟩ := exists_notMem_biUnion_of_card_mul_lt Finset.univ hmass badVO fun vo =>
    card_phase_bad_univ_of_leaf A P (Ok vo.2.val)
      (fun ρ hdom L => by
        convert card_subcube_ordered_mul_pow_le hA_rk (by decide) ρ hdom vo.2.val L) vo.1
  obtain ⟨slices, hsl_len, hflat, hsl_eq⟩ := exists_phase_decomp P (matPairInput A B) h (T / h)
    P.start (evalTime_le_mul_div_succ P (by omega : 0 < h) (matPairInput A B) (hT _))
  rw [← MultiOutputBranchingProgram.eval, hspec A B] at hflat
  have hslice_le := slice_len_le_of_notMem_badVO hflat hsl_eq fun vo hok =>
    hB vo (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok⟩)
  have hphase : n * p ≤ (T / h + 1) * (5 * K - 1) := by
    calc n * p = (rowMajorList (A * B)).length := (length_rowMajorList _).symm
      _ = (slices.map Prod.snd).flatten.length := by rw [hflat]
      _ = (slices.map fun sl => sl.2.length).sum := by
          simp [List.length_flatten, List.map_map, Function.comp_def]
      _ ≤ slices.length * (5 * K - 1) := sum_slice_lengths_le slices (5 * K - 1) hslice_le
      _ ≤ (T / h + 1) * (5 * K - 1) := Nat.mul_le_mul_right _ hsl_len
  exact scale_div_eight_tradeoff hn64 hp hT_ge hphase (by dsimp only [K]; omega)

/-- **Square `n × n` all-finite-field unlabeled ordered row-major stream lower bound (`C = 144`)**
([Grigoriev1976], [Yesha1984], [Abrahamson1991]): for every `n : ℕ` and finite field `F`, any
`MultiOutputBranchingProgram` emitting `rowMajorList (A * B)` in time `T` obeys
`n ^ 3 ≤ 144 * T * Nat.clog |F| P.size`. -/
theorem matMul_ordered_timeSpace_lower_bound {n T : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F F)
    (hT : P.RunsInTime T)
    (hspec : ∀ A B : Matrix (Fin n) (Fin n) F,
      P.eval (matPairInput A B) = rowMajorList (A * B)) :
    n ^ 3 ≤ 144 * T * Nat.clog (Fintype.card F) P.size := by
  simpa [pow_succ] using matMul_ordered_rect_timeSpace_lower_bound (p := n) P hT hspec

/-! ### 5. Matching schoolbook streaming upper bound -/

private abbrev SchoolbookNode (n : ℕ) (F : Type*) :=
  Option (Fin (n * n) × Fin n × (F ⊕ (F × F)))

private def schoolbookNextIJ (m : ℕ) (F : Type*) [Semiring F] (ij : Fin ((m + 1) * (m + 1))) :
    SchoolbookNode (m + 1) F :=
  if h : ij.val + 1 < (m + 1) * (m + 1) then
    some (⟨ij.val + 1, h⟩, ⟨0, Nat.succ_pos m⟩, .inl 0)
  else none

private def schoolbookRowOf (m : ℕ) (ij : Fin ((m + 1) * (m + 1))) : Fin (m + 1) :=
  ⟨ij.val / (m + 1), Nat.div_lt_of_lt_mul ij.isLt⟩

private def schoolbookColOf (m : ℕ) (ij : Fin ((m + 1) * (m + 1))) : Fin (m + 1) :=
  ⟨ij.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

private def schoolbookRank (m : ℕ) {F : Type*} : SchoolbookNode (m + 1) F → ℕ
  | none => 0
  | some (ij, k, .inl _) =>
    2 * (((m + 1) * (m + 1) - 1 - ij.val) * (m + 1) + (m - k.val)) + 2
  | some (ij, k, .inr _) =>
    2 * (((m + 1) * (m + 1) - 1 - ij.val) * (m + 1) + (m - k.val)) + 1

private theorem schoolbookRank_nextIJ_lt (m : ℕ) (F : Type*) [Semiring F]
    (ij : Fin ((m + 1) * (m + 1))) (k : Fin (m + 1)) (hk : ¬ (k.val + 1 < m + 1)) (p : F × F) :
    schoolbookRank m (schoolbookNextIJ m F ij) < schoolbookRank m (some (ij, k, .inr p)) := by
  dsimp only [schoolbookNextIJ]
  by_cases hnext : ij.val + 1 < (m + 1) * (m + 1)
  · simp only [hnext, ↓reduceDIte, schoolbookRank]
    have hlt_ij := ij.isLt
    have hlt_k := k.isLt
    have hsub :
        (m + 1) * (m + 1) - 1 - ij.val = (m + 1) * (m + 1) - 1 - (ij.val + 1) + 1 := by omega
    have hstep_rk :
        ((m + 1) * (m + 1) - 1 - (ij.val + 1)) * (m + 1) + m <
          ((m + 1) * (m + 1) - 1 - ij.val) * (m + 1) := by
      calc ((m + 1) * (m + 1) - 1 - (ij.val + 1)) * (m + 1) + m
          < ((m + 1) * (m + 1) - 1 - (ij.val + 1)) * (m + 1) + (m + 1) := by omega
        _ = ((m + 1) * (m + 1) - 1 - (ij.val + 1) + 1) * (m + 1) := by ring
        _ = ((m + 1) * (m + 1) - 1 - ij.val) * (m + 1) := congrArg (· * (m + 1)) hsub.symm
    omega
  · simp only [hnext, ↓reduceDIte, schoolbookRank]
    omega

private def schoolbookGraph (m : ℕ) (F : Type*) [Semiring F] :
    MultiOutputBranchingProgram.Graph
      ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin (m + 1))) F F
      (SchoolbookNode (m + 1) F) where
  start := some (⟨0, Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)⟩,
    ⟨0, Nat.succ_pos m⟩, .inl 0)
  node := fun
    | none => .sink []
    | some (ij, k, .inl acc) =>
      .branch (.inl (schoolbookRowOf m ij, k)) (fun _ => [])
        (fun a => some (ij, k, .inr (acc, a)))
    | some (ij, k, .inr (acc, a)) =>
      .branch (.inr (k, schoolbookColOf m ij))
        (fun b => if k.val + 1 < m + 1 then [] else [acc + a * b])
        (fun b => if hk : k.val + 1 < m + 1
          then some (ij, ⟨k.val + 1, hk⟩, .inl (acc + a * b))
          else schoolbookNextIJ m F ij)
  rank := schoolbookRank m
  rank_lt := fun v _ _ _ _ h => by
    cases v with
    | none => simp at h
    | some st =>
      rcases st with ⟨ij, k, ph⟩
      cases ph with
      | inl acc =>
        simp only at h
        cases h
        dsimp only [schoolbookRank]
        omega
      | inr acca =>
        simp only at h
        cases h
        by_cases hk : k.val + 1 < m + 1
        · simp only [hk, ↓reduceDIte, schoolbookRank]
          have := k.isLt
          omega
        · simp only [hk, ↓reduceDIte]
          exact schoolbookRank_nextIJ_lt m F ij k hk acca

private theorem evalNode_schoolbookGraph_inner (m : ℕ) {F : Type*} [Semiring F]
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    ∀ (rem : ℕ) (ij : Fin ((m + 1) * (m + 1))) (k : Fin (m + 1)) (acc : F),
      (m + 1) - k.val = rem + 1 →
      (schoolbookGraph m F).evalNode (matPairInput A B) (some (ij, k, .inl acc)) =
        (acc + ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => k.val ≤ r.val),
          A (schoolbookRowOf m ij) r * B r (schoolbookColOf m ij)) ::
          (schoolbookGraph m F).evalNode (matPairInput A B) (schoolbookNextIJ m F ij)
  | 0, ij, k, acc, hrem => by
    have hk_last : ¬ (k.val + 1 < m + 1) := by omega
    have hsing : Finset.univ.filter (fun r : Fin (m + 1) => k.val ≤ r.val) = {k} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      have := r.isLt
      omega
    rw [(schoolbookGraph m F).evalNode_branch _ (by rfl), List.nil_append,
      (schoolbookGraph m F).evalNode_branch _ (by rfl), hsing, Finset.sum_singleton]
    simp [hk_last]
  | rem + 1, ij, k, acc, hrem => by
    have hk_lt : k.val + 1 < m + 1 := by omega
    have hins : Finset.univ.filter (fun r : Fin (m + 1) => k.val ≤ r.val) =
        insert k (Finset.univ.filter fun r : Fin (m + 1) => k.val + 1 ≤ r.val) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [(schoolbookGraph m F).evalNode_branch _ (by rfl), List.nil_append,
      (schoolbookGraph m F).evalNode_branch _ (by rfl)]
    simp only [hk_lt, ↓reduceIte, ↓reduceDIte, List.nil_append, matPairInput_inl, matPairInput_inr]
    rw [evalNode_schoolbookGraph_inner m A B rem ij ⟨k.val + 1, hk_lt⟩
      (acc + A (schoolbookRowOf m ij) k * B k (schoolbookColOf m ij)) (by dsimp; omega)]
    congr 1
    rw [hins, Finset.sum_insert (by simp), add_assoc]

private theorem evalNode_schoolbookGraph_outer (m : ℕ) {F : Type*} [Semiring F]
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    ∀ (rem : ℕ) (ij : Fin ((m + 1) * (m + 1))), (m + 1) * (m + 1) - ij.val = rem + 1 →
      (schoolbookGraph m F).evalNode (matPairInput A B)
        (some (ij, ⟨0, Nat.succ_pos m⟩, .inl 0)) =
        (rowMajorList (A * B)).drop ij.val
  | 0, ij, hrem => by
    have hlast : ¬ (ij.val + 1 < (m + 1) * (m + 1)) := by omega
    have hstep := evalNode_schoolbookGraph_inner m A B m ij ⟨0, Nat.succ_pos m⟩ 0 (by simp)
    have hnext0 : schoolbookNextIJ m F ij = none := by simp [schoolbookNextIJ, hlast]
    rw [hstep, hnext0, (schoolbookGraph m F).evalNode_sink _ (by rfl)]
    refine List.ext_getElem (by simp [length_rowMajorList]; omega) fun t ht _ => ?_
    have ht0 : t = 0 := by
      simp at ht
      omega
    subst ht0
    simp [getElem_rowMajorList, Matrix.mul_apply, schoolbookRowOf, schoolbookColOf]
  | rem + 1, ij, hrem => by
    have hlt : ij.val + 1 < (m + 1) * (m + 1) := by omega
    have hstep := evalNode_schoolbookGraph_inner m A B m ij ⟨0, Nat.succ_pos m⟩ 0 (by simp)
    have hnext1 : schoolbookNextIJ m F ij =
        some (⟨ij.val + 1, hlt⟩, ⟨0, Nat.succ_pos m⟩, .inl 0) := by
      simp [schoolbookNextIJ, hlt]
    rw [hstep, hnext1, evalNode_schoolbookGraph_outer m A B rem ⟨ij.val + 1, hlt⟩ (by dsimp; omega)]
    refine List.ext_getElem (by simp [length_rowMajorList]; omega) fun t ht _ => ?_
    cases t with
    | zero => simp [getElem_rowMajorList, Matrix.mul_apply, schoolbookRowOf, schoolbookColOf]
    | succ t =>
      have hidx_eq : ij.val + 1 + t = ij.val + (t + 1) := by omega
      simp only [List.getElem_cons_succ, List.getElem_drop, hidx_eq]

/-- Exact schoolbook streaming `MultiOutputBranchingProgram` for `n × n` matrix multiplication over
any finite semiring `F` (`q := Fintype.card F`): for `n ≥ 1`, runs in time `2 * n ^ 3` with DAG
size `1 + n ^ 3 * (q + q ^ 2)` (so `Nat.clog q P.size = O(log_q n)`) and outputs
`rowMajorList (A * B)` (and for `n = 0`, `P.size = 1` and `T = 0`). -/
theorem exists_schoolbook_matMul_program (n : ℕ) (F : Type*) [Semiring F] [Fintype F] :
    ∃ P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F F,
      P.size = 1 + n ^ 3 * (Fintype.card F + Fintype.card F ^ 2) ∧
      P.RunsInTime (2 * n ^ 3) ∧
      ∀ A B : Matrix (Fin n) (Fin n) F,
        P.eval (matPairInput A B) = rowMajorList (A * B) := by
  cases n with
  | zero =>
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    refine ⟨⟨.node .empty (.sink []), 0⟩, by simp, fun _ => by
      simp only [MultiOutputBranchingProgram.evalTime, MultiOutputBranchingProgram.Nodes.evalTime]
      rw [h0, Fin.lastCases_last]
      simp,
      fun _ _ => by
        simp only [MultiOutputBranchingProgram.eval, MultiOutputBranchingProgram.Nodes.eval,
          rowMajorList, List.finRange_zero, List.flatMap_nil]
        rw [h0, Fin.lastCases_last]⟩
  | succ m =>
    obtain ⟨P, hsize, heval, htime⟩ := (schoolbookGraph m F).exists_program_runsInTime
    have hcard :
        Fintype.card (SchoolbookNode (m + 1) F) =
          1 + (m + 1) ^ 3 * (Fintype.card F + Fintype.card F ^ 2) := by
      simp only [SchoolbookNode, Fintype.card_option, Fintype.card_prod, Fintype.card_sum,
        Fintype.card_fin]
      ring
    have hrk0 : (schoolbookGraph m F).rank (schoolbookGraph m F).start = 2 * (m + 1) ^ 3 := by
      dsimp only [schoolbookGraph, schoolbookRank]
      have h1 : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
      have h2 : ((m + 1) * (m + 1) - 1) * (m + 1) + m + 1 = (m + 1) ^ 3 := by
        zify [h1]
        ring
      simp only [Nat.sub_zero]
      omega
    refine ⟨P, hsize.trans hcard, hrk0 ▸ htime, fun A B => ?_⟩
    rw [heval]
    have hpos : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
    simpa [schoolbookGraph] using
      evalNode_schoolbookGraph_outer m A B ((m + 1) * (m + 1) - 1) ⟨0, hpos⟩ (by dsimp only; omega)

/-! ### 6. Reindexing helper for native `MultiTapeTM` compilation -/

private def reindexNodes {ι ι' α α' Out Out' : Type*}
    (eI : ι' ≃ ι) (eA : α' ≃ α) (fO : Out → Out') :
    {s : ℕ} → MultiOutputBranchingProgram.Nodes ι α Out s →
      MultiOutputBranchingProgram.Nodes ι' α' Out' s
  | _, .empty => .empty
  | _, .node Q (.sink out) => .node (reindexNodes eI eA fO Q) (.sink (out.map fO))
  | _, .node Q (.branch i em next) =>
    .node (reindexNodes eI eA fO Q)
      (.branch (eI.symm i) (fun a' => (em (eA a')).map fO) (fun a' => next (eA a')))

private theorem eval_reindexNodes {ι ι' α α' Out Out' : Type*}
    (eI : ι' ≃ ι) (eA : α' ≃ α) (fO : Out → Out') (x' : ι' → α') :
    ∀ {s : ℕ} (Q : MultiOutputBranchingProgram.Nodes ι α Out s) (v : Fin s),
      (reindexNodes eI eA fO Q).eval x' v =
        (Q.eval (fun i => eA (x' (eI.symm i))) v).map fO
  | _, .empty, v => v.elim0
  | _, .node Q (.sink out), v => by
    cases v using Fin.lastCases with
    | last => simp [reindexNodes, MultiOutputBranchingProgram.Nodes.eval]
    | cast u =>
      simp only [reindexNodes, MultiOutputBranchingProgram.Nodes.eval, Fin.lastCases_castSucc]
      exact eval_reindexNodes eI eA fO x' Q u
  | _, .node Q (.branch i em next), v => by
    cases v using Fin.lastCases with
    | last =>
      simp [reindexNodes, MultiOutputBranchingProgram.Nodes.eval, List.map_append,
        eval_reindexNodes eI eA fO x' Q]
    | cast u =>
      simp only [reindexNodes, MultiOutputBranchingProgram.Nodes.eval, Fin.lastCases_castSucc]
      exact eval_reindexNodes eI eA fO x' Q u

private theorem evalTime_reindexNodes {ι ι' α α' Out Out' : Type*}
    (eI : ι' ≃ ι) (eA : α' ≃ α) (fO : Out → Out') (x' : ι' → α') :
    ∀ {s : ℕ} (Q : MultiOutputBranchingProgram.Nodes ι α Out s) (v : Fin s),
      (reindexNodes eI eA fO Q).evalTime x' v =
        Q.evalTime (fun i => eA (x' (eI.symm i))) v
  | _, .empty, v => v.elim0
  | _, .node Q (.sink _), v => by
    cases v using Fin.lastCases with
    | last => simp [reindexNodes, MultiOutputBranchingProgram.Nodes.evalTime]
    | cast u =>
      simp only [reindexNodes, MultiOutputBranchingProgram.Nodes.evalTime, Fin.lastCases_castSucc]
      exact evalTime_reindexNodes eI eA fO x' Q u
  | _, .node Q (.branch i _ next), v => by
    cases v using Fin.lastCases with
    | last =>
      simp [reindexNodes, MultiOutputBranchingProgram.Nodes.evalTime,
        evalTime_reindexNodes eI eA fO x' Q]
    | cast u =>
      simp only [reindexNodes, MultiOutputBranchingProgram.Nodes.evalTime, Fin.lastCases_castSucc]
      exact evalTime_reindexNodes eI eA fO x' Q u

end Cslib.BranchingPrograms

/-! ### 7. Native `Turing.MultiTapeTM` write-only `ZMod 2` matrix-multiplication lower bounds -/

namespace Turing.MultiTapeTM

open Cslib.BranchingPrograms

private def matPairIndexEquiv (n : ℕ) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ≃ Fin (2 * n * n) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

private def zmodTwoEquivFinTwo : ZMod 2 ≃ Fin 2 where
  toFun a := ⟨a.val, ZMod.val_lt a⟩
  invFun a := (a.val : ZMod 2)
  left_inv a := ZMod.natCast_zmod_val a
  right_inv a := by fin_cases a <;> rfl

private theorem encodeWordVec_matPairInput {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    encodeWordVec 1
        (fun i => zmodTwoEquivFinTwo (matPairInput A B ((matPairIndexEquiv n).symm i))) =
      encodeMatPair A B := by
  refine List.ext_getElem ?_ fun idx hidx hidxR => ?_
  · rw [length_encodeWordVec, encodeMatPair_eq, List.length_append, length_encodeMatBits,
      length_encodeMatBits]
    ring
  · have hlt : idx < 2 * n * n * 1 := by
      rw [length_encodeWordVec] at hidx
      exact hidx
    rw [getElem_encodeWordVec (le_refl 1) _ idx hlt]
    have htest (a : ZMod 2) : (zmodTwoEquivFinTwo a).val.testBit 0 = decide (a = 1) := by
      fin_cases a <;> decide
    simp only [Nat.div_one, Nat.mod_one, htest]
    have h2nn : idx < n * n + n * n := by
      convert hlt using 1
      ring
    have hrhs : (encodeMatPair A B)[idx]'hidxR =
        if h : idx < n * n then
          (encodeMatBits A)[idx]'(by rw [length_encodeMatBits]; exact h)
        else (encodeMatBits B)[idx - n * n]'(by rw [length_encodeMatBits]; omega) := by
      have hq : (encodeMatBits A ++ encodeMatBits B)[idx]? =
          some ((encodeMatPair A B)[idx]'hidxR) := by
        rw [← encodeMatPair_eq, List.getElem?_eq_getElem hidxR]
      by_cases hleft : idx < n * n
      · rw [List.getElem?_append_left (by rw [length_encodeMatBits]; exact hleft),
          List.getElem?_eq_getElem (by rw [length_encodeMatBits]; exact hleft),
          Option.some.injEq] at hq
        simp [hleft, hq]
      · rw [List.getElem?_append_right (by rw [length_encodeMatBits]; omega),
          length_encodeMatBits,
          List.getElem?_eq_getElem (by rw [length_encodeMatBits]; omega),
          Option.some.injEq] at hq
        simp [hleft, hq]
    rw [hrhs]
    split_ifs with hleft
    · have ha_get := getElem_rowMajorList A idx hleft
      have hsymm : (matPairIndexEquiv n).symm ⟨idx, by simpa only [mul_one] using hlt⟩ =
          .inl (finProdFinEquiv.symm ⟨idx, hleft⟩) :=
        (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp [matPairIndexEquiv, Nat.mod_add_div]))
      simp [encodeMatBits_eq, ha_get, hsymm, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
    · have hsub : idx - n * n < n * n := by omega
      have hb_get := getElem_rowMajorList B (idx - n * n) hsub
      have hsymm : (matPairIndexEquiv n).symm ⟨idx, by simpa only [mul_one] using hlt⟩ =
          .inr (finProdFinEquiv.symm ⟨idx - n * n, hsub⟩) :=
        (Equiv.symm_apply_eq _).mpr (Fin.ext (by
          simp [matPairIndexEquiv, Nat.mod_add_div,
            Nat.sub_add_cancel (Nat.le_of_not_lt hleft)]))
      simp [encodeMatBits_eq, hb_get, hsymm, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]

/-- **Native `Turing.MultiTapeTM` write-only `ZMod 2` matrix-multiplication time–space lower
bound (`C = 144`)**, lowering directly through
`Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime` ([Grigoriev1976], [Yesha1984],
[Abrahamson1991], [BorodinCook1982]): for any `k`-tape `MultiTapeTM` computing
`encodeMatBits (A * B)` from `encodeMatPair A B` on all `n × n` `ZMod 2` matrices in `T` steps and
visited work-tape space `s`,
`n ^ 3 ≤ 144 * T * Nat.clog 2 ((T + 1) * (2 * n * n + 2) * |BoundedStorage Bool State s| * 3)`. -/
theorem matMul_timeSpace_lower_bound {k n s T : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State)
    (hspace : ∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      tm.RunsInSpace (encodeMatPair A B) s)
    (hspec : ∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      (tm.runFrom (tm.initCfg (encodeMatPair A B)) T).output = encodeMatBits (A * B)) :
    n ^ 3 ≤ 144 * T *
      Nat.clog 2 ((T + 1) * (2 * n * n + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3) := by
  cases n with
  | zero => simp
  | succ m =>
    set n := m + 1
    have hlen_pos : 0 < 2 * n * n := by positivity
    obtain ⟨P, hsize, hT, heval⟩ :=
      tm.exists_multiOutputBranchingProgram_runsInTime (n := 2 * n * n) (R := 2) (b := 1)
        hlen_pos le_rfl s T
    let eI := matPairIndexEquiv n
    let eA := zmodTwoEquivFinTwo
    let fO : Bool → ZMod 2 := Cslib.BitString.bitEquiv.symm
    let P' : MultiOutputBranchingProgram
        ((Fin n × Fin n) ⊕ (Fin n × Fin n)) (ZMod 2) (ZMod 2) :=
      ⟨reindexNodes eI eA fO P.nodes, P.start⟩
    have hP'_time : P'.RunsInTime T := fun x' => by
      dsimp only [P', MultiOutputBranchingProgram.evalTime]
      rw [evalTime_reindexNodes]
      exact hT _
    have hP'_spec (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
        P'.eval (matPairInput A B) = rowMajorList (A * B) := by
      dsimp only [P', MultiOutputBranchingProgram.eval]
      rw [eval_reindexNodes]
      have hrun := heval (fun i => eA (matPairInput A B (eI.symm i)))
        (by rw [encodeWordVec_matPairInput]; exact hspace A B)
      rw [encodeWordVec_matPairInput, hspec A B] at hrun
      change List.map fO (P.eval fun i => eA (matPairInput A B (eI.symm i))) = rowMajorList (A * B)
      rw [hrun, encodeMatBits_eq, List.map_map]
      have hcomp : fO ∘ (fun c : ZMod 2 => decide (c = 1)) = id := by
        funext c
        fin_cases c <;> decide
      rw [hcomp, List.map_id]
    have hlb := matMul_ordered_timeSpace_lower_bound P' hP'_time hP'_spec
    rw [ZMod.card 2] at hlb
    simpa [P', hsize, mul_one] using hlb

/-- **Linear-space-parameter form of the native `MultiTapeTM` `ZMod 2` matrix-multiplication
lower bound** ([Grigoriev1976], [Yesha1984], [Abrahamson1991], [BorodinCook1982]): for any `k`-tape
`State`-state `MultiTapeTM` computing `encodeMatBits (A * B)` from `encodeMatPair A B` on all
`n × n` `ZMod 2` matrices within `T` steps and visited work-tape space `s`, eliminates
`|BoundedStorage|` explicitly in terms of `s`, yielding
`n ^ 3 ≤ 144 * T * (storageBoundExp Bool k * (k + 1) * s +`
`Nat.clog 2 (storageBoundBase Bool State k) + Nat.clog 2 (T + 1) +`
`Nat.clog 2 (2 * n * n + 2) + 2)`. -/
theorem matMul_linearSpace_lower_bound {k n s T : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State)
    (hspace : ∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      tm.RunsInSpace (encodeMatPair A B) s)
    (hspec : ∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      (tm.runFrom (tm.initCfg (encodeMatPair A B)) T).output = encodeMatBits (A * B)) :
    n ^ 3 ≤ 144 * T *
      (storageBoundExp Bool k * (k + 1) * s +
        Nat.clog 2 (storageBoundBase Bool State k) +
        Nat.clog 2 (T + 1) + Nat.clog 2 (2 * n * n + 2) + 2) :=
  (matMul_timeSpace_lower_bound tm hspace hspec).trans
    (Nat.mul_le_mul_left _ (clog_boundedStorage_config_card_le (k := k) (m := 2 * n * n)
      (s := s) (T := T) (State := State)))

end Turing.MultiTapeTM
