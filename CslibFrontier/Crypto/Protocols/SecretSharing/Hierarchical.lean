/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Hierarchical threshold secret sharing via Birkhoff interpolation (Tassa): algebraic core

This module formalizes the algebraic and `MonotoneSpanProgram` core of Tassa's hierarchical
threshold secret-sharing scheme (TCC 2004; *Journal of Cryptology*, 2007) based on Birkhoff
(derivative) polynomial interpolation over a commutative ring or field `F`, connected directly to
the repository's `Cslib.Circuits.MonotoneSpanProgram` and
`Cslib.Crypto.Protocols.SecretSharing.AccessStructure.Linear` infrastructure.

Each participant `i : Party` holds an evaluation point `pt i : F` and a hierarchy level (derivative
order) `level i : ℕ`. Given a polynomial `f : Polynomial F` of degree less than `k = tailDim + 1`
encoding secret `s = f.eval 0`, party `i`'s share is `(Polynomial.derivative^[level i] f).eval
(pt i)` (`birkhoffShare`). On the monomial basis `1, X, …, X ^ (k - 1)`, this yields the computable
Birkhoff entry `birkhoffEntry (pt i) (level i) j = (j.descFactorial (level i) : F) * pt i ^
(j - level i)` (`birkhoffEntry_eq_eval_iterate_derivative`) and interpolation matrix
`birkhoffMatrix k pt level`.

Bundling each party's single Birkhoff row as `birkhoffMSP tailDim pt level : MonotoneSpanProgram F
Party` lets downstream clients reuse `linearShare`, `linearReconstruct`, `linearAccessScheme`,
`linearUniformAccessScheme`, `linearView_eq_of_not_accepts`, and (via
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy`) zero mutual information
without duplicating linear secret-sharing machinery.

## Scope

* **Reconstruction and Shamir specialization:** `birkhoffMatrix_mulVec_coeff` connects matrix
  multiplication to `birkhoffShare`; `inv_mulVec_birkhoffShare_eq_coeff` and
  `inv_mulVec_birkhoffShare_zero` recover all coefficients and `f.eval 0` via `M⁻¹ *ᵥ shares`
  whenever `IsUnit M.det`; `accepts_birkhoffMSP_of_isUnit_det` lifts `IsUnit M.det` to
  `MonotoneSpanProgram.Accepts`. When `level = 0`, `birkhoffMatrix` reduces to
  `Matrix.vandermonde pt` (`birkhoffMatrix_zero_level`, `isUnit_det_birkhoffMatrix_zero_level`).
* **Pólya condition and privacy certificates:** `PolyaSatisfied k level S` requires
  `r + 1 ≤ #{i ∈ S | level i ≤ r}` for every `r < k`. Violating the Pólya condition yields a nonzero
  kernel polynomial of degree `< k` (`exists_nonzero_kernel_of_not_polya`) and forces `M.det = 0`
  (`det_birkhoffMatrix_eq_zero_of_not_polya`). Any kernel polynomial `h` with `h.degree < k` and
  `h.eval 0 = 1` certifies `¬ (birkhoffMSP tailDim pt level).Accepts S`
  (`not_accepts_birkhoffMSP_of_kernel_poly`), which gives secret-independence for downstream
  `AccessStructure.Linear` schemes via `linearView_eq_of_not_accepts`. In particular, any coalition
  lacking level-0 participants is rejected (`not_accepts_birkhoffMSP_of_no_level_zero`, via `C 1`).
  Note that in general a Pólya-violating coalition can still recover `f.eval 0` without recovering
  all coefficients (for instance `pt i = 0` at level `0`, or balanced combinations eliminating
  higher terms), so `Accepts → PolyaSatisfied` is intentionally not claimed.
* **Small-characteristic boundary:** Over any commutative semiring of positive characteristic `p`,
  `birkhoffShare_eq_zero_of_charP` shows that every derivative order `d ≥ p` maps every polynomial
  identically to `0`.
* **Elsewhere:** General Pólya sufficiency is proved over `ℝ` in
  `CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.Polya`
  and over large prime fields in
  `CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.PrimeField`;
  polynomial-time sharing and reconstruction are certified in
  `CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.Efficiency`.
* **Out of scope:** Fixed-arity determinant formulas (small concrete examples are checked in the
  test suite), conjunctive hierarchical sharing, dynamic/proactive resharing, and verifiable
  sharing.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffEntry`: computable monomial entry
  `(j.descFactorial d : F) * x ^ (j - d)`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShare`: derivative share
  `(Polynomial.derivative^[d] f).eval x`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMatrix`: Birkhoff interpolation matrix
  `i, j ↦ birkhoffEntry (pt i) (level i) j`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMSP`: `MonotoneSpanProgram F Party`
  assigning each party its single Birkhoff row.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.PolyaSatisfied`: the Pólya condition
  `∀ r < k, r + 1 ≤ #{i ∈ S | level i ≤ r}`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffEntry_eq_eval_iterate_derivative`:
  `birkhoffEntry x d j` equals `(derivative^[d] (X ^ j)).eval x`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMatrix_mulVec_coeff`: multiplying
  `birkhoffMatrix` by the coefficients of a polynomial `f` of degree `< k` gives its Birkhoff
  shares.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.linearShare_birkhoffMSP_eq_birkhoffShare`:
  `linearShare` of `birkhoffMSP` equals `birkhoffShare` of
  `(Polynomial.degreeLTEquiv F (tailDim + 1)).symm (Fin.cons secret r)`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.inv_mulVec_birkhoffShare_eq_coeff`:
  invertible `birkhoffMatrix` recovers every coefficient of `f` via `M⁻¹ *ᵥ shares`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.inv_mulVec_birkhoffShare_zero`: invertible
  `birkhoffMatrix` recovers `f.eval 0` at coordinate `0` of `M⁻¹ *ᵥ shares`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.accepts_birkhoffMSP_of_isUnit_det`: any
  `tailDim + 1` parties with invertible Birkhoff matrix are accepted by `birkhoffMSP`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMatrix_zero_level`: when all levels
  are `0`, `birkhoffMatrix` equals `Matrix.vandermonde`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.isUnit_det_birkhoffMatrix_zero_level`:
  distinct evaluation points at level `0` yield an invertible Birkhoff (Vandermonde) matrix.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.exists_nonzero_kernel_of_not_polya`: violating
  `PolyaSatisfied` yields a nonzero kernel polynomial of degree `< k`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoffMatrix_eq_zero_of_not_polya`:
  violating `PolyaSatisfied` forces the square Birkhoff determinant to be `0`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.not_accepts_birkhoffMSP_of_kernel_poly`: a
  kernel polynomial `h` of degree `< tailDim + 1` with `h.eval 0 = 1` certifies non-acceptance.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.not_accepts_birkhoffMSP_of_no_level_zero`: a
  coalition with no level-0 participants is never accepted by `birkhoffMSP`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShare_eq_zero_of_charP`: in positive
  characteristic `p`, every derivative order `d ≥ p` yields share `0`.

## References

* T. Tassa, *Hierarchical Threshold Secret Sharing*, TCC 2004 and *Journal of Cryptology*, 2007.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Hierarchical

open Cslib.Circuits Polynomial
open scoped Matrix

section Definitions

variable {F ι Party : Type*} [CommSemiring F]

/-- Computable Birkhoff monomial entry: `(j.descFactorial d : F) * x ^ (j - d)`, matching the
`d`-th derivative of `X ^ j` evaluated at `x`. -/
@[expose] def birkhoffEntry (x : F) (d j : ℕ) : F :=
  (Nat.descFactorial j d : F) * x ^ (j - d)

/-- Birkhoff derivative share of polynomial `f` for a party at point `x` and hierarchy level `d`. -/
@[expose] noncomputable def birkhoffShare (f : Polynomial F) (x : F) (d : ℕ) : F :=
  (Polynomial.derivative^[d] f).eval x

/-- The `ι × Fin k` Birkhoff interpolation matrix with entry `(i, j) = birkhoffEntry (pt i)
(level i) j`. -/
@[expose] def birkhoffMatrix (k : ℕ) (pt : ι → F) (level : ι → ℕ) : Matrix ι (Fin k) F :=
  fun i j => birkhoffEntry (pt i) (level i) j.val

/-- Monotone span program realizing Tassa's Birkhoff secret sharing with threshold `tailDim + 1`:
each party `i` holds the single row `j ↦ birkhoffEntry (pt i) (level i) j`. -/
@[expose] def birkhoffMSP (tailDim : ℕ) (pt : Party → F) (level : Party → ℕ) :
    MonotoneSpanProgram F Party where
  tailDim := tailDim
  rowDim _ := 1
  matrix i _ j := birkhoffEntry (pt i) (level i) j.val

/-- The Pólya condition for threshold `k`: for every `r < k`, coalition `S` contains at least
`r + 1` participants of level at most `r`. -/
@[expose] def PolyaSatisfied (k : ℕ) (level : Party → ℕ) (S : Finset Party) : Prop :=
  ∀ r < k, r + 1 ≤ (S.filter fun i => level i ≤ r).card

/-- Decidability of `PolyaSatisfied`. -/
instance instDecidablePolyaSatisfied (k : ℕ) (level : Party → ℕ) (S : Finset Party) :
    Decidable (PolyaSatisfied k level S) :=
  inferInstanceAs (Decidable (∀ r < k, r + 1 ≤ (S.filter fun i => level i ≤ r).card))

end Definitions

section PolynomialIdentities

variable {F ι Party : Type*} [CommSemiring F]

/-- `birkhoffEntry x d j` equals the `d`-th derivative of `X ^ j` evaluated at `x`. -/
theorem birkhoffEntry_eq_eval_iterate_derivative (x : F) (d j : ℕ) :
    birkhoffEntry x d j = birkhoffShare (Polynomial.X ^ j) x d := by
  rw [birkhoffEntry, birkhoffShare, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private theorem birkhoffShare_degreeLTEquiv {k : ℕ} (c : Fin k → F) (x : F) (d : ℕ) :
    birkhoffShare ((Polynomial.degreeLTEquiv F k).symm c).val x d =
      ∑ j : Fin k, birkhoffEntry x d j.val * c j := by
  change birkhoffShare (∑ j : Fin k, Polynomial.monomial j.val (c j)) x d = _
  rw [birkhoffShare, Polynomial.iterate_derivative_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coe_evalRingHom, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    ← birkhoffShare, ← birkhoffEntry_eq_eval_iterate_derivative, mul_comm]

/-- Multiplying `birkhoffMatrix k pt level` by the coefficient vector of any polynomial `f` of
degree less than `k` yields the vector of Birkhoff shares `i ↦ birkhoffShare f (pt i) (level i)`. -/
theorem birkhoffMatrix_mulVec_coeff {k : ℕ} (pt : ι → F) (level : ι → ℕ)
    {f : Polynomial F} (hf : f.degree < k) :
    birkhoffMatrix k pt level *ᵥ (fun j : Fin k => f.coeff j.val) =
      fun i => birkhoffShare f (pt i) (level i) := by
  have hsymm :
      ((Polynomial.degreeLTEquiv F k).symm (fun j : Fin k => f.coeff j.val) : Polynomial F) = f :=
    congrArg Subtype.val
      ((Polynomial.degreeLTEquiv F k).symm_apply_apply ⟨f, Polynomial.mem_degreeLT.mpr hf⟩)
  funext i
  conv_rhs => rw [← hsymm]
  exact (birkhoffShare_degreeLTEquiv (fun j : Fin k => f.coeff j.val) (pt i) (level i)).symm

/-- Small-characteristic collapse: over a commutative semiring of positive characteristic `p`,
every Birkhoff share of derivative order `d ≥ p` is identically `0`. -/
theorem birkhoffShare_eq_zero_of_charP {p : ℕ} [CharP F p] (hp : 0 < p) {d : ℕ} (hpd : p ≤ d)
    (f : Polynomial F) (x : F) :
    birkhoffShare f x d = 0 := by
  rw [birkhoffShare, Polynomial.iterate_derivative_eq_factorial_smul_sum, nsmul_eq_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast,
    (CharP.cast_eq_zero_iff F p d.factorial).mpr (Nat.dvd_factorial hp hpd), zero_mul]

end PolynomialIdentities

section CommRingReconstruction

variable {F : Type*} [CommRing F]

/-- When every party has hierarchy level `0`, `birkhoffMatrix` reduces to `Matrix.vandermonde`. -/
theorem birkhoffMatrix_zero_level {k : ℕ} (pt : Fin k → F) :
    birkhoffMatrix k pt (fun _ => 0) = Matrix.vandermonde pt := by
  ext i j
  simp only [birkhoffMatrix, birkhoffEntry, Nat.descFactorial_zero, Nat.cast_one, one_mul,
    Nat.sub_zero, Matrix.vandermonde_apply]

/-- Deterministic Birkhoff reconstruction of all coefficients over any commutative ring: when
`birkhoffMatrix k pt level` has unit determinant, multiplying its inverse by the share vector of
any degree-`< k` polynomial `f` recovers `j ↦ f.coeff j.val`. -/
theorem inv_mulVec_birkhoffShare_eq_coeff {k : ℕ} {pt : Fin k → F} {level : Fin k → ℕ}
    (hdet : IsUnit (birkhoffMatrix k pt level).det) {f : Polynomial F} (hf : f.degree < k) :
    (birkhoffMatrix k pt level)⁻¹ *ᵥ (fun i => birkhoffShare f (pt i) (level i)) =
      fun j => f.coeff j.val := by
  rw [← birkhoffMatrix_mulVec_coeff pt level hf, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Deterministic secret recovery over any commutative ring: coordinate `0` of `M⁻¹ *ᵥ shares`
recovers `f.eval 0`. -/
theorem inv_mulVec_birkhoffShare_zero {tailDim : ℕ} {pt : Fin (tailDim + 1) → F}
    {level : Fin (tailDim + 1) → ℕ}
    (hdet : IsUnit (birkhoffMatrix (tailDim + 1) pt level).det)
    {f : Polynomial F} (hf : f.degree < (tailDim + 1 : ℕ)) :
    ((birkhoffMatrix (tailDim + 1) pt level)⁻¹ *ᵥ
      fun i => birkhoffShare f (pt i) (level i)) 0 = f.eval 0 := by
  rw [inv_mulVec_birkhoffShare_eq_coeff hdet hf]
  exact Polynomial.coeff_zero_eq_eval_zero f

end CommRingReconstruction

section ReconstructionAndPolya

variable {F Party : Type*} [Field F]

/-- `linearShare` for `birkhoffMSP` agrees identically with `birkhoffShare` of
`(Polynomial.degreeLTEquiv F (tailDim + 1)).symm (Fin.cons secret r)`. -/
theorem linearShare_birkhoffMSP_eq_birkhoffShare (tailDim : ℕ) (pt : Party → F)
    (level : Party → ℕ) (r : Fin tailDim → F) (secret : F) (i : Party) :
    linearShare (birkhoffMSP tailDim pt level) r secret i ⟨0, Nat.zero_lt_one⟩ =
      birkhoffShare
        ((Polynomial.degreeLTEquiv F (tailDim + 1)).symm (Fin.cons secret r) : Polynomial F)
        (pt i) (level i) := by
  rw [birkhoffShare_degreeLTEquiv]
  rfl

/-- Any `tailDim + 1` distinct parties whose Birkhoff matrix is invertible form an accepted
coalition of `birkhoffMSP tailDim pt level` (so `linearReconstruct` recovers the secret). -/
theorem accepts_birkhoffMSP_of_isUnit_det [DecidableEq Party] {tailDim : ℕ}
    {pt : Party → F} {level : Party → ℕ} (idx : Fin (tailDim + 1) ↪ Party)
    (hdet : IsUnit (birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx)).det) :
    (birkhoffMSP tailDim pt level).Accepts (Finset.univ.image idx) := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  obtain ⟨w, hw⟩ : ∃ w : Fin (tailDim + 1) → F, ∀ j : Fin (tailDim + 1),
      (∑ r : Fin (tailDim + 1),
        w r * birkhoffEntry (pt (idx r)) (level (idx r)) j.val) =
      if 0 = j.val then 1 else 0 := by
    refine ⟨(birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx))⁻¹ 0, fun j => ?_⟩
    change ((birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx))⁻¹ *
      birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx)) 0 j = _
    rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
    simp only [Fin.ext_iff, Fin.val_zero]
  refine ⟨fun p _ => w (Function.invFun idx p.val), ?_⟩
  funext j
  rw [Finset.sum_apply]
  have hreidx :
      (∑ c : Finset.univ.image idx,
        (Matrix.vecMul (fun _ : Fin 1 => w (Function.invFun idx c.val))
          ((birkhoffMSP tailDim pt level).matrix c.val)) j) =
      ∑ r : Fin (tailDim + 1), w r * birkhoffEntry (pt (idx r)) (level (idx r)) j.val := by
    rw [Finset.sum_coe_sort (Finset.univ.image idx) fun p =>
        (Matrix.vecMul (fun _ : Fin 1 => w (Function.invFun idx p))
          ((birkhoffMSP tailDim pt level).matrix p)) j,
      Finset.sum_image (fun _ _ _ _ hab => idx.injective hab)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, birkhoffMSP,
      Function.leftInverse_invFun idx.injective r]
  refine hreidx.trans ?_
  rw [hw ⟨j.val, j.isLt⟩, MonotoneSpanProgram.target, Pi.single_apply]
  simp only [Fin.ext_iff, Fin.val_zero, eq_comm]

/-- Shamir/Vandermonde specialization: when all levels are `0` and the evaluation points are
distinct, the square Birkhoff matrix is invertible. -/
theorem isUnit_det_birkhoffMatrix_zero_level {k : ℕ} {pt : Fin k → F}
    (hinj : Function.Injective pt) :
    IsUnit (birkhoffMatrix k pt (fun _ => 0)).det := by
  rw [birkhoffMatrix_zero_level, isUnit_iff_ne_zero]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj

/-- General Pólya necessity: if coalition `S` violates `PolyaSatisfied k level`, then there exists
a nonzero polynomial `h` of degree less than `k` whose Birkhoff share vanishes for every `i ∈ S`. -/
theorem exists_nonzero_kernel_of_not_polya {k : ℕ} {pt : Party → F} {level : Party → ℕ}
    {S : Finset Party} (hnp : ¬ PolyaSatisfied k level S) :
    ∃ h : Polynomial F, h ≠ 0 ∧ h.degree < k ∧
      ∀ i ∈ S, birkhoffShare h (pt i) (level i) = 0 := by
  rw [PolyaSatisfied] at hnp
  push Not at hnp
  obtain ⟨r, hrk, hcard⟩ := hnp
  obtain ⟨c, hc0, hcKer⟩ := LinearMap.exists_ne_zero_map_eq_zero_of_card_lt
    (Matrix.mulVecLin (birkhoffMatrix (r + 1)
      (fun p : {i // i ∈ S.filter fun i => level i ≤ r} => pt p.val)
      (fun p => level p.val))) (by simpa only [Fintype.card_coe, Fintype.card_fin] using hcard)
  refine ⟨((Polynomial.degreeLTEquiv F (r + 1)).symm c).val,
    Subtype.coe_ne_coe.mpr
      ((map_ne_zero_iff (Polynomial.degreeLTEquiv F (r + 1)).symm
        (LinearEquiv.injective _)).mpr hc0),
    (Polynomial.mem_degreeLT.mp
      ((Polynomial.degreeLTEquiv F (r + 1)).symm c).property).trans_le
      (WithBot.coe_le_coe.mpr hrk), ?_⟩
  intro i hiS
  rw [birkhoffShare_degreeLTEquiv]
  by_cases hir : level i ≤ r
  · exact congrFun hcKer ⟨i, Finset.mem_filter.mpr ⟨hiS, hir⟩⟩
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [birkhoffEntry, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul,
      zero_mul]

/-- If `k` distinct parties violate `PolyaSatisfied k level`, their square Birkhoff matrix is
singular (`det = 0`). -/
theorem det_birkhoffMatrix_eq_zero_of_not_polya [DecidableEq Party] {k : ℕ}
    {pt : Party → F} {level : Party → ℕ} (idx : Fin k ↪ Party)
    (hnp : ¬ PolyaSatisfied k level (Finset.univ.image idx)) :
    (birkhoffMatrix k (pt ∘ idx) (level ∘ idx)).det = 0 := by
  obtain ⟨h, hh0, hhdeg, hzero⟩ := exists_nonzero_kernel_of_not_polya (pt := pt) hnp
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j : Fin k => h.coeff j.val, ?_, ?_⟩
  · exact fun hvec => hh0
      ((Polynomial.degreeLTEquiv_eq_zero_iff_eq_zero (Polynomial.mem_degreeLT.mpr hhdeg)).mp hvec)
  · rw [birkhoffMatrix_mulVec_coeff _ _ hhdeg]
    exact funext fun r => hzero (idx r) (Finset.mem_image_of_mem idx (Finset.mem_univ r))

/-- Privacy certificate from a kernel polynomial: any polynomial `h` of degree `< tailDim + 1` with
`h.eval 0 = 1` whose Birkhoff shares vanish on `S` certifies `¬ (birkhoffMSP tailDim pt
level).Accepts S` (giving exact `PMF` secret-independence via `linearView_eq_of_not_accepts`). -/
theorem not_accepts_birkhoffMSP_of_kernel_poly {tailDim : ℕ} {pt : Party → F}
    {level : Party → ℕ} {S : Finset Party} {h : Polynomial F}
    (hdeg : h.degree < (tailDim + 1 : ℕ)) (h0 : h.eval 0 = 1)
    (hzero : ∀ i ∈ S, birkhoffShare h (pt i) (level i) = 0) :
    ¬ (birkhoffMSP tailDim pt level).Accepts S := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector _
    (fun j : Fin (tailDim + 1) => h.coeff j.val) ?_ ?_
  · rw [Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero, h0]
  · intro i hiS
    ext _
    have hmul := congrFun (birkhoffMatrix_mulVec_coeff pt level hdeg) i
    exact hmul.trans (hzero i hiS)

/-- Any coalition containing no level-0 participants is unauthorized for `birkhoffMSP` (witnessed by
the constant polynomial `1`), regardless of how many higher-level shares it holds. -/
theorem not_accepts_birkhoffMSP_of_no_level_zero {tailDim : ℕ} {pt : Party → F}
    {level : Party → ℕ} {S : Finset Party} (hpos : ∀ i ∈ S, 1 ≤ level i) :
    ¬ (birkhoffMSP tailDim pt level).Accepts S := by
  refine not_accepts_birkhoffMSP_of_kernel_poly (h := Polynomial.C 1) ?_ Polynomial.eval_one ?_
  · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos tailDim))
  · intro i hiS
    rw [birkhoffShare, Polynomial.iterate_derivative_C (hpos i hiS), Polynomial.eval_zero]

end ReconstructionAndPolya

end Cslib.Crypto.Protocols.SecretSharing.Hierarchical
