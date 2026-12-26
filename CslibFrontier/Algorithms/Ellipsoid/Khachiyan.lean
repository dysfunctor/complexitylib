/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import CslibFrontier.Algorithms.Ellipsoid.Rounded
public import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Perturbation

/-!
# Khachiyan's algorithm decides feasibility of integer linear inequalities

`isFeasible A b` runs the ellipsoid method with rounding on an integer system
`∑ j, A i j * x j ≤ b i`, in exact rational arithmetic, and decides whether the system has a
rational solution (`isFeasible_iff`). This is the algorithm in the proof of Theorem 4.18 of
[KorteVygen2008], due to [Khachiyan1979], for the feasibility problem of Proposition 4.16. Its
running time is not analysed here.

The algorithm:

1. Add two zero columns, so that the dimension `n` is at least `2`, as the analysis of the rounded
   method needs. This does not change whether the system has a solution.
2. Loosen every inequality by `ε = 1 / (m C + 1)`, where `C` bounds a Farkas certificate. By
   `Cslib.ForMathlib.Matrix.exists_mulVec_le_add_iff` this does not change whether the system has
   a solution, and by `Cslib.ForMathlib.Matrix.exists_box_subset_mulVec_le_add` the loosened system
   then contains a ball of radius `r = ε / (n (B + 1))` inside the ball of radius `R` about `0`.
3. Start from the ball of radius `R` about `0`. For `N > 5 n² ln (R / r)` steps: if the center
   solves the loosened system, answer yes; otherwise cut with the first violated inequality, and
   round the new shape and center to the grid `2⁻ᵖ`.
4. Answer no.

A yes answer is right by step 2. If the system has a solution, every cut keeps the ball of
solutions, and `IsRoundedRun.exists_lt_of_ball_subset` shows that this cannot go on for `N` steps.

The new shape `(2n² + 3) / (2n²) (A - 2 / (n + 1) (A a)(A a)ᵀ / (aᵀ A a))` is rational, and is
rounded down entrywise. The new center `c - (A a) / ((n + 1) √(aᵀ A a))` needs a square root, but
rounding it needs none: for `u ≥ 0` and `s > 0`, `⌊2ᵖ u / √s⌋ = Nat.sqrt ⌊4ᵖ u² / s⌋`.

## Main definitions

* `Cslib.Algorithms.Ellipsoid.Khachiyan.RatState`, with `RatState.toReal` into
  `Cslib.Algorithms.Ellipsoid.State`: an ellipsoid with rational shape and center.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.step`: one rounded step over `ℚ`, rounding the shape with
  `Rat.roundDown`.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.search`: the run, cutting with the first violated
  inequality, as a loop over `StoredState`, which keeps the shape and center as arrays. A `Matrix`
  is a function, so passing matrices from step to step would recompute every earlier step.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.isFeasible`: the algorithm, with its parameters `ε`, `R`,
  `N` and `p` computed from the size of the system.

## Main results

* `Cslib.Algorithms.Ellipsoid.Khachiyan.isRoundedCut_step`: a step is a rounded cut, with
  `δ = 2⁻ᵖ`.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.search_eq_true`: if the solutions contain a ball of
  radius `r` inside the first ball and `N` and `p` are large enough, the search finds a solution.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.isFeasible_iff`: `isFeasible A b = true` exactly when the
  system has a rational solution.

## Differences from the source

* **Inputs.** The source takes a rational system and states its parameters through the encoding
  length. Here the system is integer, and `ε`, `R`, `N` and `p` are computed from the number of
  rows `m`, of columns `n` and the largest entry `B`, through the bounds of
  `Matrix.exists_int_farkas_certificate` and `Matrix.exists_int_mulVec_le`. They are polynomial in
  the encoding length after taking logarithms.
* **Box constraints.** The source adds `-R ≤ x ≤ R` to the loosened system and checks the centers
  against both. Here only the loosened system is checked: the ball of solutions lies in the first
  ball anyway.
* **Dimension.** The source assumes `n ≥ 2` for the analysis of the rounded method. Here two zero
  columns are added.
* **Parameters.** The source takes `N = ⌈10 n² (2 log n + 5 size)⌉` steps and
  `p = ⌈6N + log (9n³)⌉`. Here `N = 5 n² (⌊log₂ (R / r)⌋ + 1) + 1` and
  `p = 2N + ⌈log₂ (108 n³)⌉`, which meet the hypotheses of `IsRoundedRun.exists_lt_of_ball_subset`.
* **Rounding.** The source computes the new center and shape "up to `p` decimal places", and its
  analysis uses an error of `2⁻ᵖ`. Here the shape is rounded down entrywise to the grid `2⁻ᵖ`, which
  keeps it symmetric, and the center is rounded through `Nat.sqrt`.
* **Sign of the cut.** The source cuts with `a_k := -a` for a violated inequality `a x ≤ β`, and
  keeps `a_k x ≥ a_k x_k`. Here the cut normal is `a` itself, and the kept half is
  `a x ≤ a x_k`, as in `IsRoundedCut`.
* **Result.** The source's algorithm finds an optimum basic solution of a linear program, through
  Proposition 4.16. Here only feasibility is decided, and no running time is claimed.

## References

* [B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2008],
  4th ed., Section 4.5, Proposition 4.17 and Theorem 4.18
* [L. G. Khachiyan, *A polynomial algorithm in linear programming*][Khachiyan1979]
-/

public section

namespace Cslib.Algorithms.Ellipsoid.Khachiyan

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One rounded step over `ℚ` -/

section Step

/-- The state of the method over `ℚ`: the ellipsoid `E(shape, center)`. -/
structure RatState (ι : Type*) where
  /-- The shape matrix of the current ellipsoid. -/
  shape : Matrix ι ι ℚ
  /-- The center of the current ellipsoid. -/
  center : ι → ℚ

/-- The same ellipsoid over `ℝ`. -/
@[expose] noncomputable def RatState.toReal (s : RatState ι) : State ι where
  shape := s.shape.map (Rat.cast : ℚ → ℝ)
  center := fun i => (s.center i : ℝ)

/-- The enlarged shape `(2n² + 3) / (2n²) · (A - 2 / (n + 1) · (A a)(A a)ᵀ / (aᵀ A a))` over `ℚ`,
which needs no square root. -/
@[expose] def shapeQ (A : Matrix ι ι ℚ) (a : ι → ℚ) : Matrix ι ι ℚ :=
  ((2 * (Fintype.card ι : ℚ) ^ 2 + 3) / (2 * (Fintype.card ι : ℚ) ^ 2)) •
    (A - (2 / ((Fintype.card ι : ℚ) + 1) / (a ⬝ᵥ (A *ᵥ a))) • vecMulVec (A *ᵥ a) (A *ᵥ a))

/-- The new center, with the square root rounded exactly: `⌊|u| / √s⌋` on the grid `2⁻ᵖ` is
`Nat.sqrt ⌊u² 4ᵖ / s⌋ / 2ᵖ`, for `u = (A a)ᵢ / (n + 1)` and `s = aᵀ A a`. -/
@[expose] def centerQ (p : ℕ) (A : Matrix ι ι ℚ) (c a : ι → ℚ) : ι → ℚ := fun i =>
  let u := (A *ᵥ a) i / ((Fintype.card ι : ℚ) + 1)
  let t : ℚ := (Nat.sqrt ⌊u ^ 2 * 4 ^ p / (a ⬝ᵥ (A *ᵥ a))⌋₊ : ℚ) / 2 ^ p
  if u < 0 then c i + t else c i - t

/-- One rounded step with cut normal `a`: the enlarged shape rounded down entrywise to the grid
`2⁻ᵖ`, and the rounded center. -/
@[expose] def step (p : ℕ) (s : RatState ι) (a : ι → ℚ) : RatState ι where
  shape := (shapeQ s.shape a).map (Rat.roundDown (2 ^ p))
  center := centerQ p s.shape s.center a

omit [DecidableEq ι] in
private theorem map_mulVec_cast (A : Matrix ι ι ℚ) (v : ι → ℚ) :
    A.map (Rat.cast : ℚ → ℝ) *ᵥ (fun i => (v i : ℝ)) = fun i => ((A *ᵥ v) i : ℝ) := by
  ext i
  exact (RingHom.map_mulVec (Rat.castHom ℝ) A v i).symm

omit [DecidableEq ι] in
/-- Over `ℝ`, `shapeQ` is the enlarged shape `enlargedCutShape`. -/
theorem map_shapeQ {A : Matrix ι ι ℚ} {a : ι → ℚ} (hs : 0 < a ⬝ᵥ (A *ᵥ a)) :
    (shapeQ A a).map (Rat.cast : ℚ → ℝ) =
      enlargedCutShape (A.map (Rat.cast : ℚ → ℝ)) (fun i => (a i : ℝ)) := by
  have hsR : (0 : ℝ) < ((a ⬝ᵥ (A *ᵥ a) : ℚ) : ℝ) := by exact_mod_cast hs
  have hsq := Real.sq_sqrt hsR.le
  have hs0 := (Real.sqrt_pos.2 hsR).ne'
  have hdot : (fun i => (a i : ℝ)) ⬝ᵥ (fun i => ((A *ᵥ a) i : ℝ)) =
      ((a ⬝ᵥ (A *ᵥ a) : ℚ) : ℝ) := (RingHom.map_dotProduct (Rat.castHom ℝ) _ _).symm
  rw [enlargedCutShape, Matrix.centralCutDir, map_mulVec_cast, hdot]
  ext i j
  simp only [shapeQ, map_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_add,
    Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
  field_simp
  rw [hsq]
  ring

/-- For `r ≥ 0`, `Nat.sqrt ⌊r⌋₊` is within `1` below `√r`. -/
private theorem nat_sqrt_floor_le {r : ℝ} (hr : 0 ≤ r) :
    (Nat.sqrt ⌊r⌋₊ : ℝ) ≤ √r ∧ √r < Nat.sqrt ⌊r⌋₊ + 1 := by
  refine ⟨Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (Nat.floor_le hr)), ?_⟩
  have hk := Nat.lt_succ_sqrt ⌊r⌋₊
  have h1 : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
  have h2 : (⌊r⌋₊ : ℝ) + 1 ≤ ((Nat.sqrt ⌊r⌋₊ : ℝ) + 1) ^ 2 := by
    have : ⌊r⌋₊ + 1 ≤ (Nat.sqrt ⌊r⌋₊ + 1) * (Nat.sqrt ⌊r⌋₊ + 1) := hk
    exact_mod_cast (show ⌊r⌋₊ + 1 ≤ (Nat.sqrt ⌊r⌋₊ + 1) ^ 2 by rw [sq]; exact this)
  calc √r < √(((Nat.sqrt ⌊r⌋₊ : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt hr (h1.trans_le h2)
    _ = _ := Real.sqrt_sq (by positivity)

omit [DecidableEq ι] in
/-- The rounded center is within `2⁻ᵖ` of the exact new center in each coordinate. -/
theorem abs_centerQ_sub_le (p : ℕ) {A : Matrix ι ι ℚ} {c a : ι → ℚ} (hs : 0 < a ⬝ᵥ (A *ᵥ a))
    (i : ι) :
    |(centerQ p A c a i : ℝ) - Matrix.centralCutCenter (A.map (Rat.cast : ℚ → ℝ))
      (fun i => (c i : ℝ)) (fun i => (a i : ℝ)) i| ≤ (2 ^ p)⁻¹ := by
  set s : ℚ := a ⬝ᵥ (A *ᵥ a)
  set u : ℚ := (A *ᵥ a) i / ((Fintype.card ι : ℚ) + 1)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  set r : ℝ := (u : ℝ) ^ 2 * 4 ^ p / s
  have hr : 0 ≤ r := by positivity
  have hfloor : ⌊u ^ 2 * 4 ^ p / s⌋₊ = ⌊r⌋₊ := by
    have e : (((u ^ 2 * 4 ^ p / s : ℚ)) : ℝ) = r := by push_cast; rfl
    rw [← e, ← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]
  obtain ⟨hlo, hhi⟩ := nat_sqrt_floor_le hr
  have hsqrt : √r = |(u : ℝ)| * 2 ^ p / √s := by
    rw [show r = ((u : ℝ) ^ 2 * 4 ^ p) / s from rfl, Real.sqrt_div' _ hsR.le,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, show (4 : ℝ) ^ p = (2 ^ p) ^ 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm], Real.sqrt_sq h2.le]
  have hcen : Matrix.centralCutCenter (A.map (Rat.cast : ℚ → ℝ)) (fun i => (c i : ℝ))
      (fun i => (a i : ℝ)) i = c i - (u : ℝ) / √s := by
    have hdot : (fun i => (a i : ℝ)) ⬝ᵥ (fun i => ((A *ᵥ a) i : ℝ)) =
        ((a ⬝ᵥ (A *ᵥ a) : ℚ) : ℝ) := (RingHom.map_dotProduct (Rat.castHom ℝ) _ _).symm
    simp only [Matrix.centralCutCenter, Matrix.centralCutDir, map_mulVec_cast, hdot,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [u, s, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    field_simp
  set t : ℝ := (Nat.sqrt ⌊r⌋₊ : ℝ)
  have hsq0 : (0 : ℝ) < √s := Real.sqrt_pos.2 hsR
  have hclose : |(|(u : ℝ)| / √s) - t / 2 ^ p| ≤ (2 ^ p)⁻¹ := by
    have e : |(u : ℝ)| / √s = √r / 2 ^ p := by rw [hsqrt]; field_simp
    rw [e, ← sub_div, abs_div, abs_of_pos h2, div_le_iff₀ h2, inv_mul_cancel₀ h2.ne', abs_le]
    constructor <;> linarith
  have hval : (centerQ p A c a i : ℝ) =
      if u < 0 then (c i : ℝ) + t / 2 ^ p else (c i : ℝ) - t / 2 ^ p := by
    simp only [centerQ]
    split_ifs <;> simp [t, hfloor, u, s]
  rw [hval, hcen]
  split_ifs with hu
  · have hu' : (u : ℝ) < 0 := by exact_mod_cast hu
    rw [abs_of_neg hu'] at hclose
    rw [show (c i : ℝ) + t / 2 ^ p - (c i - u / √s) = -(-(u : ℝ) / √s - t / 2 ^ p) by ring,
      abs_neg]
    simpa [neg_div] using hclose
  · have hu' : (0 : ℝ) ≤ u := by exact_mod_cast not_lt.1 hu
    rw [abs_of_nonneg hu'] at hclose
    rw [show (c i : ℝ) - t / 2 ^ p - (c i - u / √s) = (u : ℝ) / √s - t / 2 ^ p by ring]
    exact hclose

omit [DecidableEq ι] in
private theorem isSymm_shapeQ {A : Matrix ι ι ℚ} (hA : A.IsSymm) (a : ι → ℚ) :
    (shapeQ A a).IsSymm := by
  ext i j
  have hij : A j i = A i j := by simpa using congrFun (congrFun hA i) j
  simp only [shapeQ, transpose_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
    smul_eq_mul, hij]
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem cast_ne_zero {a : ι → ℚ} (ha : a ≠ 0) : (fun i => (a i : ℝ)) ≠ 0 := by
  intro h
  exact ha (funext fun i => by simpa using congrFun h i)

omit [DecidableEq ι] in
/-- A positive definite shape gives `aᵀ A a > 0` for a nonzero normal `a`. -/
theorem dotProduct_mulVec_pos {s : RatState ι} {a : ι → ℚ} (hA : s.toReal.shape.PosDef)
    (ha : a ≠ 0) : 0 < a ⬝ᵥ (s.shape *ᵥ a) := by
  have := hA.dotProduct_mulVec_pos (cast_ne_zero ha)
  have hdot : (fun i => (a i : ℝ)) ⬝ᵥ (fun i => ((s.shape *ᵥ a) i : ℝ)) =
      ((a ⬝ᵥ (s.shape *ᵥ a) : ℚ) : ℝ) := (RingHom.map_dotProduct (Rat.castHom ℝ) _ _).symm
  rw [star_trivial, RatState.toReal, map_mulVec_cast, hdot] at this
  exact_mod_cast this

omit [DecidableEq ι] in
/-- A rounded step from a positive definite shape, with a nonzero normal, is a rounded cut in the
sense of `IsRoundedCut`, with `δ = 2⁻ᵖ`. -/
theorem isRoundedCut_step (p : ℕ) {s : RatState ι} {a : ι → ℚ} (hA : s.toReal.shape.PosDef)
    (ha : a ≠ 0) :
    IsRoundedCut (2 ^ p)⁻¹ s.toReal.shape s.toReal.center (fun i => (a i : ℝ))
      (step p s a).toReal.shape (step p s a).toReal.center := by
  have ha' := cast_ne_zero ha
  have hs := dotProduct_mulVec_pos hA ha
  have hsymm : s.shape.IsSymm := by
    ext i j
    have := congrFun (congrFun hA.isHermitian i) j
    simp only [RatState.toReal, conjTranspose_apply, star_trivial, map_apply] at this
    exact_mod_cast this
  refine ⟨ha', ?_, fun i j => ?_, fun i => abs_centerQ_sub_le p hs i⟩
  · ext i j
    have := congrFun (congrFun (isSymm_shapeQ hsymm a) i) j
    simp only [transpose_apply] at this
    simp [RatState.toReal, step, this]
  · have e := congrFun (congrFun (map_shapeQ hs) i) j
    simp only [map_apply] at e
    simp only [RatState.toReal, step, map_apply, ← e]
    have h := Cslib.ForMathlib.Rat.abs_roundDown_sub_le (c := 2 ^ p) (by positivity)
      (shapeQ s.shape a i j)
    have h' : ((|Rat.roundDown (2 ^ p) (shapeQ s.shape a i j) - shapeQ s.shape a i j| : ℚ) : ℝ) ≤
        (((2 ^ p)⁻¹ : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'

end Step

/-! ### The algorithm -/

section Algorithm

variable {m k : ℕ}

/-- A state stored as data, with entries in `α`: a `Matrix` is a function, so a run that passed
matrices from step to step would recompute every earlier step for each entry. -/
structure StoredState (α : Type*) (k : ℕ) where
  /-- The rows of the shape matrix. -/
  shape : Vector (Vector α k) k
  /-- The center. -/
  center : Vector α k

/-- The state that a stored state represents. -/
@[expose] def StoredState.toState (s : StoredState ℚ k) : RatState (Fin k) where
  shape := of fun i j => s.shape[i][j]
  center := fun i => s.center[i]

/-- A state stored as data. -/
@[expose] def StoredState.ofState (s : RatState (Fin k)) : StoredState ℚ k where
  shape := Vector.ofFn fun i => Vector.ofFn fun j => s.shape i j
  center := Vector.ofFn s.center

@[simp] theorem StoredState.toState_ofState (s : RatState (Fin k)) :
    (StoredState.ofState s).toState = s := by
  cases s
  simp only [StoredState.toState, StoredState.ofState, RatState.mk.injEq]
  exact ⟨by ext; simp, by ext; simp⟩

/-- The first row of the system `∑ j, A i j * x j ≤ b i` that `x` violates, if any. -/
@[expose] def violated (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) (x : Fin k → ℚ) :
    Option (Fin m) :=
  (List.finRange m).find? fun i => decide (b i < ∑ j, (A i j : ℚ) * x j)

theorem violated_eq_none_iff {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {x : Fin k → ℚ} :
    violated A b x = none ↔ ∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i := by
  simp [violated, List.find?_eq_none]

theorem lt_of_violated_eq_some {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {x : Fin k → ℚ}
    {i : Fin m} (h : violated A b x = some i) : b i < ∑ j, (A i j : ℚ) * x j := by
  simpa using List.find?_some h

/-- The normal of the next cut: the first violated row, or `0` if there is none. -/
@[expose] def cut (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) (x : Fin k → ℚ) : Fin k → ℚ :=
  match violated A b x with
  | some i => fun j => (A i j : ℚ)
  | none => 0

/-- The states of the run that starts from the ball of radius `R` about `0` and cuts with the
first violated row of `∑ j, A i j * x j ≤ b i`. -/
@[expose] def iterate (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) (R : ℚ) :
    ℕ → RatState (Fin k)
  | 0 => ⟨(R ^ 2) • 1, 0⟩
  | k + 1 =>
    let s := iterate p A b R k
    step p s (cut A b s.center)

/-- Whether one of the next `N` centers, from the stored state `s`, solves the system: the loop
that carries the state from step to step. -/
@[expose] def searchFrom (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) :
    ℕ → StoredState ℚ k → Bool
  | 0, _ => false
  | N + 1, s =>
    let c := s.toState.center
    (violated A b c).isNone ||
      searchFrom p A b N (StoredState.ofState (step p s.toState (cut A b c)))

/-- Whether one of the first `N` centers of the run solves `∑ j, A i j * x j ≤ b i`. -/
@[expose] def search (p N : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (b : Fin m → ℚ) (R : ℚ) : Bool :=
  searchFrom p A b N (StoredState.ofState (iterate p A b R 0))

theorem searchFrom_iterate_eq_true {p : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {R : ℚ}
    (N k : ℕ) : searchFrom p A b N (StoredState.ofState (iterate p A b R k)) = true ↔
      ∃ j < N, violated A b (iterate p A b R (k + j)).center = none := by
  induction N generalizing k with
  | zero => simp [searchFrom]
  | succ N ih =>
    have h := ih (k + 1)
    simp only [iterate] at h
    simp only [searchFrom, StoredState.toState_ofState, Bool.or_eq_true,
      Option.isNone_iff_eq_none, h]
    constructor
    · rintro (h0 | ⟨j, hj, hj'⟩)
      · exact ⟨0, by omega, h0⟩
      · exact ⟨j + 1, by omega, by rwa [show k + (j + 1) = k + 1 + j by omega]⟩
    · rintro ⟨j, hj, hj'⟩
      rcases j with _ | j
      · exact Or.inl hj'
      · exact Or.inr ⟨j, by omega, by rwa [show k + 1 + j = k + (j + 1) by omega]⟩

theorem search_eq_true_iff {p N : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {R : ℚ} :
    search p N A b R = true ↔ ∃ k < N, violated A b (iterate p A b R k).center = none := by
  simpa [search] using searchFrom_iterate_eq_true (R := R) (p := p) (A := A) (b := b) N 0

/-- The cut separates the center from every real solution of the system. -/
theorem cut_dotProduct_lt {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {x : Fin k → ℚ}
    {y : Fin k → ℝ} (hy : ∀ i, ∑ j, (A i j : ℝ) * y j ≤ b i) (h : violated A b x ≠ none) :
    (fun j => (cut A b x j : ℝ)) ⬝ᵥ y < (fun j => (cut A b x j : ℝ)) ⬝ᵥ fun j => (x j : ℝ) := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
  have hlt : ((b i : ℚ) : ℝ) < ∑ j, (A i j : ℝ) * x j := by
    exact_mod_cast lt_of_violated_eq_some hi
  simp only [cut, hi, dotProduct, Rat.cast_intCast]
  linarith [hy i]

/-- A violated row is not zero when every zero row has a nonnegative right-hand side, that is,
when no inequality reads `0 ≤ b i` with `b i < 0`. -/
theorem cut_ne_zero_of_violated {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {x : Fin k → ℚ}
    (hz : ∀ i, (∀ j, A i j = 0) → 0 ≤ b i) (h : violated A b x ≠ none) : cut A b x ≠ 0 := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
  have hlt := lt_of_violated_eq_some hi
  simp only [cut, hi]
  intro h0
  have hrow (j : Fin k) : A i j = 0 := by
    have := congrFun h0 j
    simp only [Pi.zero_apply] at this
    exact_mod_cast this
  simp only [hrow, Int.cast_zero, zero_mul, Finset.sum_const_zero] at hlt
  exact (hz i hrow).not_gt hlt

/-- A system with a real solution has no inequality `0 ≤ b i` with `b i < 0`. -/
private theorem nonneg_of_zero_row {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ}
    {y : Fin k → ℝ} (hy : ∀ i, ∑ j, (A i j : ℝ) * y j ≤ b i) (i : Fin m) (hi : ∀ j, A i j = 0) :
    0 ≤ b i := by
  have := hy i
  simp only [hi, Int.cast_zero, zero_mul, Finset.sum_const_zero] at this
  exact_mod_cast this

variable {p : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {R : ℚ}

/-- If the first `N` cuts are nonzero, then the run is a rounded run of `N` steps. -/
theorem isRoundedRun_iterate (hn : 2 ≤ Fintype.card (Fin k)) (hR : 0 < R) {N : ℕ}
    (hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2)
    (hk : ∀ k < N, cut A b (iterate p A b R k).center ≠ 0) :
    IsRoundedRun (R : ℝ) (2 ^ p)⁻¹ N (fun k => (iterate p A b R k).toReal.shape)
      (fun k => (iterate p A b R k).toReal.center)
      (fun k j => (cut A b (iterate p A b R k).center j : ℝ)) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h0 : (iterate p A b R 0).toReal.shape = ((R : ℝ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [iterate, RatState.toReal, hij]
  induction N with
  | zero => exact ⟨h0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    have hδR' : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2 :=
      le_trans (by gcongr <;> norm_num) hδR
    have hrun := ih hδR' fun k hk' => hk k (by omega)
    refine ⟨h0, fun k hk' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hlt | rfl
    · exact hrun.step k hlt
    · exact isRoundedCut_step p (hrun.posDef hn hR' hδR' le_rfl) (hk k (by omega))

/-- **Completeness of the search.** If the system has a real solution set containing a ball of
radius `r` inside the first ball, and `N` and `p` are large enough, then one of the first `N`
centers solves the system. -/
theorem search_eq_true (hn : 2 ≤ Fintype.card (Fin k)) (hR : 0 < R) {N : ℕ}
    (hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2)
    (hδ1 : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ ≤ 1)
    {r : ℝ} {z : Fin k → ℝ} (hr : 0 < r)
    (hball : ∀ y, (y - z) ⬝ᵥ (y - z) ≤ r ^ 2 → ∀ i, ∑ j, (A i j : ℝ) * y j ≤ b i)
    (hfirst : ∀ y, (y - z) ⬝ᵥ (y - z) ≤ r ^ 2 → y ⬝ᵥ y ≤ (R : ℝ) ^ 2)
    (hN : 5 * (Fintype.card (Fin k) : ℝ) ^ 2 * Real.log (R / r) < N) :
    search p N A b R = true := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  by_contra hfalse
  have hk : ∀ k < N, violated A b (iterate p A b R k).center ≠ none := by
    intro k hk hnone
    exact hfalse (search_eq_true_iff.2 ⟨k, hk, hnone⟩)
  have hz := hball z (by simp [sq_nonneg])
  have hrun := isRoundedRun_iterate hn hR hδR fun k hkN =>
    cut_ne_zero_of_violated (nonneg_of_zero_row hz) (hk k hkN)
  have hK : ellipsoid ((r ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) z ⊆
      ellipsoid (iterate p A b R 0).toReal.shape (iterate p A b R 0).toReal.center := by
    rw [hrun.shape_zero, ellipsoid_sq_smul_one hr.ne', ellipsoid_sq_smul_one hR'.ne']
    intro y hy
    simpa [iterate, RatState.toReal] using hfirst y hy
  obtain ⟨k, hkN, y, hyK, hlt⟩ :=
    hrun.exists_lt_of_ball_subset hn hR' hδR hδ1 hr subset_rfl hK hN
  rw [ellipsoid_sq_smul_one hr.ne'] at hyK
  exact (cut_dotProduct_lt (hball y hyK) (hk k hkN)).not_gt hlt

/-- **Soundness of the search.** A center found by the search solves the system. -/
theorem exists_of_search_eq_true {p N : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {b : Fin m → ℚ} {R : ℚ}
    (h : search p N A b R = true) : ∃ x : Fin k → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j ≤ b i := by
  obtain ⟨k, -, hk⟩ := search_eq_true_iff.1 h
  exact ⟨_, violated_eq_none_iff.1 hk⟩

end Algorithm

/-! ### Deciding feasibility -/

section Feasibility

open scoped Nat

variable {m n : ℕ}

/-- The matrix with two zero columns added, so that the dimension is at least `2`. -/
@[expose] def pad (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin (n + 2)) ℤ :=
  of fun i => Fin.append (A i) 0

/-- The largest absolute value of an entry of `A` or `b`. -/
@[expose] def entryBound (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : ℕ :=
  Finset.univ.sup fun i => max (Finset.univ.sup fun j => (A i j).natAbs) (b i).natAbs

/-- The bound `m! ((n + 1)(B + 1)² + 1)ᵐ` on a Farkas certificate
(`Matrix.exists_int_farkas_certificate`). -/
@[expose] def certBound (m n B : ℕ) : ℕ := m ! * ((n + 1) * (B + 1) ^ 2 + 1) ^ m

/-- The bound `(2n + m)! (m (B + 1)² + 1)^(2n + m)` on a small solution
(`Matrix.exists_int_mulVec_le`). -/
@[expose] def solBound (m n B : ℕ) : ℕ := (2 * n + m)! * (m * (B + 1) ^ 2 + 1) ^ (2 * n + m)

/-- `1 / ε`, where `ε` is the amount by which the system is loosened. -/
@[expose] def epsInv (m n B : ℕ) : ℕ := m * certBound m n B + 1

/-- The radius `R` of the first ball. -/
@[expose] def radius (m n B : ℕ) : ℕ := n * (solBound m n B + 1)

/-- The ratio `R / r` of the radius of the first ball to that of a ball of solutions. -/
@[expose] def ratio (m n B : ℕ) : ℕ := radius m n B * epsInv m n B * n * (B + 1)

/-- The number of steps, more than `5 n² ln (R / r)`. -/
@[expose] def steps (m n B : ℕ) : ℕ := 5 * n ^ 2 * (Nat.log 2 (ratio m n B) + 1) + 1

/-- The precision: shapes and centers are rounded to the grid `2⁻ᵖ`. -/
@[expose] def precision (m n B : ℕ) : ℕ := 2 * steps m n B + Nat.clog 2 (108 * n ^ 3)

/-- **Khachiyan's algorithm.** Whether `∑ j, A i j * x j ≤ b i` has a rational solution: run the
ellipsoid method with rounding on the system loosened by `ε`, after adding two zero columns. -/
@[expose] def isFeasible (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Bool :=
  search (precision m (n + 2) (entryBound A b)) (steps m (n + 2) (entryBound A b)) (pad A)
    (fun i => b i + 1 / epsInv m (n + 2) (entryBound A b)) (radius m (n + 2) (entryBound A b))

private theorem abs_pad_le (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (i : Fin m)
    (j : Fin (n + 2)) : |pad A i j| ≤ entryBound A b := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have h1 : (A i j).natAbs ≤ Finset.univ.sup fun j => (A i j).natAbs :=
      Finset.le_sup (f := fun j => (A i j).natAbs) (Finset.mem_univ j)
    have h2 := Finset.le_sup (f := fun i => max (Finset.univ.sup fun j => (A i j).natAbs)
      (b i).natAbs) (Finset.mem_univ i)
    have : (A i j).natAbs ≤ entryBound A b := h1.trans ((le_max_left _ _).trans h2)
    simp only [pad, of_apply, Fin.append_left]
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  · simp [pad]

private theorem abs_le_entryBound (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (i : Fin m) :
    |b i| ≤ entryBound A b := by
  have h2 := Finset.le_sup (f := fun i => max (Finset.univ.sup fun j => (A i j).natAbs)
    (b i).natAbs) (Finset.mem_univ i)
  have : (b i).natAbs ≤ entryBound A b := (le_max_right _ _).trans h2
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

private theorem sum_pad {K : Type*} [Field K] (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m)
    (x : Fin (n + 2) → K) :
    ∑ j, (pad A i j : K) * x j = ∑ j, (A i j : K) * x (Fin.castAdd 2 j) := by
  simp [pad, Fin.sum_univ_add]

/-- `ln L < ⌊log₂ L⌋ + 1` for `L ≥ 1`. -/
private theorem log_lt_log_two_add_one {L : ℕ} (hL : 0 < L) : Real.log L < Nat.log 2 L + 1 := by
  have h0 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
  have hlt : (L : ℝ) < 2 ^ (Nat.log 2 L + 1) := by exact_mod_cast h0
  have h1 := Real.log_lt_log (by exact_mod_cast hL) hlt
  rw [Real.log_pow] at h1
  have h2 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at h1
  nlinarith

/-- The precision is enough for `IsRoundedRun`: `108 n³ 2⁻ᵖ 4ᴺ ≤ 1`. -/
theorem mul_inv_two_pow_precision_le (m d B : ℕ) :
    108 * (d : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ * 4 ^ steps m d B ≤ 1 := by
  have hc : (108 * d ^ 3 : ℕ) ≤ 2 ^ Nat.clog 2 (108 * d ^ 3) := Nat.le_pow_clog (by norm_num) _
  have hp : (2 : ℝ) ^ precision m d B = 4 ^ steps m d B * 2 ^ Nat.clog 2 (108 * d ^ 3) := by
    rw [precision, pow_add, pow_mul]
    norm_num
  rw [hp, mul_inv, show ∀ a b c e : ℝ, a * (b * c) * e = a * c * (b * e) by intros; ring,
    inv_mul_cancel₀ (by positivity), mul_one, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact_mod_cast hc

/-- The radius is positive in positive dimension. -/
theorem radius_pos {m d B : ℕ} (hd : 0 < d) : 0 < radius m d B := by
  simp only [radius]
  positivity

/-- The precision condition of `IsRoundedRun` for `N` steps from the first ball:
`108 d³ 2⁻ᵖ 4ᴺ ≤ R²`. -/
theorem mul_inv_two_pow_precision_le_radius_sq (m d B : ℕ) :
    108 * (d : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ * 4 ^ steps m d B ≤ (radius m d B : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have h108 := mul_inv_two_pow_precision_le m d B
  have hR1 : (1 : ℝ) ≤ radius m d B := by exact_mod_cast radius_pos (m := m) (B := B) hd
  nlinarith

/-- The number of steps is more than `5 n² ln (R / r)`. -/
theorem log_ratio_lt_steps (m d B : ℕ) (hd : 0 < d) :
    5 * (d : ℝ) ^ 2 * Real.log (ratio m d B) < steps m d B := by
  have hL : 0 < ratio m d B := by simp only [ratio, radius, epsInv]; positivity
  have h1 := log_lt_log_two_add_one hL
  have h5 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 5 * (d : ℝ) ^ 2)
  have hs : ((steps m d B : ℕ) : ℝ) =
      5 * (d : ℝ) ^ 2 * ((Nat.log 2 (ratio m d B) : ℕ) + 1) + 1 := by
    simp only [steps]
    push_cast
    ring
  rw [hs]
  linarith

/-- Each coordinate of a point in the ball of radius `r` about `z` is within `r` of `z`. -/
private theorem abs_sub_le_of_dotProduct_le {d : ℕ} {y z : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hy : (y - z) ⬝ᵥ (y - z) ≤ r ^ 2) (j : Fin d) : |y j - z j| ≤ r := by
  have h1 : (y j - z j) ^ 2 ≤ (y - z) ⬝ᵥ (y - z) := by
    rw [dotProduct, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [Pi.sub_apply, sq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  exact abs_le.2 (abs_le_of_sq_le_sq' (h1.trans hy) hr)

/-- A point within `1` of a point with coordinates at most `S` in each coordinate lies in the ball
of radius `R = d (S + 1)` about `0`. -/
private theorem dotProduct_self_le_radius {m d B : ℕ} (hd : 1 ≤ d) {y z : Fin d → ℝ}
    (hz : ∀ j, |z j| ≤ solBound m d B) (hy : ∀ j, |y j - z j| ≤ 1) :
    y ⬝ᵥ y ≤ (radius m d B : ℝ) ^ 2 := by
  set S : ℝ := (solBound m d B : ℝ)
  have hyj (j) : y j ^ 2 ≤ (S + 1) ^ 2 := by
    have h1 := hy j
    have h2 := hz j
    rw [abs_le] at h1 h2
    exact sq_le_sq' (by linarith) (by linarith)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  calc y ⬝ᵥ y = ∑ j, y j ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ _j : Fin d, (S + 1) ^ 2 := Finset.sum_le_sum fun j _ => hyj j
    _ = d * (S + 1) ^ 2 := by simp
    _ ≤ (d * (S + 1)) ^ 2 := by nlinarith [sq_nonneg (S + 1)]
    _ = (radius m d B : ℝ) ^ 2 := by simp [radius, S]

/-- **Khachiyan's algorithm decides feasibility.** `isFeasible A b` is true exactly when the
integer system `∑ j, A i j * x j ≤ b i` has a rational solution. -/
theorem isFeasible_iff (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    isFeasible A b = true ↔
      ∃ x : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (b i : ℚ) := by
  set B := entryBound A b
  set d := n + 2 with hd
  have hcard : Fintype.card (Fin (n + 2)) = d := Fintype.card_fin _
  have hA := abs_pad_le A b
  have hb := abs_le_entryBound A b
  have hE1 : (1 : ℝ) ≤ epsInv m d B := by exact_mod_cast Nat.le_add_left 1 _
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_of_search_eq_true h
    have hεC : (Fintype.card (Fin m) : ℚ) * ((Fintype.card (Fin m))! *
        ((Fintype.card (Fin (n + 2)) + 1) * (B + 1) ^ 2 + 1) ^ Fintype.card (Fin m) : ℕ) *
        (1 / (epsInv m d B : ℚ)) < 1 := by
      rw [Fintype.card_fin, hcard, epsInv, ← certBound, mul_one_div,
        div_lt_one (by positivity)]
      push_cast
      linarith
    have hloose : ∃ x : Fin (n + 2) → ℚ, (pad A).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i => (b i : ℚ) + 1 / (epsInv m d B : ℚ) := by
      refine ⟨x, fun i => ?_⟩
      simp only [Matrix.mulVec_apply_eq_sum, map_apply]
      exact hx i
    obtain ⟨y, hy⟩ := (Cslib.ForMathlib.Matrix.exists_mulVec_le_add_iff hA hb
      (by positivity : (0 : ℚ) ≤ 1 / (epsInv m d B : ℚ)) hεC).1 hloose
    refine ⟨fun j => y (Fin.castAdd 2 j), fun i => ?_⟩
    have hi := hy i
    simp only [Matrix.mulVec_apply_eq_sum, map_apply, sum_pad] at hi ⊢
    exact hi
  · rintro ⟨x, hx⟩
    -- a ball of radius `r` of solutions of the loosened system
    set ε : ℝ := 1 / (epsInv m d B : ℝ)
    have hε : 0 < ε := by positivity
    have hsol : ∃ y : Fin (n + 2) → ℝ, (pad A).map (Int.cast : ℤ → ℝ) *ᵥ y ≤
        fun i => (b i : ℝ) := by
      refine ⟨Fin.append (fun j => (x j : ℝ)) 0, fun i => ?_⟩
      have hi := hx i
      simp only [Matrix.mulVec_apply_eq_sum, map_apply] at hi
      simp only [Matrix.mulVec_apply_eq_sum, map_apply, sum_pad, Fin.append_left]
      exact_mod_cast hi
    obtain ⟨z, -, hzS, hbox⟩ :=
      Cslib.ForMathlib.Matrix.exists_box_subset_mulVec_le_add hA hb hsol hε.le
    simp only [hcard, Fintype.card_fin] at hzS hbox
    set r : ℝ := ε / (d * (B + 1))
    have hd1 : (1 : ℝ) ≤ d := by
      rw [hd]
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hr : 0 < r := by positivity
    have hε1 : ε ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hE1
    have hr1 : r ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B]
    have h108 := mul_inv_two_pow_precision_le m d B
    have h4 : (1 : ℝ) ≤ 4 ^ steps m d B := one_le_pow₀ (by norm_num)
    have hR : (0 : ℚ) < radius m d B := by
      exact_mod_cast radius_pos (m := m) (B := B) (by omega : 0 < d)
    have h108' : (0 : ℝ) ≤ 108 * (d : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ := by positivity
    have hn2 : 2 ≤ Fintype.card (Fin (n + 2)) := by
      rw [hcard]
      omega
    have hδR : 108 * (Fintype.card (Fin (n + 2)) : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ *
        4 ^ steps m d B ≤ ((radius m d B : ℚ) : ℝ) ^ 2 := by
      rw [hcard]
      exact_mod_cast mul_inv_two_pow_precision_le_radius_sq m d B
    have hδ1 : 108 * (Fintype.card (Fin (n + 2)) : ℝ) ^ 3 * (2 ^ precision m d B)⁻¹ ≤ 1 := by
      rw [hcard]
      nlinarith
    refine search_eq_true hn2 hR hδR hδ1 hr (z := z) (fun y hy i => ?_) (fun y hy => ?_) ?_
    · have hi := hbox y (fun j => abs_sub_le_of_dotProduct_le hr.le hy j) i
      simp only [Matrix.mulVec_apply_eq_sum, map_apply] at hi
      push_cast
      exact hi
    · push_cast
      exact dotProduct_self_le_radius (by omega) hzS
        fun j => (abs_sub_le_of_dotProduct_le hr.le hy j).trans hr1
    · have hratio : ((radius m d B : ℚ) : ℝ) / r = ratio m d B := by
        simp only [r, ε, ratio]
        push_cast
        field_simp
      rw [hcard, hratio]
      exact log_ratio_lt_steps m d B (by omega)

end Feasibility

end Cslib.Algorithms.Ellipsoid.Khachiyan
