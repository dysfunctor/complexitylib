/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Ellipsoid.Khachiyan

/-!
# Khachiyan's algorithm in fixed point

Every shape and center of the rounded run of `Cslib.Algorithms.Ellipsoid.Khachiyan.search` lies on
the grid `2⁻ᵖ`. This file runs the same method on the integers `S = 2ᵖ · shape` and
`X = 2ᵖ · center`, proves that it computes the same run, and bounds `S` and `X`. One step, with cut
normal `a`, `v = S a` and `σ = aᵀ S a`, is

* `S' i j = ⌊(2n² + 3)((n + 1) σ S i j - 2 v i v j) / (2n²(n + 1) σ)⌋`,
* `X' i = X i ∓ Nat.sqrt ⌊2ᵖ v i² / ((n + 1)² σ)⌋`, with `+` when `v i < 0`,

and a center violates `∑ j, A i j * x j ≤ β i / E` when `β i 2ᵖ < E ∑ j, A i j X j`. These are
integer operations.

The analysis of the rounded run needs nonzero cuts. A violated row is zero only for an inequality
`0 ≤ b i` with `b i < 0`, which every center violates. Then both searches are false, so
`intSearch_eq_search` needs no hypothesis on the rows, while `toRat_intIterate` and
`abs_intIterate_le` assume that the earlier cuts are nonzero.

All definitions are exposed, so that tests can evaluate them by `decide +kernel`.

## Main definitions

* `Cslib.Algorithms.Ellipsoid.Khachiyan.IntState`, with `IntState.toRat`: a state on the grid.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.newEntry`, `newCenter`, `intStep`, `intIterate`: the method
  in fixed point.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.intSearchFrom`, `intSearch`: the search, which carries each
  state as data (`StoredState ℤ k`), so that evaluating it does not recompute earlier steps.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.isFeasibleFixed`: Khachiyan's algorithm in fixed point, with
  the parameters of `isFeasible`.

## Main results

* `Cslib.Algorithms.Ellipsoid.Khachiyan.toRat_intStep`, `toRat_intIterate`, `intSearch_eq_search`:
  the fixed-point run is the rational run while the cuts are nonzero, and the two searches agree.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.intSearch_eq_true_iff`: the stored search accepts when one
  of the first `N` centers of `intIterate` solves the system.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.abs_intIterate_le`: while the cuts are nonzero, the entries
  of the `l`-th fixed-point shape are at most `R² 2ˡ 2ᵖ` and those of its center at most
  `l (1 + R 2ˡ 2ᵖ)`. The center bound is per coordinate and weaker than Lemma 4.13 of
  [KorteVygen2008], `‖x_k‖ ≤ ‖x₀‖ + R 2ᵏ`, by the factor `l`.
* `Cslib.Algorithms.Ellipsoid.Khachiyan.isFeasibleFixed_eq_isFeasible`, `isFeasibleFixed_iff`:
  Khachiyan's algorithm in fixed point is the rational one, so it decides whether an integer system
  has a rational solution.

## Differences from the source

The source computes "up to `p` decimal places", and remarks before Lemma 4.13 that the numbers stay
below `R² 2ᴺ + 2^size(x₀)` and have `O(p + size(a_k) + size(R) + size(x₀))` bits
([KorteVygen2008], p. 82).
It leaves the running time of Theorem 4.18 to Exercise 9 (p. 88). Here the integers are `2ᵖ` times
the shape and center, only `S` and `X` are bounded, in terms of `R`, `l` and `p`, and the running
time is not formalized.

## References

* [B. Korte, J. Vygen, *Combinatorial Optimization*][KorteVygen2008], Sections 4.4 and 4.5
-/

@[expose] public section

namespace Cslib.Algorithms.Ellipsoid.Khachiyan

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A state on the grid `2⁻ᵖ`, stored as the integers `2ᵖ · shape` and `2ᵖ · center`. -/
structure IntState (ι : Type*) where
  /-- `2ᵖ` times the shape matrix. -/
  shape : Matrix ι ι ℤ
  /-- `2ᵖ` times the center. -/
  center : ι → ℤ

/-- The rational state that an integer state stands for. -/
def IntState.toRat (p : ℕ) (s : IntState ι) : RatState ι where
  shape := of fun i j => (s.shape i j : ℚ) / 2 ^ p
  center := fun i => (s.center i : ℚ) / 2 ^ p

/-- The new shape entry in fixed point in dimension `n`, from the old entry `s`, `v i`, `v j` and
`σ`: `⌊(2n² + 3)((n + 1) σ s - 2 v i v j) / (2n²(n + 1) σ)⌋`. -/
def newEntry (n σ vi vj s : ℤ) : ℤ :=
  (2 * n ^ 2 + 3) * ((n + 1) * σ * s - 2 * vi * vj) / (2 * n ^ 2 * (n + 1) * σ)

/-- The new center coordinate in fixed point in dimension `n`, from the old coordinate `x`, `v i`,
`σ` and `twoP = 2ᵖ`: `x ∓ Nat.sqrt ⌊2ᵖ v i² / ((n + 1)² σ)⌋`, with `+` when `v i < 0`. -/
def newCenter (twoP n σ x vi : ℤ) : ℤ :=
  let t : ℤ := Nat.sqrt (twoP * vi ^ 2 / ((n + 1) ^ 2 * σ)).toNat
  if vi < 0 then x + t else x - t

/-- One step in fixed point, with `v = S a` and `σ = aᵀ S a`:
`S' i j = ⌊(2n² + 3)((n + 1) σ S i j - 2 v i v j) / (2n²(n + 1) σ)⌋` and
`X' i = X i ∓ Nat.sqrt ⌊2ᵖ v i² / ((n + 1)² σ)⌋`. -/
def intStep (p : ℕ) (s : IntState ι) (a : ι → ℤ) : IntState ι :=
  let n : ℤ := Fintype.card ι
  let v := s.shape *ᵥ a
  let σ := a ⬝ᵥ v
  { shape := of fun i j => newEntry n σ (v i) (v j) (s.shape i j)
    center := fun i => newCenter (2 ^ p) n σ (s.center i) (v i) }

omit [DecidableEq ι] in
private theorem toRat_mulVec (p : ℕ) (s : IntState ι) (a : ι → ℤ) :
    (s.toRat p).shape *ᵥ (fun i => (a i : ℚ)) = fun i => ((s.shape *ᵥ a) i : ℚ) / 2 ^ p := by
  ext i
  simp only [IntState.toRat, mulVec, dotProduct, of_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
/-- **The fixed-point step is the rational step.** -/
theorem toRat_intStep (p : ℕ) {s : IntState ι} {a : ι → ℤ}
    (hσ : 0 < a ⬝ᵥ (s.shape *ᵥ a)) :
    (intStep p s a).toRat p = step p (s.toRat p) (fun i => (a i : ℚ)) := by
  have hn0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨Classical.choice (by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hσ)⟩
  have hv := toRat_mulVec p s a
  have hσQ : (fun i => (a i : ℚ)) ⬝ᵥ (fun i => ((s.shape *ᵥ a) i : ℚ) / 2 ^ p) =
      ((a ⬝ᵥ (s.shape *ᵥ a) : ℤ) : ℚ) / 2 ^ p := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]
  simp only [IntState.toRat] at hv
  simp only [step, IntState.toRat, intStep, newEntry, newCenter, RatState.mk.injEq]
  unfold shapeQ centerQ
  simp only [hv, hσQ]
  generalize s.shape *ᵥ a = v at hσ ⊢
  generalize a ⬝ᵥ v = σ at hσ ⊢
  generalize Fintype.card ι = N at hn0 ⊢
  have hσR : (0 : ℚ) < σ := by exact_mod_cast hσ
  have hNR : (0 : ℚ) < N := by exact_mod_cast hn0
  have h2 : (0 : ℚ) < 2 ^ p := by positivity
  have hD : (0 : ℤ) < 2 * (N : ℤ) ^ 2 * ((N : ℤ) + 1) * σ := by positivity
  constructor
  · ext i j
    simp only [of_apply, map_apply, Rat.roundDown]
    rw [← Cslib.ForMathlib.Rat.floor_intCast_div_intCast _ hD.le]
    congr 2
    simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, of_apply, smul_eq_mul]
    push_cast
    field_simp
  · ext i
    have hu : ((v i : ℚ) / 2 ^ p / ((N : ℚ) + 1) < 0) ↔ v i < 0 := by
      rw [div_div, div_neg_iff]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h (not_lt.2 (by positivity))
        · exact_mod_cast h
      · intro h
        exact Or.inr ⟨by exact_mod_cast h, by positivity⟩
    have hfl : ⌊((v i : ℚ) / 2 ^ p / ((N : ℚ) + 1)) ^ 2 * 4 ^ p / ((σ : ℚ) / 2 ^ p)⌋₊ =
        (2 ^ p * v i ^ 2 / (((N : ℤ) + 1) ^ 2 * σ)).toNat := by
      have hq : ((v i : ℚ) / 2 ^ p / ((N : ℚ) + 1)) ^ 2 * 4 ^ p / ((σ : ℚ) / 2 ^ p) =
          ((2 ^ p * v i ^ 2 : ℤ) : ℚ) / ((((N : ℤ) + 1) ^ 2 * σ : ℤ) : ℚ) := by
        rw [show (4 : ℚ) ^ p = 2 ^ p * 2 ^ p by rw [← mul_pow, show (2 : ℚ) * 2 = 4 by norm_num]]
        push_cast
        field_simp
      rw [hq, ← Int.floor_toNat, Cslib.ForMathlib.Rat.floor_intCast_div_intCast _ (by positivity)]
    rw [hfl]
    by_cases h : v i < 0
    · simp only [h, hu.2 h, ite_true]
      push_cast
      ring
    · simp only [h, mt hu.1 h, ite_false]
      push_cast
      ring

/-! ### The run in fixed point -/

section Run

variable {m k : ℕ}

/-- The first row of the system `∑ j, A i j * x j ≤ β i / E` that the center `X / 2ᵖ` violates,
tested in integers as `β i 2ᵖ < E ∑ j, A i j X j`. -/
def intViolated (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (β : Fin m → ℤ) (E : ℕ)
    (X : Fin k → ℤ) : Option (Fin m) :=
  (List.finRange m).find? fun i => decide (β i * 2 ^ p < E * ∑ j, A i j * X j)

/-- The normal of the next cut: the first violated row, or `0`. -/
def intCut (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (β : Fin m → ℤ) (E : ℕ) (X : Fin k → ℤ) :
    Fin k → ℤ :=
  match intViolated p A β E X with
  | some i => A i
  | none => 0

/-- The states of the run in fixed point, from the ball of radius `R` about `0`. -/
def intIterate (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (β : Fin m → ℤ) (E R : ℕ) :
    ℕ → IntState (Fin k)
  | 0 => ⟨((R ^ 2 * 2 ^ p : ℕ) : ℤ) • 1, 0⟩
  | k + 1 =>
    let s := intIterate p A β E R k
    intStep p s (intCut p A β E s.center)

/-- The integer state that a stored state represents. -/
def StoredState.toIntState (s : StoredState ℤ k) : IntState (Fin k) where
  shape := of fun i j => s.shape[i][j]
  center := fun i => s.center[i]

/-- An integer state stored as data. -/
def StoredState.ofIntState (s : IntState (Fin k)) : StoredState ℤ k where
  shape := Vector.ofFn fun i => Vector.ofFn fun j => s.shape i j
  center := Vector.ofFn s.center

@[simp] theorem StoredState.toIntState_ofIntState (s : IntState (Fin k)) :
    (StoredState.ofIntState s).toIntState = s := by
  cases s
  simp only [StoredState.toIntState, StoredState.ofIntState, IntState.mk.injEq]
  exact ⟨by ext; simp, by ext; simp⟩

/-- Whether one of the next `N` centers in fixed point, from the stored state `s`, solves the
system: the loop that carries the state from step to step. -/
def intSearchFrom (p : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (β : Fin m → ℤ) (E : ℕ) :
    ℕ → StoredState ℤ k → Bool
  | 0, _ => false
  | N + 1, s =>
    let c := s.toIntState.center
    (intViolated p A β E c).isNone ||
      intSearchFrom p A β E N (StoredState.ofIntState (intStep p s.toIntState (intCut p A β E c)))

/-- Whether one of the first `N` centers of the run in fixed point solves the system. -/
def intSearch (p N : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (β : Fin m → ℤ) (E R : ℕ) : Bool :=
  intSearchFrom p A β E N (StoredState.ofIntState (intIterate p A β E R 0))

variable {p : ℕ} {A : Matrix (Fin m) (Fin k) ℤ} {β : Fin m → ℤ} {E R : ℕ}

/-- From the `l`-th state, the stored search accepts when one of the next `N` centers solves the
system. -/
theorem intSearchFrom_intIterate_eq_true (N l : ℕ) :
    intSearchFrom p A β E N (StoredState.ofIntState (intIterate p A β E R l)) = true ↔
      ∃ j < N, intViolated p A β E (intIterate p A β E R (l + j)).center = none := by
  induction N generalizing l with
  | zero => simp [intSearchFrom]
  | succ N ih =>
    have h := ih (l + 1)
    simp only [intIterate] at h
    simp only [intSearchFrom, StoredState.toIntState_ofIntState, Bool.or_eq_true,
      Option.isNone_iff_eq_none, h]
    constructor
    · rintro (h0 | ⟨j, hj, hj'⟩)
      · exact ⟨0, by omega, h0⟩
      · exact ⟨j + 1, by omega, by rwa [show l + (j + 1) = l + 1 + j by omega]⟩
    · rintro ⟨j, hj, hj'⟩
      rcases j with _ | j
      · exact Or.inl hj'
      · exact Or.inr ⟨j, by omega, by rwa [show l + 1 + j = l + (j + 1) by omega]⟩

/-- The stored search accepts when one of the first `N` centers solves the system. -/
theorem intSearch_eq_true_iff {N : ℕ} :
    intSearch p N A β E R = true ↔
      ∃ l < N, intViolated p A β E (intIterate p A β E R l).center = none := by
  simpa [intSearch] using intSearchFrom_intIterate_eq_true (p := p) (A := A) (β := β) (E := E)
    (R := R) N 0

/-- The fixed-point test is the rational test at the center `X / 2ᵖ`. -/
theorem intViolated_eq (hE : 0 < E) (X : Fin k → ℤ) :
    intViolated p A β E X = violated A (fun i => (β i : ℚ) / E) (fun j => (X j : ℚ) / 2 ^ p) := by
  unfold intViolated violated
  congr 1
  funext i
  have hE' : (0 : ℚ) < E := by exact_mod_cast hE
  have h2 : (0 : ℚ) < 2 ^ p := by positivity
  have hs : ∑ j, (A i j : ℚ) * ((X j : ℚ) / 2 ^ p) = ((∑ j, A i j * X j : ℤ) : ℚ) / 2 ^ p := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hs]
  refine decide_eq_decide.2 ?_
  rw [div_lt_div_iff₀ hE' h2, mul_comm _ (E : ℚ)]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- The fixed-point cut is the rational cut at the center `X / 2ᵖ`. -/
theorem intCut_eq (hE : 0 < E) (X : Fin k → ℤ) :
    (fun j => (intCut p A β E X j : ℚ)) =
      cut A (fun i => (β i : ℚ) / E) (fun j => (X j : ℚ) / 2 ^ p) := by
  unfold intCut cut
  rw [intViolated_eq hE]
  cases violated A (fun i => (β i : ℚ) / E) (fun j => (X j : ℚ) / 2 ^ p) <;> rfl

/-- The fixed-point cut at a state is the rational cut at the rational state it stands for. -/
theorem intCut_eq_of_toRat (hE : 0 < E) {s : IntState (Fin k)} {r : RatState (Fin k)}
    (hs : s.toRat p = r) :
    (fun j => (intCut p A β E s.center j : ℚ)) = cut A (fun i => (β i : ℚ) / E) r.center := by
  rw [intCut_eq hE, ← hs]
  rfl

/-- The precision condition for `N` steps gives it for fewer. -/
private theorem hδ_mono {c R : ℝ} {l N : ℕ} (hl : l ≤ N)
    (h : 108 * c ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ R) (hc : 0 ≤ c) :
    108 * c ^ 3 * (2 ^ p)⁻¹ * 4 ^ l ≤ R :=
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) (by positivity)) h

/-- The precision condition forces a positive radius. -/
private theorem pos_of_precision {c : ℝ} {N : ℕ} (hc : 0 < c)
    (h : 108 * c ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2) : 0 < R :=
  Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have : (0 : ℝ) < 108 * c ^ 3 * (2 ^ p)⁻¹ * 4 ^ N := by positivity
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    linarith

/-- **The fixed-point run is the rational run** for as long as the cuts are nonzero. -/
theorem toRat_intIterate (hE : 0 < E) (hn : 2 ≤ Fintype.card (Fin k)) {N : ℕ}
    (hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2) :
    ∀ l ≤ N, (∀ j < l, cut A (fun i => (β i : ℚ) / E)
      (iterate p A (fun i => (β i : ℚ) / E) R j).center ≠ 0) →
      (intIterate p A β E R l).toRat p = iterate p A (fun i => (β i : ℚ) / E) R l := by
  have hR := pos_of_precision (Nat.cast_pos.2 (by omega)) hδR
  replace hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ ((R : ℚ) : ℝ) ^ 2 := by
    rwa [Rat.cast_natCast]
  intro l
  induction l with
  | zero =>
    intro _ _
    simp only [intIterate, iterate, IntState.toRat, RatState.mk.injEq]
    have h2 : (2 : ℚ) ^ p ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · ext i j
      by_cases hij : i = j <;> simp [hij, h2]
    · ext i
      simp
  | succ l ih =>
    intro hl hcut
    have hs := ih (by omega) fun j hj => hcut j (by omega)
    have hR' : (0 : ℚ) < R := by exact_mod_cast hR
    have hδR' := hδ_mono (l := l) (by omega) hδR (Nat.cast_nonneg _)
    have hrun := isRoundedRun_iterate (p := p) (A := A) (b := fun i => (β i : ℚ) / E) hn hR' hδR'
      fun j hj => hcut j (by omega)
    have hcutEq := intCut_eq_of_toRat (A := A) (β := β) hE hs
    have hpos := dotProduct_mulVec_pos (hrun.posDef hn (by exact_mod_cast hR') hδR' le_rfl)
      (hcut l (by omega))
    rw [← hcutEq, ← hs, toRat_mulVec] at hpos
    have hσ : 0 < intCut p A β E (intIterate p A β E R l).center ⬝ᵥ
        ((intIterate p A β E R l).shape *ᵥ intCut p A β E (intIterate p A β E R l).center) := by
      have h2 : (0 : ℚ) < 2 ^ p := by positivity
      have : (0 : ℚ) < ((intCut p A β E (intIterate p A β E R l).center ⬝ᵥ
          ((intIterate p A β E R l).shape *ᵥ intCut p A β E (intIterate p A β E R l).center) : ℤ) :
            ℚ) / 2 ^ p := by
        refine hpos.trans_eq ?_
        simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]
      exact_mod_cast (div_pos_iff_of_pos_right h2).1 this
    simp only [intIterate, iterate]
    rw [toRat_intStep p hσ, hcutEq, hs]

/-- **The fixed-point search agrees with the rational search.** -/
theorem intSearch_eq_search (hE : 0 < E) (hn : 2 ≤ Fintype.card (Fin k)) {N : ℕ}
    (hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2) :
    intSearch p N A β E R = search p N A (fun i => (β i : ℚ) / E) R := by
  set b : Fin m → ℚ := fun i => (β i : ℚ) / E
  by_cases hz : ∀ i, (∀ j, A i j = 0) → 0 ≤ b i
  · have hcorr := toRat_intIterate (p := p) (A := A) (β := β) hE hn hδR
    -- the two tests agree at `l` once the earlier rational centers violate the system
    have htest {l : ℕ} (hl : l ≤ N)
        (hviol : ∀ j < l, violated A b (iterate p A b R j).center ≠ none) :
        intViolated p A β E (intIterate p A β E R l).center =
          violated A b (iterate p A b R l).center := by
      rw [intViolated_eq hE, ← hcorr l hl fun j hj => cut_ne_zero_of_violated hz (hviol j hj)]
      rfl
    rw [Bool.eq_iff_iff, search_eq_true_iff, intSearch_eq_true_iff]
    classical
    constructor
    · rintro ⟨l, hl, hnone⟩
      by_contra hno
      simp only [not_exists, not_and] at hno
      exact hno l hl (htest hl.le (fun i hi => hno i (by omega)) ▸ hnone)
    · rintro ⟨l, hl, hnone⟩
      have hex : ∃ l, l < N ∧ violated A b (iterate p A b R l).center = none := ⟨l, hl, hnone⟩
      have hl₀ := Nat.find_spec hex
      have hmin : ∀ j < Nat.find hex, violated A b (iterate p A b R j).center ≠ none :=
        fun j hj hj' => Nat.find_min hex hj ⟨by omega, hj'⟩
      exact ⟨Nat.find hex, hl₀.1, (htest hl₀.1.le hmin).trans hl₀.2⟩
  · -- an inequality `0 ≤ b i` with `b i < 0`: every center violates it
    simp only [not_forall, not_le] at hz
    obtain ⟨i, hi, hb⟩ := hz
    have hv (x : Fin k → ℚ) : violated A b x ≠ none := fun h => by
      have := violated_eq_none_iff.1 h i
      simp only [hi, Int.cast_zero, zero_mul, Finset.sum_const_zero] at this
      exact this.not_gt hb
    have hr : search p N A b R = false := by
      rw [Bool.eq_false_iff, ne_eq, search_eq_true_iff]
      rintro ⟨l, -, hl⟩
      exact hv _ hl
    rw [hr, Bool.eq_false_iff, ne_eq, intSearch_eq_true_iff]
    simp only [not_exists, not_and]
    intro l _ hl
    exact hv _ ((intViolated_eq hE _).symm.trans hl)

/-- **The fixed-point entries are bounded** for as long as the cuts are nonzero: the shape entries
by `R² 2ˡ 2ᵖ` and the center entries by `l (1 + R 2ˡ 2ᵖ)`. The center bound is per coordinate and
weaker than that of Lemma 4.13 of [KorteVygen2008] by the factor `l`
(`IsRoundedRun.abs_center_sub_le`). -/
theorem abs_intIterate_le (hE : 0 < E) (hn : 2 ≤ Fintype.card (Fin k)) {N : ℕ}
    (hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ (R : ℝ) ^ 2)
    {l : ℕ} (hl : l ≤ N)
    (hcut : ∀ j < l, cut A (fun i => (β i : ℚ) / E)
      (iterate p A (fun i => (β i : ℚ) / E) R j).center ≠ 0) :
    (∀ i j, |(intIterate p A β E R l).shape i j| ≤ R ^ 2 * 2 ^ l * 2 ^ p) ∧
      ∀ i, |(intIterate p A β E R l).center i| ≤ l * (1 + R * 2 ^ l * 2 ^ p) := by
  have hcorr := toRat_intIterate (p := p) (A := A) (β := β) hE hn hδR l hl hcut
  have hR := pos_of_precision (Nat.cast_pos.2 (by omega)) hδR
  replace hδR : 108 * (Fintype.card (Fin k) : ℝ) ^ 3 * (2 ^ p)⁻¹ * 4 ^ N ≤ ((R : ℚ) : ℝ) ^ 2 := by
    rwa [Rat.cast_natCast]
  have hδR' := hδ_mono hl hδR (Nat.cast_nonneg _)
  have hR' : (0 : ℝ) < ((R : ℚ) : ℝ) := by exact_mod_cast hR
  have hrun := isRoundedRun_iterate (p := p) (A := A) (b := fun i => (β i : ℚ) / E) hn
    (by exact_mod_cast hR) hδR' hcut
  have h2 : (0 : ℝ) < 2 ^ p := by positivity
  have hS (i j : Fin k) : (iterate p A (fun i => (β i : ℚ) / E) R l).toReal.shape i j =
      ((intIterate p A β E R l).shape i j : ℝ) / 2 ^ p := by
    rw [← hcorr]
    simp [IntState.toRat, RatState.toReal]
  have hX (i : Fin k) : (iterate p A (fun i => (β i : ℚ) / E) R l).toReal.center i =
      ((intIterate p A β E R l).center i : ℝ) / 2 ^ p := by
    rw [← hcorr]
    simp [IntState.toRat, RatState.toReal]
  have hX0 (i : Fin k) : (iterate p A (fun i => (β i : ℚ) / E) R 0).toReal.center i = 0 := by
    simp [iterate, RatState.toReal]
  constructor
  · intro i j
    have h := hrun.abs_shape_le hn hR' hδR' le_rfl i j
    rw [hS, abs_div, abs_of_pos h2, div_le_iff₀ h2] at h
    exact_mod_cast h
  · intro i
    have h := hrun.abs_center_sub_le hn hR' hδR' le_rfl i
    rw [hX, hX0, sub_zero, abs_div, abs_of_pos h2, div_le_iff₀ h2] at h
    have h' : |((intIterate p A β E R l).center i : ℝ)| ≤ l * (1 + R * 2 ^ l * 2 ^ p) := by
      refine h.trans (le_of_eq ?_)
      field_simp
      push_cast
      ring
    exact_mod_cast h'

end Run

/-! ### Deciding feasibility in fixed point -/

section Feasibility

variable {m n : ℕ}

/-- **Khachiyan's algorithm in fixed point.** Run the method in fixed point, with the parameters of
`isFeasible`, on the system loosened to `∑ j, A i j * x j ≤ (b i E + 1) / E`. -/
def isFeasibleFixed (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Bool :=
  intSearch (precision m (n + 2) (entryBound A b)) (steps m (n + 2) (entryBound A b)) (pad A)
    (fun i => b i * epsInv m (n + 2) (entryBound A b) + 1) (epsInv m (n + 2) (entryBound A b))
    (radius m (n + 2) (entryBound A b))

/-- `isFeasibleFixed` is `isFeasible`. -/
theorem isFeasibleFixed_eq_isFeasible (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    isFeasibleFixed A b = isFeasible A b := by
  set B := entryBound A b
  set E := epsInv m (n + 2) B
  have hE : 0 < E := Nat.succ_pos _
  have hcard : Fintype.card (Fin (n + 2)) = n + 2 := Fintype.card_fin _
  have hδR : 108 * (Fintype.card (Fin (n + 2)) : ℝ) ^ 3 * (2 ^ precision m (n + 2) B)⁻¹ *
      4 ^ steps m (n + 2) B ≤ (radius m (n + 2) B : ℝ) ^ 2 := by
    rw [hcard]
    exact_mod_cast mul_inv_two_pow_precision_le_radius_sq m (n + 2) B
  have hn : 2 ≤ Fintype.card (Fin (n + 2)) := by
    rw [hcard]
    omega
  have hs := intSearch_eq_search (p := precision m (n + 2) B) (A := pad A)
    (β := fun i => b i * E + 1) hE hn hδR
  have hb : (fun i => (((b i * E + 1 : ℤ)) : ℚ) / E) = fun i => (b i : ℚ) + 1 / (E : ℚ) := by
    have hE' : (E : ℚ) ≠ 0 := by exact_mod_cast hE.ne'
    funext i
    push_cast
    field_simp
  rw [hb] at hs
  exact hs

/-- **Khachiyan's algorithm in fixed point decides feasibility.** -/
theorem isFeasibleFixed_iff (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    isFeasibleFixed A b = true ↔
      ∃ x : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (b i : ℚ) := by
  rw [isFeasibleFixed_eq_isFeasible, isFeasible_iff]

end Feasibility

end Cslib.Algorithms.Ellipsoid.Khachiyan
