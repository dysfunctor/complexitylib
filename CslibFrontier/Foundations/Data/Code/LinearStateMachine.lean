/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Response matrix of a linear state machine

`Cslib.Code.LinearStateMachine` uses row vectors. An input stream and an initial
state specify a path by the update `s ↦ sP + uB` with edge label `sQ + uD`.
The state dimension may be zero. Over a finite field these are the linear
finite-state machines of [Roth2006]. The transfer identities hold over any commutative ring.

## Main definitions

* `LinearStateMachine.nextState` and `LinearStateMachine.label`: the end state and the label
  of one edge.
* `LinearStateMachine.state` and `LinearStateMachine.output`: the states and the labels
  along a path.

## Main results

* `LinearStateMachine.state_shift` continues a path from a later time, and
  `LinearStateMachine.state_succ'` splits off its first edge.
* `LinearStateMachine.state_sub` and `LinearStateMachine.output_sub`: over a ring, the states and
  labels of a difference of paths are the differences.
* `LinearStateMachine.series_output` computes the generating series of the labels
  for an arbitrary initial state.
* `LinearStateMachine.range_output` identifies the sequences generated from zero
  with the row span of the response matrix over formal power series.
* `LinearStateMachine.response_rational` clears every response entry with a single
  polynomial denominator whose constant term is one.

## References

* [Roth2006], §§14.4–14.4.1, pp. 471–475, equations (14.15)–(14.22)
  and Proposition 14.2.
-/

public section

open Matrix PowerSeries

namespace Cslib.Code

/-- A `k : n` linear state machine with `m` state coordinates, given by the four
matrices in [Roth2006], (14.15)–(14.16). -/
structure LinearStateMachine (F : Type*) (k n m : ℕ) where
  /-- State transition. -/
  P : Matrix (Fin m) (Fin m) F
  /-- Input to state. -/
  B : Matrix (Fin k) (Fin m) F
  /-- State to output. -/
  Q : Matrix (Fin m) (Fin n) F
  /-- Direct input to output. -/
  D : Matrix (Fin k) (Fin n) F

namespace LinearStateMachine

variable {F : Type*} {k n m : ℕ} (G : LinearStateMachine F k n m)

section

variable [Semiring F]

/-- The state after the edge with tag `a` out of state `s`, as in [Roth2006], (14.15). -/
@[expose] def nextState (s : Fin m → F) (a : Fin k → F) : Fin m → F :=
  s ᵥ* G.P + a ᵥ* G.B

/-- State before reading input `t`, as in [Roth2006], (14.17). -/
@[expose] def state (s₀ : Fin m → F) (u : ℕ → Fin k → F) : ℕ → Fin m → F
  | 0 => s₀
  | t + 1 => G.nextState (state s₀ u t) (u t)

/-- The terminal state only depends on the tags of the path up to that point. -/
theorem state_congr {s : Fin m → F} {u v : ℕ → Fin k → F} {l : ℕ}
    (h : ∀ t < l, u t = v t) : G.state s u l = G.state s v l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [state, state, ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h l (Nat.lt_succ_self l)]

/-- A path continued from its state at time `t` is the original path from that time on. -/
theorem state_shift (s : Fin m → F) (u : ℕ → Fin k → F) (t i : ℕ) :
    G.state (G.state s u t) (fun j => u (t + j)) i = G.state s u (t + i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [state, Nat.add_succ, state, ih]

/-- The first edge of a path: the rest of it starts in the state after this edge. -/
theorem state_succ' (s : Fin m → F) (u : ℕ → Fin k → F) (t : ℕ) :
    G.state s u (t + 1) = G.state (G.nextState s (u 0)) (fun j => u (j + 1)) t := by
  rw [add_comm t, ← G.state_shift]
  congr 1
  funext j
  rw [add_comm 1 j]

/-- Two paths in the same state at time `a` with the same tags from then until time `b` are in the
same state at time `b`. -/
theorem state_congr_of_le {s s' : Fin m → F} {u v : ℕ → Fin k → F} {a b : ℕ} (hab : a ≤ b)
    (ha : G.state s u a = G.state s' v a) (h : ∀ t, a ≤ t → t < b → u t = v t) :
    G.state s u b = G.state s' v b := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [← state_shift, ← state_shift, ha]
  exact G.state_congr fun t ht => h _ (Nat.le_add_right a t) (Nat.add_lt_add_left ht a)

/-- The state is additive in the initial state and the tags. -/
theorem state_add (s s' : Fin m → F) (u v : ℕ → Fin k → F) (t : ℕ) :
    G.state (s + s') (u + v) t = G.state s u t + G.state s' v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [state, nextState, ih, Pi.add_apply, add_vecMul]
    abel

/-- The label of the edge with tag `a` out of state `s`, as in [Roth2006], (14.16). -/
@[expose] def label (s : Fin m → F) (a : Fin k → F) : Fin n → F :=
  s ᵥ* G.Q + a ᵥ* G.D

/-- Sequence of labels along the path starting at `s₀`, as in [Roth2006], (14.18). -/
@[expose] def output (s₀ : Fin m → F) (u : ℕ → Fin k → F) (t : ℕ) : Fin n → F :=
  G.label (G.state s₀ u t) (u t)

/-- The labels are additive in the initial state and the tags. -/
theorem output_add (s s' : Fin m → F) (u v : ℕ → Fin k → F) (t : ℕ) :
    G.output (s + s') (u + v) t = G.output s u t + G.output s' v t := by
  simp only [output, label, state_add, Pi.add_apply, add_vecMul]
  abel

/-- Generating series of a vector sequence, with time zero as constant term. -/
noncomputable def series (u : ℕ → Fin k → F) : Fin k → PowerSeries F :=
  fun i => PowerSeries.mk fun t => u t i

@[simp] theorem coeff_series (u : ℕ → Fin k → F) (t : ℕ) (i : Fin k) :
    coeff t (series u i) = u t i :=
  coeff_mk _ _

/-- Extracting every coefficient recovers every input symbol. -/
theorem series_injective : Function.Injective (series (F := F) (k := k)) := by
  intro u v h
  funext t i
  rw [← coeff_series u, h, coeff_series]

/-- Every vector of formal power series corresponds to an input stream. -/
theorem series_surjective : Function.Surjective (series (F := F) (k := k)) :=
  fun v => ⟨fun t i => coeff t (v i), funext fun _ => PowerSeries.ext fun _ => coeff_series ..⟩

end

section

variable [Ring F]

/-- The state of a difference of paths. -/
theorem state_sub (s s' : Fin m → F) (u v : ℕ → Fin k → F) (t : ℕ) :
    G.state (s - s') (u - v) t = G.state s u t - G.state s' v t :=
  eq_sub_of_add_eq (by rw [← state_add, sub_add_cancel, sub_add_cancel])

/-- The labels of a difference of paths. -/
theorem output_sub (s s' : Fin m → F) (u v : ℕ → Fin k → F) (t : ℕ) :
    G.output (s - s') (u - v) t = G.output s u t - G.output s' v t :=
  eq_sub_of_add_eq (by rw [← output_add, sub_add_cancel, sub_add_cancel])

end

variable [CommRing F]

/-- Response matrix `xB(I − xP)⁻¹Q + D` over formal power series
([Roth2006], (14.22)). -/
@[expose] noncomputable def response : Matrix (Fin k) (Fin n) (PowerSeries F) :=
  (X : PowerSeries F) • G.B.map C * (1 - (X : PowerSeries F) • G.P.map C)⁻¹ *
    G.Q.map C + G.D.map C

/-- The constant term of the determinant is one, so the inverse in `response` exists. -/
private theorem constantCoeff_det :
    constantCoeff (1 - (X : PowerSeries F) • G.P.map C).det = 1 := by
  have h : constantCoeff.mapMatrix ((X : PowerSeries F) • G.P.map C) = 0 := by
    ext
    simp [RingHom.mapMatrix_apply]
  rw [RingHom.map_det, map_sub, map_one, h, sub_zero, det_one]

/-- The matrix `I − xP` has invertible determinant over the power series. -/
theorem isUnit_det : IsUnit (1 - (X : PowerSeries F) • G.P.map C).det := by
  rw [isUnit_iff_constantCoeff, G.constantCoeff_det]
  exact isUnit_one

private theorem coeff_vecMul_map_C (u : ℕ → Fin k → F) (A : Matrix (Fin k) (Fin n) F)
    (t : ℕ) (i : Fin n) :
    coeff t ((series u ᵥ* A.map C) i) = (u t ᵥ* A) i := by
  simp [vecMul, dotProduct, map_sum, coeff_mul_C]

/-- The state sequence as a function of the initial state and the input,
[Roth2006], (14.20). -/
theorem series_state (s₀ : Fin m → F) (u : ℕ → Fin k → F) :
    series (G.state s₀ u) =
      (series u ᵥ* ((X : PowerSeries F) • G.B.map C) + C ∘ s₀) ᵥ*
        (1 - (X : PowerSeries F) • G.P.map C)⁻¹ := by
  have h : series (G.state s₀ u) ᵥ* (1 - (X : PowerSeries F) • G.P.map C) =
      series u ᵥ* ((X : PowerSeries F) • G.B.map C) + C ∘ s₀ := by
    rw [vecMul_sub, vecMul_one, vecMul_smul, vecMul_smul]
    funext i
    apply PowerSeries.ext
    intro t
    cases t with
    | zero => simp [-coeff_zero_eq_constantCoeff, coeff_zero_X_mul, state]
    | succ t =>
      simp [coeff_succ_X_mul, coeff_vecMul_map_C, state, nextState]
  rw [← h, vecMul_vecMul, mul_nonsing_inv _ G.isUnit_det, vecMul_one]

/-- From any initial state, the output is the sum of the forced and initial-state
responses, [Roth2006], (14.21). -/
theorem series_output (s₀ : Fin m → F) (u : ℕ → Fin k → F) :
    series (G.output s₀ u) = series u ᵥ* G.response +
      (C ∘ s₀) ᵥ* (1 - (X : PowerSeries F) • G.P.map C)⁻¹ ᵥ* G.Q.map C := by
  have h : series (G.output s₀ u) = series (G.state s₀ u) ᵥ* G.Q.map C +
      series u ᵥ* G.D.map C := by
    funext i
    apply PowerSeries.ext
    intro t
    simp [coeff_vecMul_map_C, output, label]
  rw [h, G.series_state, add_vecMul, add_vecMul, response, vecMul_add,
    ← vecMul_vecMul, ← vecMul_vecMul, add_right_comm]

/-- The generating series of the output from the zero state is the input series
multiplied by the response matrix. -/
theorem series_output_zero (u : ℕ → Fin k → F) :
    series (G.output 0 u) = series u ᵥ* G.response := by
  have h : C ∘ (0 : Fin m → F) = (0 : Fin m → PowerSeries F) := funext fun _ => map_zero C
  rw [G.series_output, h, zero_vecMul, zero_vecMul, add_zero]

/-- [Roth2006], Proposition 14.2, p. 475. Inputs range over every infinite tag
sequence starting from state zero. The generated label sequences are exactly those
whose vectors of generating series belong to the row span of the response matrix. -/
theorem range_output :
    Set.range (G.output 0) =
      {c | series c ∈ Submodule.span (PowerSeries F) (Set.range G.response.row)} := by
  rw [← range_vecMulLinear]
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨series u, (G.series_output_zero u).symm⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := series_surjective v
    exact ⟨u, series_injective ((G.series_output_zero u).trans hv)⟩

/-- Rationality of the response entries in [Roth2006], p. 475. The determinant
of `I − xP` clears all entries simultaneously and has constant coefficient one.
No degree bound or coprimality of the entries is asserted. -/
theorem response_rational :
    ∃ d : Polynomial F, d.coeff 0 = 1 ∧ ∃ N : Matrix (Fin k) (Fin n) (Polynomial F),
      (d : PowerSeries F) • G.response = N.map (fun p => (p : PowerSeries F)) := by
  let f : Polynomial F →+* PowerSeries F := Polynomial.coeToPowerSeries.ringHom
  let A := 1 - (Polynomial.X : Polynomial F) • G.P.map Polynomial.C
  let M := 1 - (X : PowerSeries F) • G.P.map C
  have hC : ⇑f ∘ ⇑(Polynomial.C (R := F)) = ⇑C := funext Polynomial.coe_C
  have hX : f Polynomial.X = X := Polynomial.coe_X
  have hA : f.mapMatrix A = M := by
    dsimp only [A, M]
    rw [map_sub, map_one, RingHom.mapMatrix_apply, Matrix.map_smul' f _ _
      (map_mul f), Matrix.map_map, hX, hC]
  have hd : f A.det = M.det := by rw [RingHom.map_det, hA]
  have hi : M.det • M⁻¹ = M.adjugate := by
    rw [M.nonsing_inv_apply G.isUnit_det, smul_smul, G.isUnit_det.mul_val_inv, one_smul]
  refine ⟨A.det, ?_,
    (Polynomial.X : Polynomial F) • G.B.map Polynomial.C * A.adjugate * G.Q.map Polynomial.C +
      A.det • G.D.map Polynomial.C, ?_⟩
  · rw [← Polynomial.constantCoeff_coe]
    change constantCoeff (f A.det) = 1
    rw [hd, G.constantCoeff_det]
  · change f A.det • G.response = Matrix.map _ f
    rw [Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_smul' f _ _ (map_mul f), Matrix.map_smul' f _ _ (map_mul f),
      ← RingHom.mapMatrix_apply, RingHom.map_adjugate, hA, hd, hX]
    simp only [Matrix.map_map, hC, response]
    rw [smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, hi]

-- With no state coordinates only the direct input-to-output matrix remains.
private example (H : LinearStateMachine F k n 0) : H.response = H.D.map C := by
  ext i j
  simp [response]

-- A one-step delay emits the initial state first, then the input stream.
private example (s : Fin 1 → F) (u : ℕ → Fin 1 → F) :
    let H : LinearStateMachine F 1 1 1 := ⟨0, 1, 1, 0⟩
    H.output s u 0 = s ∧ ∀ t, H.output s u (t + 1) = u t := by
  simp [output, label, state, nextState]

end LinearStateMachine

end Cslib.Code
