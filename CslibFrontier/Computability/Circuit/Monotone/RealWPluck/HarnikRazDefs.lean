/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Transcendental-Free Harnik–Raz Parameters and Polynomial-Graph Families

Defines the explicit, transcendental-free integer parameter schedule (`hrL`, `hrM`, `hrB`, `hrR`,
`hrBits`, `hrQ`, `hrD`, `hrCol`, `hrN`, `hrEll`) and the finite-field polynomial-graph evaluation
and probability primitives (`gf2Equiv`, `hrPolyEval`, `hrColElem`, `hrGraph`, `padToN`,
`hrPolyProb`) for the Harnik–Raz [HarnikRaz2000] construction. Defining the explicit monotone
Boolean function family `f_{HR, N}^{(k)}` and assembling the final superpolynomial lower bound are
tracked in issue #12099.

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.hrL`, `Cslib.Circuits.Monotone.RealWPluck.hrM`,
  `Cslib.Circuits.Monotone.RealWPluck.hrB`, `Cslib.Circuits.Monotone.RealWPluck.hrR`,
  `Cslib.Circuits.Monotone.RealWPluck.hrBits`, `Cslib.Circuits.Monotone.RealWPluck.hrQ`,
  `Cslib.Circuits.Monotone.RealWPluck.hrD`, `Cslib.Circuits.Monotone.RealWPluck.hrCol`,
  `Cslib.Circuits.Monotone.RealWPluck.hrN`, `Cslib.Circuits.Monotone.RealWPluck.hrEll`:
  explicit Harnik–Raz integer parameter schedule.
* `Cslib.Circuits.Monotone.RealWPluck.gf2Equiv`, `Cslib.Circuits.Monotone.RealWPluck.hrPolyEval`,
  `Cslib.Circuits.Monotone.RealWPluck.hrColElem`, `Cslib.Circuits.Monotone.RealWPluck.hrGraph`,
  `Cslib.Circuits.Monotone.RealWPluck.padToN`: finite-field polynomial graphs and active-coordinate
  padding into `Fin N`.
* `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb`: uniform polynomial-graph event probability.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.hrQ_pos`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_nonneg`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_mono`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_false`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_true`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_or_le`,
  `Cslib.Circuits.Monotone.RealWPluck.hrPolyProb_exists_finset_le`: basic probability and union
  bounds for uniform polynomial graphs.

## References

* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Transcendental-free Harnik–Raz integer parameters -/

/-- `L(ℓ) = ⌊log_2 ℓ⌋`. -/
@[expose] def hrL (ℓ : ℕ) : ℕ := Nat.log 2 ℓ

/-- `M(k, ℓ) = L(ℓ) + k + 12`. -/
@[expose, scoped grind =] def hrM (k ℓ : ℕ) : ℕ := hrL ℓ + k + 12

/-- `B(k, ℓ) = ⌊log_2 M(k, ℓ)⌋`. -/
@[expose] def hrB (k ℓ : ℕ) : ℕ := Nat.log 2 (hrM k ℓ)

/-- Integer spread parameter `r_k(ℓ) = 24 ℓ (M + B)`. -/
@[expose] def hrR (k ℓ : ℕ) : ℕ := 24 * ℓ * (hrM k ℓ + hrB k ℓ)

/-- Field extension degree `b_k(ℓ) = k(k - 1)/2 + 2 + ⌈log_2 r_k(ℓ)⌉`. -/
@[expose, scoped grind =] def hrBits (k ℓ : ℕ) : ℕ := k * (k - 1) / 2 + 2 + Nat.clog 2 (hrR k ℓ)

/-- The field extension degree `hrBits k ℓ` is always at least `2`. -/
theorem hrBits_ge_two (k ℓ : ℕ) : 2 ≤ hrBits k ℓ := by grind

/-- Finite field order `q_k(ℓ) = 2^{b_k(ℓ)}`. -/
@[expose] def hrQ (k ℓ : ℕ) : ℕ := 2 ^ hrBits k ℓ

/-- Polynomial degree bound `d_k(ℓ) = k ℓ`. -/
@[expose] def hrD (k ℓ : ℕ) : ℕ := k * ℓ

/-- Number of columns `m_k(ℓ) = k ℓ b_k(ℓ)`. -/
@[expose] def hrCol (k ℓ : ℕ) : ℕ := k * ℓ * hrBits k ℓ

/-- Active variable count `n_k(ℓ) = m_k(ℓ) q_k(ℓ)`. -/
@[expose] def hrN (k ℓ : ℕ) : ℕ := hrCol k ℓ * hrQ k ℓ

/-- Largest integer `ℓ ≥ max 10 k` with `n_k(ℓ) ≤ N` (defaulting to `max 10 k` below threshold). -/
@[expose] def hrEll (k N : ℕ) : ℕ :=
  if 2 ≤ k ∧ hrN k (max 10 k) ≤ N then
    ((Finset.Icc (max 10 k) N).filter (fun ℓ => hrN k ℓ ≤ N)).sup id
  else max 10 k

/-! ### Finite-field polynomial graphs and uniform probability -/

/-- Canonical bijection `Fin (2 ^ b) ≃ GaloisField 2 b` for `b ≠ 0`. -/
@[expose] noncomputable def gf2Equiv (b : ℕ) (hb : b ≠ 0) : Fin (2 ^ b) ≃ GaloisField 2 b :=
  haveI : NeZero b := ⟨hb⟩
  (Finite.equivFinOfCardEq (GaloisField.card 2 b hb)).symm

/-- Evaluation of a polynomial `P ∈ F_{q_k}[t]_{< d_k}` (encoded by its coefficient vector
`Fin (hrD k ℓ) → Fin (hrQ k ℓ)`) at a field point `x : Fin (hrQ k ℓ)`. -/
@[expose] noncomputable def hrPolyEval (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ))
    (x : Fin (hrQ k ℓ)) : Fin (hrQ k ℓ) :=
  let e := gf2Equiv (hrBits k ℓ) (by grind)
  e.symm (∑ j : Fin (hrD k ℓ), e (P j) * (e x) ^ j.val)

/-- Canonical column point in `Fin (hrQ k ℓ)` (exact embedding `i ↦ i` when `m_k(ℓ) < q_k(ℓ)`). -/
@[expose] def hrColElem (k ℓ : ℕ) (i : Fin (hrCol k ℓ)) : Fin (hrQ k ℓ) :=
  ⟨i.val % hrQ k ℓ, Nat.mod_lt _ (pow_pos (by norm_num) _)⟩

/-- Graph `Γ(P) = {(i, P(i)) : i ∈ [m_k]} ⊆ [m_k] × F_{q_k}` of `P ∈ P_k`. -/
@[expose] noncomputable def hrGraph (k ℓ : ℕ) (P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)) :
    Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) :=
  Finset.univ.image (fun i : Fin (hrCol k ℓ) => (i, hrPolyEval k ℓ P (hrColElem k ℓ i)))

/-- Membership characterization for the polynomial graph `hrGraph k ℓ P`. -/
@[simp]
theorem mem_hrGraph {k ℓ : ℕ} {P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)}
    {p : Fin (hrCol k ℓ) × Fin (hrQ k ℓ)} :
    p ∈ hrGraph k ℓ P ↔ hrPolyEval k ℓ P (hrColElem k ℓ p.1) = p.2 := by
  simp only [hrGraph, Finset.mem_image, Finset.mem_univ, true_and, Prod.ext_iff, exists_eq_left]

/-- Embed `z ⊆ Fin m × Fin q` into `Fin N` via `(i, j) ↦ i * q + j`, padding all dummy
coordinates `≥ m * q` with `0` (exact injection whenever `m * q ≤ N`). -/
@[expose] def padToN {m q : ℕ} (N : ℕ) (z : Finset (Fin m × Fin q)) : Finset (Fin N) :=
  Finset.univ.filter (fun idx : Fin N =>
    ∃ (i : Fin m) (j : Fin q), (i, j) ∈ z ∧ i.val * q + j.val = idx.val)

/-- Membership characterization for the padded subset `padToN N z`. -/
@[simp]
theorem mem_padToN {m q N : ℕ} {z : Finset (Fin m × Fin q)} {idx : Fin N} :
    idx ∈ padToN N z ↔
      ∃ (i : Fin m) (j : Fin q), (i, j) ∈ z ∧ i.val * q + j.val = idx.val := by
  simp only [padToN, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Uniform probability of an event over `P ~ Unif(P_k)`. -/
@[expose] noncomputable def hrPolyProb (k ℓ : ℕ)
    (E : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) : ℝ :=
  open Classical in
  (∑ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), if E P then (1 : ℝ) else 0) /
    ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))

/-! ### Uniform polynomial-graph probability basics -/

/-- The finite field order `hrQ k ℓ = 2^{hrBits k ℓ}` is strictly positive. -/
theorem hrQ_pos (k ℓ : ℕ) : 0 < hrQ k ℓ :=
  Nat.pow_pos (by norm_num)

/-- Uniform polynomial event probability is nonnegative. -/
theorem hrPolyProb_nonneg (k ℓ : ℕ) (E : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) :
    0 ≤ hrPolyProb k ℓ E := by
  classical
  exact div_nonneg (Finset.sum_nonneg fun P _ => by split_ifs <;> norm_num) (by positivity)

/-- Pointwise equivalence congruence for `hrPolyProb`. -/
theorem hrPolyProb_congr (k ℓ : ℕ) {E₁ E₂ : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop}
    (h : ∀ P, E₁ P ↔ E₂ P) :
    hrPolyProb k ℓ E₁ = hrPolyProb k ℓ E₂ :=
  congrArg (hrPolyProb k ℓ) (funext fun P => propext (h P))

/-- Monotonicity of uniform polynomial event probability under implication. -/
theorem hrPolyProb_mono (k ℓ : ℕ) {E₁ E₂ : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop}
    (h : ∀ P, E₁ P → E₂ P) :
    hrPolyProb k ℓ E₁ ≤ hrPolyProb k ℓ E₂ := by
  classical
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => ?_) (by positivity)
  split_ifs <;> first | exact le_rfl | exact zero_le_one | exact absurd (h P ‹_›) ‹_›

/-- Uniform probability of `False` is `0`. -/
@[simp]
theorem hrPolyProb_false (k ℓ : ℕ) : hrPolyProb k ℓ (fun _ => False) = 0 := by
  simp only [hrPolyProb, ↓reduceIte, Finset.sum_const_zero, zero_div]

/-- Uniform probability of `True` is `1`. -/
@[simp]
theorem hrPolyProb_true (k ℓ : ℕ) : hrPolyProb k ℓ (fun _ => True) = 1 := by
  have hpos : (0 : ℝ) < (hrQ k ℓ : ℝ) := Nat.cast_pos.mpr (hrQ_pos k ℓ)
  simp only [hrPolyProb, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact div_self (by positivity)

/-- Binary union bound under uniform polynomial probability. -/
theorem hrPolyProb_or_le (k ℓ : ℕ) (E₁ E₂ : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) :
    hrPolyProb k ℓ (fun P => E₁ P ∨ E₂ P) ≤ hrPolyProb k ℓ E₁ + hrPolyProb k ℓ E₂ := by
  classical
  rw [hrPolyProb, hrPolyProb, hrPolyProb, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => ?_) (by positivity)
  by_cases h1 : E₁ P <;> by_cases h2 : E₂ P <;> simp [h1, h2]

/-- Finite union bound over a `Finset α` under uniform polynomial probability. -/
theorem hrPolyProb_exists_finset_le {α : Type*} (k ℓ : ℕ) (s : Finset α)
    (E : α → (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → Prop) :
    hrPolyProb k ℓ (fun P => ∃ a ∈ s, E a P) ≤ ∑ a ∈ s, hrPolyProb k ℓ (E a) := by
  classical
  simp only [hrPolyProb, ← Finset.sum_div]
  rw [Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun P _ => ?_) (by positivity)
  split_ifs with h
  · obtain ⟨a₀, ha₀, hE⟩ := h
    simpa only [hE, ↓reduceIte] using
      Finset.single_le_sum (f := fun a => if E a P then (1 : ℝ) else 0)
        (fun a _ => by split_ifs <;> norm_num) ha₀
  · exact Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num

end Cslib.Circuits.Monotone.RealWPluck
