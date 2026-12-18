/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Tests
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Semantic rounding of an exact-cover relaxation

Here a round intersects a real set with the rounded halfspaces of all valid
rational bounds on integral linear forms. This semantic operation on real points
does not require a syntactic derivation in `CuttingPlanes.InCGRound`.

* `cover_mem_round` preserves Boolean solutions.
* `empty_of_two_totals` rounds a common positive multiple of two coprime moduli.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {I J : Type}

/-- Integer linear combinations of coordinates. -/
public inductive LinearZ : ((I → ℝ) → ℝ) → Prop where
  | coord (i : I) : LinearZ (fun x => x i)
  | zero : LinearZ (fun _ => 0)
  | add {a b} : LinearZ a → LinearZ b → LinearZ (fun x => a x + b x)
  | neg {a} : LinearZ a → LinearZ (fun x => -a x)
  | scale {a} (n : ℕ) : LinearZ a → LinearZ (fun x => (n : ℝ) * a x)

public theorem LinearZ.sub {a b : (I → ℝ) → ℝ} (ha : LinearZ a) (hb : LinearZ b) :
    LinearZ fun x => a x - b x := by simpa only [sub_eq_add_neg] using ha.add hb.neg

public theorem LinearZ.pull {a : (I → ℝ) → ℝ} (ha : LinearZ a) (f : I → Option J) :
    LinearZ fun x : J → ℝ => a (fun i => (f i).elim 0 x) := by
  induction ha with
  | coord i => cases h : f i with
    | none => simpa only [h, Option.elim] using (LinearZ.zero (I := J))
    | some j => simpa only [h, Option.elim] using (LinearZ.coord j)
  | zero => exact .zero
  | add _ _ h g => exact h.add g
  | neg _ h => exact h.neg
  | scale n _ h => exact h.scale n

/-- One Chvátal–Gomory closure on real points. The bound b/n is strictly
below the next integer z + 1. -/
@[expose] public def roundCG (P : Set (I → ℝ)) : Set (I → ℝ) :=
  {x | x ∈ P ∧ ∀ f, LinearZ f → ∀ (n : ℕ) (b z : ℤ), 0 < n →
    b < n * (z + 1) → (∀ y ∈ P, (n : ℝ) * f y ≤ b) → f x ≤ z}

private theorem preserve {P : Set (I → ℝ)} {x : I → ℝ} (hx : x ∈ P)
    (hi : ∀ i, ∃ t : ℤ, x i = t) : x ∈ roundCG P := by
  refine ⟨hx, fun f hf n b z hn hlt valid => ?_⟩
  have int : ∃ t : ℤ, f x = t := by
    clear valid
    induction hf with
    | coord i => exact hi i
    | zero => exact ⟨0, by simp⟩
    | add _ _ h g =>
      obtain ⟨u, hu⟩ := h
      obtain ⟨v, hv⟩ := g
      exact ⟨u + v, by simp [hu, hv]⟩
    | neg _ h =>
      obtain ⟨u, hu⟩ := h
      exact ⟨-u, by simp [hu]⟩
    | scale m _ h =>
      obtain ⟨u, hu⟩ := h
      exact ⟨m * u, by simp [hu]⟩
  obtain ⟨t, ht⟩ := int
  have he := valid x hx
  rw [ht] at he ⊢
  have le : (n : ℤ) * t ≤ b := by exact_mod_cast he
  have : t ≤ z := by
    by_contra! h
    exact hlt.not_ge (le_trans (mul_le_mul_of_nonneg_left (show z + 1 ≤ t by omega)
      (Int.natCast_nonneg n)) le)
  exact_mod_cast this

variable [Fintype I]

/-- Box constraints and the exact incidence equalities for all used labels. -/
@[expose] public def relaxation (H : I → Finset J) : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ l, (incidentAt H l).Nonempty → ∑ i ∈ incidentAt H l, x i = 1}

public theorem cover_mem_round {H : I → Finset J} {a : I → Bool} (ha : Cover H a) :
    (fun i => fieldBit ℝ (a i)) ∈ roundCG (roundCG (relaxation H)) := by
  have hi (i : I) : ∃ t : ℤ, fieldBit ℝ (a i) = t := by
    exact ⟨(a i).toNat, by cases a i <;> simp [fieldBit]⟩
  refine preserve (preserve ⟨fun i => ?_, fun l hl => ?_⟩ hi) hi
  · simp only [fieldBit]; split <;> simp
  · simp only [fieldBit, sum_boole]
    have := ha l hl
    unfold tally at this
    simp [this]

omit [Fintype I] in
/-- If T + 1 lies between 1 and 2q-1 and equals both 2A and qB for
integer linear forms A and B and odd q, one round suffices. -/
public theorem empty_of_two_totals {P : Set (I → ℝ)} (k : ℕ) (even : Even k)
    (T A B : (I → ℝ) → ℝ) (hA : LinearZ A) (hB : LinearZ B)
    (eq : ∀ x ∈ P, 0 ≤ T x ∧ T x ≤ 2 * k ∧
      T x + 1 = 2 * A x ∧ T x + 1 = (k + 1) * B x) : roundCG P = ∅ := by
  obtain ⟨s, hs⟩ := even
  let W (x : I → ℝ) := A x - (s : ℝ) * B x
  have hw : LinearZ W := hA.sub (hB.scale s)
  have idn (x) (hx : x ∈ P) : 2 * ((k : ℝ) + 1) * W x = T x + 1 := by
    obtain ⟨_, _, ha, hb⟩ := eq x hx
    dsimp [W]
    have h : (k : ℝ) = 2 * s := by rw [hs]; push_cast; ring
    rw [h] at hb ⊢
    linear_combination -(2 * (s : ℝ) + 1) * ha + 2 * (s : ℝ) * hb
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have up := hx.2 W hw (2 * (k + 1)) (2 * k + 1) 0 (by omega) (by push_cast; omega) (by
    intro y hy
    cast_linarith [(eq y hy).2.1, idn y hy])
  have dn := hx.2 _ hw.neg (2 * (k + 1)) (-1) (-1) (by omega) (by push_cast; omega) (by
    intro y hy
    cast_linarith [(eq y hy).1, idn y hy])
  norm_num at up dn
  linarith

end Cslib.Logic.PL.CoupledFlow
