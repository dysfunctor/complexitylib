/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixPowers
import Mathlib.Data.Fintype.BigOperators

/-! # Reducing the entire integral directory tally at one prime -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

open CompressorClaims

variable {s d p b : ℕ} {K : Type} [Field K]

/-- Transfer an integral tally to a residue by evaluating its monomials.
Only the sum must be integral. The bound is exclusive. -/
@[expose] def ReducesTo (scalar : Fin s → K) (eval : (Fin s → ℕ) → ZMod p)
    (cap : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (t : ι → Fin s → ℕ) (k : ℕ),
    (∀ x i, t x i < cap) →
    ∑ x, (w x : K) * ∏ i, scalar i ^ t x i = k →
    ∑ x, (w x : ZMod p) * eval (t x) = k

theorem ReducesTo.mono {scalar : Fin s → K} {eval : (Fin s → ℕ) → ZMod p}
    {cap cap' : ℕ} (red : ReducesTo scalar eval cap) (h : cap' ≤ cap) :
    ReducesTo scalar eval cap' :=
  fun ι _ w t k ht => red ι w t k fun x i => (ht x i).trans_le h

/-- A matrix table evaluates all exponents that fit its rows. -/
abbrev Reduces (scalar : Fin s → K) (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ))
    (j : Fin d) (p b : ℕ) : Prop :=
  ReducesTo (p := p) scalar
    (fun t => paths (List.ofFn fun i => select (rows i) (t i)).flatten j j) (2 ^ b)

/-- Pack the admission and public checks into the natural weight before reduction.
This lets the processor be specified only on valid inputs. -/
theorem ReducesTo.directoryTally {scalar : Fin s → K} {eval : (Fin s → ℕ) → ZMod p}
    (red : ReducesTo scalar eval b)
    {A R V : Type} [Fintype A] [Fintype R] [Fintype V] [DecidableEq V] {digits : ℕ}
    (admit : A → Prop) (pub : R → Prop) [DecidablePred admit] [DecidablePred pub]
    (count : A → R → (V → Claim s digits) → ℕ)
    (weight : A → R → (V → Claim s digits) → ℤ)
    (hw : ∀ a, admit a → ∀ r, pub r → ∀ g, weight a r g = count a r g)
    (hfit : Fintype.card V * (2 ^ digits - 1) < b) (k : ℕ)
    (htally : (k : K) = ∑ a, if admit a then ∑ r, if pub r then
      ∑ g : V → Claim s digits, (count a r g : K) *
        ∏ i, scalar i ^ ∑ v, (g v i).val else 0 else 0) :
    (k : ZMod p) = ∑ a, if admit a then ∑ r, if pub r then
      ∑ g : V → Claim s digits, (weight a r g : ZMod p) *
        eval (fun i => ∑ v, (g v i).val)
      else 0 else 0 := by
  let X := A × R × (V → Claim s digits)
  let w : X → ℕ := fun ⟨a, r, g⟩ => if admit a ∧ pub r then count a r g else 0
  let t : X → Fin s → ℕ := fun x i => ∑ v, (x.2.2 v i).val
  have ht (x : X) (i : Fin s) : t x i < b := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => 2 ^ digits - 1) ?_) ?_
    · intro v _
      exact Nat.le_sub_one_of_lt (x.2.2 v i).isLt
    · simpa using hfit
  refine (red X w t k ht ?_).symm.trans ?_ <;>
    simp +contextual [X, Fintype.sum_prod_type, w, t, Nat.cast_ite, ite_and, ite_mul,
      Finset.sum_ite_irrel, htally, hw]

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
