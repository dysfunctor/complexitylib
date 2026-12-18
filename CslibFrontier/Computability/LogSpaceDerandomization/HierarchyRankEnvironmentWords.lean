/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironment
public import CslibFrontier.Probability.PairwiseIndependentHash.ProductValidatedWords

/-!
# Conditional walks of the rank environment as sums over words and wraps

The conditional walk on environments retaining a source and a terminal averages over words of
generators. Such a word moves the environment by a permutation that depends on the pair of
identifiers only through the wraps of its steps. Summing over all wraps, with the test that a wrap
is the right one, the new environment depends on the word and the wraps only.

A program that stores the word and the wraps hence knows the environment of the callee without
knowing the identifiers.

## Main definitions

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.wordMove`: the environment
  moved by a word with wraps.

## Main results

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.conditionalWalk_graph`: the walk
  as an average over words of sums over wraps.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability RotationMap Matrix Cslib.LogSpaceDerandomization
  Cslib.LogSpaceDerandomization.HierarchyParams
open scoped BigOperators

variable {P J : ℕ} {V : Type*}

/-- The steps of a walk on environments. -/
abbrev Step (J : ℕ) : Type := ComponentLazyStep 4 J

/-- The environment moved by the word `w` of steps with the wraps `z`, each channel `j` at the side
`L j`. It does not depend on identifiers. -/
@[expose] def wordMove (L : Fin J → ℕ) {n : ℕ} (w : Fin n → Step J) (z : Fin n → Fin 4 → ℤ)
    (σ : Environment P J) : Environment P J :=
  (componentWordPerm (H := 4) (M := 1) (P := fun _ ↦ P) L w z (σ, 0)).1

/-- The wraps `z` are the ones that keep the identifiers `y` in their boxes along `w`. -/
@[expose] def WordFits (L : Fin J → ℕ) (y : Fin J → ZMod P) {n : ℕ} (w : Fin n → Step J)
    (z : Fin n → Fin 4 → ℤ) (σ : Environment P J) : Prop :=
  IsValidComponentWord (H := 4) (M := 1) (P := fun _ ↦ P) L y w z (σ, 0)

instance (L : Fin J → ℕ) (y : Fin J → ZMod P) {n : ℕ} (w : Fin n → Step J)
    (z : Fin n → Fin 4 → ℤ) (σ : Environment P J) : Decidable (WordFits L y w z σ) :=
  instDecidableIsValidComponentWord ..

variable [Fact P.Prime]

/-- The words of `n` wraps. -/
@[expose] def wraps (n : ℕ) : Finset (Fin n → Fin 4 → ℤ) :=
  Fintype.piFinset fun _ ↦ affineWrapBox 4

open Classical in
/-- **The conditional walk over words and wraps.** -/
theorem conditionalWalk_graph (s t : Fin J) (hst : s ≠ t) (Ls Lt : ℕ) [NeZero Ls] [NeZero Lt]
    (hs : Ls ≤ P) (ht : Lt ≤ P) (a b : V → ZMod P) (n : V → V → ℕ)
    (F : Environment P J → V → V → ℝ) (σ : Environment P J) (x z : V) :
    conditionalWalk (X s Ls a) (Y t Lt b) (graph s t hst Ls Lt hs ht a b) n F σ x z =
      if X s Ls a σ x ∧ Y t Lt b σ z then
        𝔼 w : Fin (2 * n x z) → Step J, ∑ e ∈ wraps (2 * n x z),
          if WordFits (pairSide (P := P) s t Ls Lt) (pairId s t (a x) (b z)) w e σ then
            F (wordMove (pairSide (P := P) s t Ls Lt) w e σ) x z else 0
      else 0 := by
  by_cases h : X s Ls a σ x ∧ Y t Lt b σ z
  · have hm : σ ∈ ({σ | X s Ls a σ x ∧ Y t Lt b σ z} : Finset (Environment P J)) := by simpa using h
    rw [conditionalWalk, dite_eq_left hm, ite_eq_left h]
    rw [graph, walk_pow_reindex, Equiv.symm_symm]
    exact walk_pow_componentMove_eq_expect_word (pairSide_le s t Ls Lt hs ht)
      (fun A ↦ F A.1 x z) _ (pairEquiv s t hst Ls Lt a b x z ⟨σ, hm⟩)
  · have hm : σ ∉ ({σ | X s Ls a σ x ∧ Y t Lt b σ z} : Finset (Environment P J)) := by simpa using h
    rw [conditionalWalk, dite_eq_right hm, ite_eq_right h]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
