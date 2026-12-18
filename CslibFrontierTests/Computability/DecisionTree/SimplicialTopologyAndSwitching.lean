/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching`

Concrete non-vacuous witnesses exercising every headline theorem:
* Collapsible edge complex on `Fin 2` (`reducedEulerChar = 0`, `reducedBetti = 0` over `ZMod 2`
  and `ℚ`, chain nilpotence `∂_k * ∂_{k+1} = 0`).
* Transitive `3`-group (`Multiplicative (ZMod 3)`) action on the `3`-vertex discrete complex
  (`reducedEulerChar = 1 - χ = -2 ≡ 1 (mod 3)` under the negated sign convention,
  non-collapsibility, and decision-tree complexity `3`).
* Zero-Euler-characteristic witness `wedgeCircleSphereComplex` on `Fin 6` (`χ̃ = 0`, top Fourier
  coefficient `0`, `β̃₀ = 0`, `β̃₁ = 1`, `β̃₂ = 1` over both `ZMod 2` and `ℚ`, non-collapsibility,
  per-input evasiveness, and `D(f) = 6`).
* Asymmetric zero-Euler-characteristic simplicial join `wedgeJoinSkeleton` with explicit positive
  link-persistence count (`M = 3150` at `m = 10, r = 4, ℓ = 8, s = 6`) and genuine `d = 2`
  non-vacuous `AC⁰` circuit witnesses pairing `exists_depth_le_two_circuit_outsideIndicator` with
  the size lower bounds at `d = 2, s = 256, m = 4297064698` (`2000000000 ≤ C.size` on the fixed
  `(s, d)`-independent family `r = m / 2`, and `4000000000 ≤ C.size` on the `(m, s, d)`-tuned
  threshold).
-/

public section

namespace CslibFrontierTests.Computability.DecisionTree.SimplicialTopologyAndSwitching

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Combinatorics
open Cslib.Combinatorics.AbstractSimplicialComplex Finset

/-! ### 1. Collapsible 1-simplex witness on `Fin 2` -/

/-- The filled edge `{∅, {0}, {1}, {0, 1}}` on `Fin 2`. -/
def filledEdgeComplex : AbstractSimplicialComplex (Fin 2) where
  faces := Finset.univ.powerset
  empty_mem := by decide
  down_closed := fun _ _ => Finset.mem_powerset.2 (Finset.subset_univ _)

/-- `filledEdgeComplex` is Whitehead-collapsible via the free-face pair `({1}, {0, 1})`. -/
theorem filledEdgeComplex_whiteheadCollapsible : filledEdgeComplex.WhiteheadCollapsible := by
  refine WhiteheadCollapsible.collapse (Δ' := singleVertex (0 : Fin 2)) (σ := {1}) (τ := {0, 1})
    ?_ (by decide) (WhiteheadCollapsible.vertex (0 : Fin 2))
  exact
    { mem_left := by decide
      mem_right := by decide
      nonempty := by decide
      ssubset := by decide
      card_sdiff := by decide
      unique_coface := by decide }

/-- Collapsibility of `filledEdgeComplex` forces `χ̃ = 0`, `β̃_k = 0` over `ZMod 2` and `ℚ`, and
chain nilpotence `∂₀ * ∂₁ = 0`. -/
theorem filledEdgeComplex_invariants :
    filledEdgeComplex.reducedEulerChar = 0 ∧
      filledEdgeComplex.reducedBetti (ZMod 2) 0 = 0 ∧
      filledEdgeComplex.reducedBetti ℚ 1 = 0 ∧
      filledEdgeComplex.boundaryMatrix ℚ 0 * filledEdgeComplex.boundaryMatrix ℚ 1 = 0 :=
  ⟨filledEdgeComplex_whiteheadCollapsible.reducedEulerChar_eq_zero,
    filledEdgeComplex_whiteheadCollapsible.reducedBetti_eq_zero (ZMod 2) 0,
    filledEdgeComplex_whiteheadCollapsible.reducedBetti_eq_zero ℚ 1,
    filledEdgeComplex.boundaryMatrix_mul_succ_eq_zero ℚ 0⟩

/-! ### 2. Transitive `3`-group witness on `Fin 3` -/

/-- Three isolated vertices `{∅, {0}, {1}, {2}}` on `Fin 3`
(`reducedEulerChar = 1 - χ = -2 ≡ 1 (mod 3)` under the negated sign convention). -/
def discreteThreeComplex : AbstractSimplicialComplex (Fin 3) where
  faces := Finset.univ.powerset.filter fun σ => σ.card ≤ 1
  empty_mem := by decide
  down_closed := fun {σ τ} hτ hστ => by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hτ ⊢
    exact (Finset.card_le_card hστ).trans hτ

/-- Transitive `3`-group action certifies `3 ∣ χ̃ - 1`, non-collapsibility, and `D(f) = 3` on
`discreteThreeComplex`. -/
theorem discreteThreeComplex_pGroup_evasive :
    (3 : ℤ) ∣ discreteThreeComplex.reducedEulerChar - 1 ∧
      ¬ discreteThreeComplex.WhiteheadCollapsible ∧
      Cslib.DecisionTree.complexity discreteThreeComplex.outsideIndicator = 3 := by
  let _ : MulAction (Multiplicative (ZMod 3)) (Fin 3) :=
    { smul := fun g i => ⟨((Multiplicative.toAdd g).val + i.val) % 3, Nat.mod_lt _ (by decide)⟩
      one_smul := fun i => by
        apply Fin.ext
        change (0 + i.val) % 3 = i.val
        omega
      mul_smul := fun g h i => by
        apply Fin.ext
        change ((Multiplicative.toAdd g + Multiplicative.toAdd h).val + i.val) % 3 =
          ((Multiplicative.toAdd g).val + ((Multiplicative.toAdd h).val + i.val) % 3) % 3
        have hadd : (Multiplicative.toAdd g + Multiplicative.toAdd h).val =
            ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) % 3 := ZMod.val_add _ _
        rw [hadd]
        omega }
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hP : IsPGroup 3 (Multiplicative (ZMod 3)) :=
    IsPGroup.of_card (n := 1) (by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
      decide)
  have _ : MulAction.IsPretransitive (Multiplicative (ZMod 3)) (Fin 3) :=
    ⟨fun a b => by
      refine ⟨Multiplicative.ofAdd ((b.val + 3 - a.val : ℕ) : ZMod 3), ?_⟩
      apply Fin.ext
      change (((b.val + 3 - a.val : ℕ) : ZMod 3).val + a.val) % 3 = b.val
      rw [ZMod.val_natCast]
      omega⟩
  have hinv : ∀ (g : Multiplicative (ZMod 3)) (σ : Finset (Fin 3)),
      σ ∈ discreteThreeComplex.faces → σ.image (g • ·) ∈ discreteThreeComplex.faces := by
    intro g σ hσ
    simp only [discreteThreeComplex, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and] at hσ ⊢
    exact (Finset.card_image_le).trans hσ
  have hnontriv : Finset.univ ∉ discreteThreeComplex.faces := by decide
  have hdvd := reducedEulerChar_sub_one_dvd_of_pGroup_transitive hP hinv hnontriv
  have hnc := not_whiteheadCollapsible_of_pGroup_transitive hP hinv hnontriv
  have hcomp := decisionTree_complexity_eq_card_of_not_whiteheadCollapsible hnc
  rw [Fintype.card_fin] at hcomp
  exact ⟨hdvd, hnc, hcomp⟩

/-! ### 3. Concrete zero-Euler-characteristic witness `wedgeCircleSphereComplex` -/

/-- `wedgeCircleSphereComplex` has `χ̃ = 0` and top Fourier coefficient `0`, yet `β̃₁ = β̃₂ = 1`
over both `ZMod 2` and `ℚ`, forcing `D(f) = 6` and full querying on every computing tree. -/
theorem wedgeCircleSphereComplex_witness :
    wedgeCircleSphereComplex.reducedEulerChar = 0 ∧
      BitString.fourierCoeff
        (fun x => BitString.signVal (wedgeCircleSphereComplex.outsideIndicator x))
        Finset.univ = 0 ∧
      wedgeCircleSphereComplex.reducedBetti (ZMod 2) 0 = 0 ∧
      wedgeCircleSphereComplex.reducedBetti (ZMod 2) 1 = 1 ∧
      wedgeCircleSphereComplex.reducedBetti (ZMod 2) 2 = 1 ∧
      wedgeCircleSphereComplex.reducedBetti ℚ 1 = 1 ∧
      wedgeCircleSphereComplex.reducedBetti ℚ 2 = 1 ∧
      ¬ wedgeCircleSphereComplex.WhiteheadCollapsible ∧
      Cslib.DecisionTree.complexity wedgeCircleSphereComplex.outsideIndicator = 6 :=
  ⟨wedgeCircleSphereComplex_reducedEulerChar,
    wedgeCircleSphereComplex_fourierCoeff_univ,
    wedgeCircleSphereComplex_reducedBetti_zero (ZMod 2),
    wedgeCircleSphereComplex_reducedBetti_one (ZMod 2),
    wedgeCircleSphereComplex_reducedBetti_two (ZMod 2),
    wedgeCircleSphereComplex_reducedBetti_one ℚ,
    wedgeCircleSphereComplex_reducedBetti_two ℚ,
    not_whiteheadCollapsible_wedgeCircleSphereComplex,
    decisionTree_complexity_eq_card_of_reducedBetti_pos (ZMod 2)
      (by
        rw [wedgeCircleSphereComplex_reducedBetti_one (ZMod 2)]
        norm_num)⟩

/-- Per-input evasiveness on a concrete decision tree computing
`wedgeCircleSphereComplex.outsideIndicator`. -/
theorem wedgeCircleSphereComplex_concrete_tree_evasive :
    let t := Cslib.DecisionTree.queryAll wedgeCircleSphereComplex.outsideIndicator
      Finset.univ.toList (fun _ => false)
    ∃ x : Fin 6 → Bool, t.queries x = Finset.univ := by
  refine exists_queries_eq_univ_of_not_whiteheadCollapsible
    not_whiteheadCollapsible_wedgeCircleSphereComplex (fun x => ?_)
  rw [Cslib.DecisionTree.eval_queryAll]
  congr 1
  funext j
  have hj : j ∈ (Finset.univ : Finset (Fin 6)).toList :=
    Finset.mem_toList.2 (Finset.mem_univ j)
  simp only [hj, ↓reduceIte]

/-! ### 4. Asymmetric zero-Euler-characteristic link-persistence and `AC⁰` witnesses -/

/-- `wedgeJoinSkeleton 10 4` has `χ̃ = 0`, vanishing top Fourier coefficient, is non-symmetric,
and satisfies `HasLinkPersistenceCount` at `(ℓ = 8, s = 6)` with `M = 3150`. -/
theorem wedgeJoinSkeleton_persistence_witness :
    (wedgeJoinSkeleton 10 4).reducedEulerChar = 0 ∧
      BitString.fourierCoeff
        (fun x => BitString.signVal ((wedgeJoinSkeleton 10 4).outsideIndicator x))
        Finset.univ = 0 ∧
      (∃ x y : Fin (6 + 10) → Bool,
        (BitString.supportEquiv x).card = (BitString.supportEquiv y).card ∧
          (wedgeJoinSkeleton 10 4).outsideIndicator x ≠
            (wedgeJoinSkeleton 10 4).outsideIndicator y) ∧
      HasLinkPersistenceCount (wedgeJoinSkeleton 10 4) 8 6 3150 := by
  refine ⟨wedgeJoinSkeleton_reducedEulerChar 10 4,
    wedgeJoinSkeleton_fourierCoeff_univ 10 4, ?_, ?_⟩
  · exact ⟨_, _, wedgeJoinSkeleton_outsideIndicator_not_symmetric 10 4⟩
  · have h := wedgeJoinSkeleton_hasLinkPersistenceCount (m := 10) (r := 4) (ℓ := 8) (s := 6)
      (by decide) (by decide) (by decide)
    have hval : Nat.choose 10 (8 - 6) * Nat.choose (6 + 10 - 8) 4 = 3150 := by
      decide
    rwa [hval] at h

/-- Genuine non-vacuous `d = 2` `AC⁰` witness on the fixed `(s, d)`-independent family
`wedgeJoinSkeleton m (m / 2)` at `s = 256, m = 4297064698`: a depth-`≤ 2` unbounded-fan-in circuit
computing the indicator exists (via monotone DNF) and satisfies `2000000000 ≤ C.size`. -/
theorem wedgeJoinSkeleton_ac0_depth2_half_nonvacuous :
    (∃ C : Circuit Unbounded.signature (6 + 4297064698) 1,
      C.Computes Unbounded.interpretation
        (single (wedgeJoinSkeleton 4297064698 (4297064698 / 2)).outsideIndicator) ∧
      C.depth ≤ 2) ∧
    ∀ C : Circuit Unbounded.signature (6 + 4297064698) 1,
      C.Computes Unbounded.interpretation
        (single (wedgeJoinSkeleton 4297064698 (4297064698 / 2)).outsideIndicator) →
      C.depth ≤ 2 → 2000000000 ≤ C.size := by
  obtain ⟨D, hD, hdD⟩ :=
    exists_depth_le_two_circuit_outsideIndicator (wedgeJoinSkeleton 4297064698 (4297064698 / 2))
  refine ⟨⟨D, hD, hdD⟩, fun C hC hd => ?_⟩
  have hlb := ac0_size_lower_bound_wedgeJoinSkeleton_half (m := 4297064698) (s := 256) (d := 2)
    (by norm_num) (by norm_num) (by norm_num) hC hd
  have hnum : 2000000000 * (2 * (6 + 4297064698 + 1) ^ 7) ≤ 2 ^ 256 := by norm_num
  have hpos : 0 < 2 * (6 + 4297064698 + 1) ^ 7 := by norm_num
  have hmul : 2000000000 * (2 * (6 + 4297064698 + 1) ^ 7) ≤
      C.size * (2 * (6 + 4297064698 + 1) ^ 7) := by
    calc 2000000000 * (2 * (6 + 4297064698 + 1) ^ 7)
        ≤ 2 ^ 256 := hnum
      _ ≤ 2 * (6 + 4297064698 + 1) ^ 7 * C.size := hlb
      _ = C.size * (2 * (6 + 4297064698 + 1) ^ 7) := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Genuine non-vacuous `d = 2` `AC⁰` witness on the `(m, s, d)`-tuned threshold instantiation
`ac0_size_lower_bound_wedgeJoinSkeleton` at `d = 2, s = 256, m = 4297064698`: a depth-`≤ 2`
unbounded-fan-in circuit exists and satisfies `4000000000 ≤ C.size`. -/
theorem wedgeJoinSkeleton_ac0_depth2_tuned_nonvacuous :
    (∃ C : Circuit Unbounded.signature (6 + 4297064698) 1,
      C.Computes Unbounded.interpretation
        (single (wedgeJoinSkeleton 4297064698
          ((6 + 4297064698 - (6 + 4297064698) / (16 * 256 + 1) ^ 2) / 2)).outsideIndicator) ∧
      C.depth ≤ 2) ∧
    ∀ C : Circuit Unbounded.signature (6 + 4297064698) 1,
      C.Computes Unbounded.interpretation
        (single (wedgeJoinSkeleton 4297064698
          ((6 + 4297064698 - (6 + 4297064698) / (16 * 256 + 1) ^ 2) / 2)).outsideIndicator) →
      C.depth ≤ 2 → 4000000000 ≤ C.size := by
  obtain ⟨D, hD, hdD⟩ := exists_depth_le_two_circuit_outsideIndicator
    (wedgeJoinSkeleton 4297064698
      ((6 + 4297064698 - (6 + 4297064698) / (16 * 256 + 1) ^ 2) / 2))
  refine ⟨⟨D, hD, hdD⟩, fun C hC hd => ?_⟩
  have hlb := ac0_size_lower_bound_wedgeJoinSkeleton (m := 4297064698) (s := 256) (d := 2)
    (by norm_num) (by norm_num) hC hd
  have hnum : 4000000000 * (6 + 4297064698 + 1) ^ 7 ≤ 2 ^ 256 := by norm_num
  have hpos : 0 < (6 + 4297064698 + 1) ^ 7 := by norm_num
  have hmul : 4000000000 * (6 + 4297064698 + 1) ^ 7 ≤
      C.size * (6 + 4297064698 + 1) ^ 7 := by
    calc 4000000000 * (6 + 4297064698 + 1) ^ 7
        ≤ 2 ^ 256 := hnum
      _ ≤ (6 + 4297064698 + 1) ^ 7 * C.size := hlb
      _ = C.size * (6 + 4297064698 + 1) ^ 7 := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul hpos

end CslibFrontierTests.Computability.DecisionTree.SimplicialTopologyAndSwitching
