/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.Invariants
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.DepthThreeConjecture
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Rectifier.NormGraph
import CslibFrontier.Computability.Circuit.Boolean.ACC0
import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.NormGraphBounds
import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.ProjectiveDimension
import CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.StarCoverReductions
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.ValiantDepthReduction
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Computability.Circuit.Unfolding
import Mathlib.NumberTheory.Bertrand

/-!
# Extremal Graph Biclique Covers and Pudlák–Rödl Projective-Dimension Reductions

This module assembles the headline extremal-graph and projective-dimension circuit lower-bound
theorems built on top of four modular submodules:

* `CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.Invariants`:
  monochromatic biclique cover number `bicliqueCoverNumber`, two-level co-biclique / star cover
  cost `bipartiteStarCoverCost`, Pudlák–Rödl projective dimension `bipartiteProjDim`, Zarankiewicz
  rectangle and co-biclique atom bounds, general counting inequalities, and the truth-table bridge
  (`splitMatrix`, `languageOfBipartiteFamily`).
* `CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.NormGraphBounds`:
  zero-padding (`zeroPadMatrix`) and degree bounds for Kollár–Rónyai–Szabó projective norm graphs.
* `CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.StarCoverReductions`:
  depth-3 unbounded DAG conversion to two-level star covers and selector-bit self-dualization.
* `CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.ProjectiveDimension`:
  branching-program linear-equation subspaces and NNF-to-branching-program compilation.

## Main definitions

Re-exported from
`CslibFrontier.Computability.Circuit.Boolean.BicliqueCoverAndProjectiveDim.Invariants`:

* `Cslib.maxRowWeight`, `Cslib.maxColWeight`: maximum row and column `true`-weights of a Boolean
  matrix.
* `Cslib.IsBicliqueCover`, `Cslib.bicliqueCoverNumber`: monochromatic biclique covers and `bc(A)`.
* `Cslib.CoBicliqueClause`, `Cslib.IsBipartiteStarCover`, `Cslib.bipartiteStarCoverCost`: two-level
  co-biclique / star covers and `sc₂(A)`.
* `Cslib.IsBipartiteProjRep`, `Cslib.bipartiteProjDim`: Pudlák–Rödl subspace-intersection
  representations and projective dimension `pd_K(A)`.
* `Cslib.Circuits.Boolean.splitMatrix`, `Cslib.Circuits.Boolean.languageOfBipartiteFamily`:
  bipartite truth-table matrix of a Boolean function and all-length language of a bipartite matrix
  family.

## Main results

* `Cslib.boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg`
* `Cslib.boolMatrixWeight_le_min_pow_cobiclique_of_bipartiteFree`
* `Cslib.exists_bipartiteGraph_starCoverCost_ge`
* `Cslib.exists_bipartiteGraph_projDim_zmodTwo_ge`
* `Cslib.Circuits.Boolean.bicliqueCoverNumber_le_altFormula_two_length`
* `Cslib.Circuits.Boolean.boolMatrixWeight_le_altFormula_three_of_bipartiteFree`
* `Cslib.Circuits.Boolean.bicliqueCoverNumber_projectiveNormMatrix_ge`
* `Cslib.Circuits.Boolean.exists_normGraph_altFormula_two_and_three_lb`
* `Cslib.Circuits.Boolean.bipartiteStarCoverCost_add_one_le_altFormula_three_size`
* `Cslib.Circuits.Boolean.not_linear_size_log_depth_b2_of_starCoverCost_lb`
* `Cslib.Circuits.Boolean.depthThreeStronglyExpForP_of_starCoverCost_exp_lb`
* `Cslib.Circuits.Boolean.bipartiteProjDim_le_branchingProgram_size_add_one`
* `Cslib.Circuits.Boolean.notMem_NC_one_of_bipartiteProjDim`

## Implementation notes

* Only `Invariants` is `public import`ed here so downstream clients receive the core invariant
  definitions and all thirteen headline theorems without pulling in internal DAG-conversion,
  zero-padding, or branching-program-compilation helpers (`NormGraphBounds`, `StarCoverReductions`,
  and `ProjectiveDimension` are proof-only `import`s).
* All thirteen headline theorems remain defined in this module so the result-registry entries in
  `CslibFrontierResults.Entries.CircuitLowerBoundsAndPIT` keep a single defining module per entry.

## References

* [S. Jukna, *On graph complexity*][Jukna2006]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [J. Kollár, L. Rónyai, T. Szabó, *Norm-Graphs and Bipartite Turán Numbers*][KollarRonyaiSzabo1996]
* [R. Paturi, M. E. Saks, F. Zane, *Exponential lower bounds for depth 3 Boolean
  circuits*][PaturiSaksZane2000]
* [P. Pudlák, V. Rödl, *A combinatorial approach to complexity*][PudlakRodl1992]
* [P. Pudlák, V. Rödl, P. Savický, *Graph complexity*][PudlakRodlSavicky1988]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Cslib

open Finset

/-! ### Section 1: Zarankiewicz biclique/co-biclique bounds and counting non-vacuity -/

section MatrixBounds

variable {U V : Type*}

/-- Elementary degree-aware Zarankiewicz (`K_{s+1,t+1}`-free) biclique-cover bound:
if `A : Matrix U V Bool` contains no `(s + 1) × (t + 1)` all-`true` submatrix, then
`boolMatrixWeight A ≤ bicliqueCoverNumber A * max (s * maxRowWeight A) (t * maxColWeight A)`. -/
theorem boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg
    [Fintype U] [Fintype V] (A : Matrix U V Bool) {s t : ℕ}
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    boolMatrixWeight A ≤ bicliqueCoverNumber A *
      max (s * maxRowWeight A) (t * maxColWeight A) := by
  classical
  obtain ⟨X, Y, hcov⟩ := exists_isBicliqueCover_bicliqueCoverNumber A
  let Xf : Fin (bicliqueCoverNumber A) → Finset U := fun i => univ.filter (· ∈ X i)
  let Yf : Fin (bicliqueCoverNumber A) → Finset V := fun i => univ.filter (· ∈ Y i)
  have hsub : (univ.filter fun p : U × V => A p.1 p.2 = true) ⊆
      univ.biUnion fun i => Xf i ×ˢ Yf i := by
    rintro ⟨u, v⟩ hp
    obtain ⟨i, hu, hv⟩ := hcov.covers u v (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨i, mem_univ i,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ u, hu⟩, mem_filter.mpr ⟨mem_univ v, hv⟩⟩⟩
  calc boolMatrixWeight A
      ≤ #(univ.biUnion fun i => Xf i ×ˢ Yf i) := card_le_card hsub
    _ ≤ ∑ i, #(Xf i ×ˢ Yf i) := card_biUnion_le
    _ = ∑ i, #(Xf i) * #(Yf i) := sum_congr rfl fun i _ => card_product _ _
    _ ≤ ∑ _i : Fin (bicliqueCoverNumber A),
          max (s * maxRowWeight A) (t * maxColWeight A) := by
        refine sum_le_sum fun i _ => card_mul_le_max_deg_of_allTrue A hfree (Xf i) (Yf i) ?_
        intro u hu v hv
        exact hcov.monochromatic i u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
    _ = bicliqueCoverNumber A *
          max (s * maxRowWeight A) (t * maxColWeight A) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Co-biclique boolean-atom partition bound [PudlakRodlSavicky1988], [Jukna2012]: if `A` avoids
`(s + 1) × (t + 1)` all-`true` submatrices, `H ≤ A`, and `bicliqueCoverNumber (H.map (!·)) ≤ d`,
then `boolMatrixWeight H` satisfies both the `3 ^ d` degree-aware bound and the `2 ^ d`
global-cardinality bound. -/
theorem boolMatrixWeight_le_min_pow_cobiclique_of_bipartiteFree
    [Fintype U] [Fintype V] (A H : Matrix U V Bool) {s t d : ℕ}
    (hHA : ∀ u v, H u v = true → A u v = true)
    (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d)
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    boolMatrixWeight H ≤ min
      (3 ^ d * max (s * maxRowWeight A) (t * maxColWeight A))
      (2 ^ d * (s * Fintype.card V + t * Fintype.card U)) :=
  le_min (boolMatrixWeight_le_three_pow_cobiclique_of_bipartiteFree A H hHA hbc hfree)
    (boolMatrixWeight_le_two_pow_cobiclique_of_bipartiteFree A H hHA hbc hfree)

/-- Counting non-vacuity for `bipartiteStarCoverCost` [PudlakRodlSavicky1988]: for every `N ≥ 4`,
there exists an `N × N` Boolean matrix `A` with `(N - 1) / 2 < bipartiteStarCoverCost A`. -/
theorem exists_bipartiteGraph_starCoverCost_ge {N : ℕ} (hN : 4 ≤ N) :
    ∃ A : Matrix (Fin N) (Fin N) Bool, (N - 1) / 2 < bipartiteStarCoverCost A := by
  by_contra hall
  push Not at hall
  have hcard_le := two_pow_sq_le_of_forall_bipartiteStarCoverCost_le hall
  have hexp_lt : (2 * N + 1) * ((N - 1) / 2) < N * N := by
    have h2C1 : 2 * ((N - 1) / 2) + 1 ≤ N := by omega
    nlinarith
  exact not_lt_of_ge hcard_le (Nat.pow_lt_pow_right (by decide) hexp_lt)

/-- Counting non-vacuity for `bipartiteProjDim` over `ZMod 2` [PudlakRodl1992]: for every `N ≥ 8`,
there exists an `N × N` Boolean matrix `A` with
`Nat.sqrt ((N - 1) / 2) < bipartiteProjDim (ZMod 2) A`. -/
theorem exists_bipartiteGraph_projDim_zmodTwo_ge {N : ℕ} (hN : 8 ≤ N) :
    ∃ A : Matrix (Fin N) (Fin N) Bool,
      Nat.sqrt ((N - 1) / 2) < bipartiteProjDim (ZMod 2) A := by
  by_contra hall
  push Not at hall
  set D := Nat.sqrt ((N - 1) / 2)
  have hcard_le := two_pow_sq_le_of_forall_bipartiteProjDim_zmodTwo_le hall
  have hexp_lt : 2 * N * (D * D) < N * N := by
    have hD2 : D * D ≤ (N - 1) / 2 := Nat.sqrt_le ((N - 1) / 2)
    have h2D2_1 : 2 * (D * D) + 1 ≤ N := by omega
    have hmul : 2 * N * (D * D) = N * (2 * (D * D)) := by ring
    exact hmul ▸ Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact not_lt_of_ge hcard_le (Nat.pow_lt_pow_right (by decide) hexp_lt)

end MatrixBounds

end Cslib

namespace Cslib.Circuits.Boolean

open Finset Filter Cslib.Circuits Cslib.BranchingPrograms Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 2: Unconditional depth-2/3 `AltFormula` and norm-graph lower bounds -/

section NormGraphLowerBounds

variable {m₁ m₂ : ℕ}

/-- Every non-monotone DNF (`F : AltFormula (m₁ + m₂) 2` evaluated with `.or` at the root) induces
a monochromatic biclique cover of `splitMatrix (AltFormula.eval .or F)` of size `≤ F.length`. -/
theorem bicliqueCoverNumber_le_altFormula_two_length (F : AltFormula (m₁ + m₂) 2) :
    Cslib.bicliqueCoverNumber (splitMatrix (AltFormula.eval .or F)) ≤ F.length := by
  let X : Fin F.length → Set (BitString m₁) := fun idx =>
    {u | ∀ lit ∈ F[idx.val], ∀ i₁ : Fin m₁, lit.1 = Fin.castAdd m₂ i₁ → u i₁ = lit.2}
  let Y : Fin F.length → Set (BitString m₂) := fun idx =>
    {v | ∀ lit ∈ F[idx.val], ∀ i₂ : Fin m₂, lit.1 = Fin.natAdd m₁ i₂ → v i₂ = lit.2}
  have hterm : ∀ (idx : Fin F.length) (u : BitString m₁) (v : BitString m₂),
      AltFormula.eval .and F[idx.val] (Fin.append u v) = true ↔ u ∈ X idx ∧ v ∈ Y idx := by
    intro idx u v
    simp only [AltFormula.eval, List.all_eq_true, Logic.PL.Literal.eval, beq_iff_eq, X, Y,
      Set.mem_ofPred_eq]
    constructor
    · intro hall
      refine ⟨fun lit hlit i₁ hi₁ => ?_, fun lit hlit i₂ hi₂ => ?_⟩
      · have h := hall lit hlit
        rwa [hi₁, Fin.append_left] at h
      · have h := hall lit hlit
        rwa [hi₂, Fin.append_right] at h
    · rintro ⟨hu, hv⟩ ⟨k, pol⟩ hlit
      induction k using Fin.addCases with
      | left i₁ =>
        rw [Fin.append_left]
        exact hu (Fin.castAdd m₂ i₁, pol) hlit i₁ rfl
      | right i₂ =>
        rw [Fin.append_right]
        exact hv (Fin.natAdd m₁ i₂, pol) hlit i₂ rfl
  refine Cslib.bicliqueCoverNumber_le_of_isBicliqueCover (X := X) (Y := Y)
    { monochromatic := fun idx u v hu hv => ?_
      covers := fun u v huv => ?_ }
  · change (F.any fun t => AltFormula.eval .and t (Fin.append u v)) = true
    rw [List.any_eq_true]
    exact ⟨F[idx.val], List.getElem_mem idx.isLt, (hterm idx u v).mpr ⟨hu, hv⟩⟩
  · change (F.any fun t => AltFormula.eval .and t (Fin.append u v)) = true at huv
    rw [List.any_eq_true] at huv
    obtain ⟨t, htF, hteval⟩ := huv
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp htF
    exact ⟨⟨idx, hidx⟩, (hterm ⟨idx, hidx⟩ u v).mp hteval⟩

/-- Non-monotone bounded-middle-fan-in depth-3 `AltFormula` Zarankiewicz bound: if every middle
`AND`-branch `g ∈ F` has fan-in `≤ d` and `splitMatrix (AltFormula.eval .or F)` avoids
`(s + 1) × (t + 1)` all-`true` submatrices, then its weight is bounded via co-biclique atom
partitioning. -/
theorem boolMatrixWeight_le_altFormula_three_of_bipartiteFree {s t d : ℕ}
    (F : AltFormula (m₁ + m₂) 3)
    (hmid : ∀ g ∈ F, g.length ≤ d)
    (hfree : ∀ (I : Finset (BitString m₁)) (J : Finset (BitString m₂)), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, splitMatrix (AltFormula.eval .or F) u v = true)) :
    Cslib.boolMatrixWeight (splitMatrix (AltFormula.eval .or F)) ≤ F.length * min
      (3 ^ d * max (s * Cslib.maxRowWeight (splitMatrix (AltFormula.eval .or F)))
                   (t * Cslib.maxColWeight (splitMatrix (AltFormula.eval .or F))))
      (2 ^ d * (s * 2 ^ m₂ + t * 2 ^ m₁)) := by
  classical
  let A := splitMatrix (AltFormula.eval .or F)
  let B := min
    (3 ^ d * max (s * Cslib.maxRowWeight A) (t * Cslib.maxColWeight A))
    (2 ^ d * (s * 2 ^ m₂ + t * 2 ^ m₁))
  let H : Fin F.length → Matrix (BitString m₁) (BitString m₂) Bool :=
    fun idx => splitMatrix (AltFormula.eval .and F[idx.val])
  have hH_le_B : ∀ idx : Fin F.length, Cslib.boolMatrixWeight (H idx) ≤ B := by
    intro idx
    have hHA : ∀ u v, H idx u v = true → A u v = true := by
      intro u v huv
      change (F.any fun g => AltFormula.eval .and g (Fin.append u v)) = true
      rw [List.any_eq_true]
      exact ⟨F[idx.val], List.getElem_mem idx.isLt, huv⟩
    have hcompl :
        (H idx).map (!·) = splitMatrix (AltFormula.eval .or (AltFormula.neg F[idx.val])) := by
      ext u v
      simp only [H, splitMatrix, Matrix.map_apply, Matrix.of_apply]
      exact (AltFormula.eval_neg F[idx.val] .and (Fin.append u v)).symm
    have hbc : Cslib.bicliqueCoverNumber ((H idx).map (!·)) ≤ d := by
      rw [hcompl]
      have hlen : (AltFormula.neg F[idx.val]).length = F[idx.val].length := List.length_map _
      exact (bicliqueCoverNumber_le_altFormula_two_length _).trans
        (hlen.le.trans (hmid F[idx.val] (List.getElem_mem idx.isLt)))
    simpa only [B, BitString.card] using
      Cslib.boolMatrixWeight_le_min_pow_cobiclique_of_bipartiteFree A (H idx) hHA hbc hfree
  have hcover : (univ.filter fun p : BitString m₁ × BitString m₂ => A p.1 p.2 = true) ⊆
      univ.biUnion fun idx : Fin F.length => univ.filter fun p => H idx p.1 p.2 = true := by
    rintro ⟨u, v⟩ hp
    have ht : (F.any fun g => AltFormula.eval .and g (Fin.append u v)) = true :=
      (mem_filter.mp hp).2
    rw [List.any_eq_true] at ht
    obtain ⟨g, hgF, hgev⟩ := ht
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hgF
    exact mem_biUnion.mpr ⟨⟨idx, hidx⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hgev⟩⟩
  calc Cslib.boolMatrixWeight A
      ≤ #(univ.biUnion fun idx : Fin F.length =>
          univ.filter fun p : BitString m₁ × BitString m₂ => H idx p.1 p.2 = true) :=
        card_le_card hcover
    _ ≤ ∑ idx : Fin F.length, Cslib.boolMatrixWeight (H idx) := card_biUnion_le
    _ ≤ ∑ _idx : Fin F.length, B := sum_le_sum fun idx _ => hH_le_B idx
    _ = F.length * B := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem max_deg_bound_of_weights_le {U V : Type*} [Fintype U] [Fintype V]
    (M : Matrix U V Bool) (s : ℕ) {w : ℕ}
    (hrow : Cslib.maxRowWeight M ≤ w) (hcol : Cslib.maxColWeight M ≤ w) :
    max (s * Cslib.maxRowWeight M) (s.factorial * Cslib.maxColWeight M) ≤ s.factorial * w :=
  max_le (Nat.mul_le_mul (Nat.self_le_factorial s) hrow) (Nat.mul_le_mul_left _ hcol)

/-- Unconditional Zarankiewicz biclique-cover lower bound on Kollár–Rónyai–Szabó projective norm
graphs ([KollarRonyaiSzabo1996]): for every prime `p` and `s ≠ 0`,
`p ^ s * (p - 1) ≤ s.factorial * Cslib.bicliqueCoverNumber (projectiveNormMatrix p s)`. -/
theorem bicliqueCoverNumber_projectiveNormMatrix_ge (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    p ^ s * (p - 1) ≤ s.factorial * Cslib.bicliqueCoverNumber (projectiveNormMatrix p s) := by
  have hlb := Cslib.boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg
    (projectiveNormMatrix p s) (not_exists_allTrue_submatrix_projectiveNormMatrix p hs)
  rw [boolMatrixWeight_projectiveNormMatrix p hs] at hlb
  have hmax := max_deg_bound_of_weights_le (projectiveNormMatrix p s) s
    (maxRowWeight_projectiveNormMatrix_le p hs) (maxColWeight_projectiveNormMatrix_le p hs)
  have hmul : (p ^ s * (p - 1)) * (p ^ s - 1) ≤
      (s.factorial * Cslib.bicliqueCoverNumber (projectiveNormMatrix p s)) * (p ^ s - 1) := by
    calc p ^ s * (p - 1) * (p ^ s - 1)
        ≤ Cslib.bicliqueCoverNumber (projectiveNormMatrix p s) * (s.factorial * (p ^ s - 1)) :=
          hlb.trans (Nat.mul_le_mul_left _ hmax)
      _ = (s.factorial * Cslib.bicliqueCoverNumber (projectiveNormMatrix p s)) * (p ^ s - 1) := by
          ring
  exact Nat.le_of_mul_le_mul_right hmul
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hs (Fact.out : p.Prime).one_lt))

/-- Unconditional `2 ^ Ω(n / 2)` non-monotone DNF and bounded-middle-fan-in depth-3 `AltFormula`
lower bounds obtained by zero-padding `projectiveNormMatrix p s` ([KollarRonyaiSzabo1996]) into
`BitString m × BitString m` (`m = (s + 1) * q`) at a Bertrand prime `2 ^ (q - 1) < p ≤ 2 ^ q`. -/
theorem exists_normGraph_altFormula_two_and_three_lb {s q : ℕ} (hs : s ≠ 0) (hq : 2 ≤ q) :
    ∃ f : BooleanFunction (((s + 1) * q) + ((s + 1) * q)),
      (∀ F₂ : AltFormula (((s + 1) * q) + ((s + 1) * q)) 2,
        (∀ x, AltFormula.eval .or F₂ x = f x) →
        2 ^ ((s + 1) * (q - 1)) ≤ s.factorial * F₂.length) ∧
      (∀ (d : ℕ) (F₃ : AltFormula (((s + 1) * q) + ((s + 1) * q)) 3),
        (∀ g ∈ F₃, g.length ≤ d) →
        (∀ x, AltFormula.eval .or F₃ x = f x) →
        2 ^ ((s + 1) * (q - 1)) ≤ F₃.length * (3 ^ d * s.factorial)) := by
  classical
  -- Step 1: Pick a Bertrand prime `2 ^ (q - 1) < p ≤ 2 ^ q` and bound `N = |NormVertex p s|`.
  have hpow_ne : 2 ^ (q - 1) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))
  obtain ⟨p, hp_prime, hp_gt, hp_le0⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (q - 1)) hpow_ne
  have hp_le : p ≤ 2 ^ q := by
    have hq1 : (q - 1) + 1 = q := by omega
    calc p ≤ 2 * 2 ^ (q - 1) := hp_le0
      _ = 2 ^ ((q - 1) + 1) := (pow_succ' 2 (q - 1)).symm
      _ = 2 ^ q := by rw [hq1]
  have : Fact p.Prime := ⟨hp_prime⟩
  set m := (s + 1) * q
  set N := Fintype.card (NormVertex p s)
  have hN_eq : N = p ^ s * (p - 1) := card_normVertex p hs
  have hN_le : N ≤ 2 ^ m := by
    rw [hN_eq]
    calc p ^ s * (p - 1) ≤ p ^ s * p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      _ = p ^ (s + 1) := (pow_succ p s).symm
      _ ≤ (2 ^ q) ^ (s + 1) := Nat.pow_le_pow_left hp_le (s + 1)
      _ = 2 ^ m := by rw [← pow_mul, mul_comm]
  have hN_ge : 2 ^ ((s + 1) * (q - 1)) ≤ N := by
    rw [hN_eq]
    calc 2 ^ ((s + 1) * (q - 1))
        = 2 ^ (s * (q - 1) + (q - 1)) := by rw [add_mul, one_mul]
      _ = (2 ^ (q - 1)) ^ s * 2 ^ (q - 1) := by rw [pow_add, mul_comm s (q - 1), pow_mul]
      _ ≤ p ^ s * (p - 1) := Nat.mul_le_mul (Nat.pow_le_pow_left hp_gt.le s) (by omega)
  -- Step 2: Zero-pad `projectiveNormMatrix p s` into `BitString m × BitString m`.
  let eV : NormVertex p s ≃ Fin N := Fintype.equivFin (NormVertex p s)
  let eB : BitString m ≃ Fin (2 ^ m) :=
    (Fintype.equivFin (BitString m)).trans (finCongr BitString.card)
  let Mpad := zeroPadMatrix eV eB (projectiveNormMatrix p s)
  let f : BooleanFunction (m + m) := fun x =>
    Mpad (fun i => x (Fin.castAdd m i)) (fun j => x (Fin.natAdd m j))
  have hsplit : splitMatrix f = Mpad := by
    ext u v
    simp only [splitMatrix, Matrix.of_apply, f, Fin.append_left, Fin.append_right]
  have hwt : Cslib.boolMatrixWeight (splitMatrix f) = N * (p ^ s - 1) := by
    rw [hsplit, zeroPadMatrix_boolMatrixWeight eV eB hN_le,
      boolMatrixWeight_projectiveNormMatrix p hs, hN_eq]
  have hrow_le : Cslib.maxRowWeight (splitMatrix f) ≤ p ^ s - 1 :=
    hsplit ▸ (zeroPadMatrix_maxRowWeight_le eV eB _).trans
      (maxRowWeight_projectiveNormMatrix_le p hs)
  have hcol_le : Cslib.maxColWeight (splitMatrix f) ≤ p ^ s - 1 :=
    hsplit ▸ (zeroPadMatrix_maxColWeight_le eV eB _).trans
      (maxColWeight_projectiveNormMatrix_le p hs)
  have hfree : ∀ (I J : Finset (BitString m)), #I = s + 1 → #J = s.factorial + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, splitMatrix f u v = true) :=
    hsplit ▸ zeroPadMatrix_bipartiteFree eV eB (projectiveNormMatrix p s) (Nat.succ_pos s)
      (Nat.succ_pos s.factorial) (not_exists_allTrue_submatrix_projectiveNormMatrix p hs)
  have hps_pos : 0 < p ^ s - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hs hp_prime.one_lt)
  have hmax_deg : max (s * Cslib.maxRowWeight (splitMatrix f))
      (s.factorial * Cslib.maxColWeight (splitMatrix f)) ≤
      s.factorial * (p ^ s - 1) :=
    max_deg_bound_of_weights_le (splitMatrix f) s hrow_le hcol_le
  -- Step 3: Deduce the DNF and bounded-middle-fan-in depth-3 lower bounds.
  refine ⟨f, ?_, ?_⟩
  · intro F₂ hF₂
    have heq : splitMatrix (AltFormula.eval .or F₂) = splitMatrix f :=
      Matrix.ext fun u v => hF₂ (Fin.append u v)
    have hbc : Cslib.bicliqueCoverNumber (splitMatrix f) ≤ F₂.length :=
      heq ▸ bicliqueCoverNumber_le_altFormula_two_length F₂
    have hlb := Cslib.boolMatrixWeight_le_bicliqueCoverNumber_mul_max_deg (splitMatrix f) hfree
    rw [hwt] at hlb
    have hmul : N * (p ^ s - 1) ≤ (s.factorial * F₂.length) * (p ^ s - 1) := by
      calc N * (p ^ s - 1)
          ≤ Cslib.bicliqueCoverNumber (splitMatrix f) * (s.factorial * (p ^ s - 1)) :=
            hlb.trans (Nat.mul_le_mul_left _ hmax_deg)
        _ ≤ F₂.length * (s.factorial * (p ^ s - 1)) := Nat.mul_le_mul_right _ hbc
        _ = (s.factorial * F₂.length) * (p ^ s - 1) := by ring
    exact hN_ge.trans (Nat.le_of_mul_le_mul_right hmul hps_pos)
  · intro d F₃ hmid hF₃
    have heq : splitMatrix (AltFormula.eval .or F₃) = splitMatrix f :=
      Matrix.ext fun u v => hF₃ (Fin.append u v)
    have hlb := boolMatrixWeight_le_altFormula_three_of_bipartiteFree F₃ hmid (heq ▸ hfree)
    rw [heq, hwt] at hlb
    have hmin_le : min
        (3 ^ d * max (s * Cslib.maxRowWeight (splitMatrix f))
                     (s.factorial * Cslib.maxColWeight (splitMatrix f)))
        (2 ^ d * (s * 2 ^ m + s.factorial * 2 ^ m)) ≤
        3 ^ d * (s.factorial * (p ^ s - 1)) :=
      (min_le_left _ _).trans (Nat.mul_le_mul_left _ hmax_deg)
    have hmul : N * (p ^ s - 1) ≤ (F₃.length * (3 ^ d * s.factorial)) * (p ^ s - 1) := by
      calc N * (p ^ s - 1)
          ≤ F₃.length * (3 ^ d * (s.factorial * (p ^ s - 1))) :=
            hlb.trans (Nat.mul_le_mul_left _ hmin_le)
        _ = (F₃.length * (3 ^ d * s.factorial)) * (p ^ s - 1) := by ring
    exact hN_ge.trans (Nat.le_of_mul_le_mul_right hmul hps_pos)

end NormGraphLowerBounds

/-! ### Section 3: Star-cover reductions to `SIZE-DEPTH(O(n), O(log n))` `B₂` & depth-3 `P` -/

section StarCoverCircuitReductions

private theorem one_add_length_le_altFormula_size {n : ℕ} (g : AltFormula n 2) :
    1 + g.length ≤ AltFormula.size g := by
  have hsum : g.length ≤ (g.map AltFormula.size).sum := by
    induction g with
    | nil => simp
    | cons c cs ih =>
      have hc1 : 1 ≤ AltFormula.size c := by
        simp only [AltFormula.size]
        omega
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  change 1 + g.length ≤ 1 + (g.map AltFormula.size).sum
  omega

/-- Every unrestricted depth-3 `OR ∘ AND ∘ OR` formula `F : AltFormula (m₁ + m₂) 3` satisfies
`bipartiteStarCoverCost (splitMatrix (AltFormula.eval .or F)) + 1 ≤ AltFormula.size F`. -/
theorem bipartiteStarCoverCost_add_one_le_altFormula_three_size {m₁ m₂ : ℕ}
    (F : AltFormula (m₁ + m₂) 3) :
    Cslib.bipartiteStarCoverCost (splitMatrix (AltFormula.eval .or F)) + 1 ≤
      AltFormula.size F := by
  let terms : List (List (Cslib.CoBicliqueClause (BitString m₁) (BitString m₂))) :=
    F.map (List.map altClauseToCoBiclique)
  have hsum_list : ∀ l : List (AltFormula (m₁ + m₂) 2),
      ((l.map (List.map altClauseToCoBiclique)).map fun t => 1 + t.length).sum ≤
        (l.map AltFormula.size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_map]
      exact Nat.add_le_add (one_add_length_le_altFormula_size g) ih
  have hcov : Cslib.IsBipartiteStarCover (splitMatrix (AltFormula.eval .or F)) terms := by
    intro u v
    change (F.any fun g => g.all fun c => AltFormula.eval .or c (Fin.append u v)) = true ↔ _
    simp only [List.any_eq_true, List.all_eq_true, terms, List.mem_map]
    constructor
    · rintro ⟨g, hgF, hgev⟩
      refine ⟨g.map altClauseToCoBiclique, ⟨g, hgF, rfl⟩, fun cl hcl => ?_⟩
      obtain ⟨c, hcg, rfl⟩ := List.mem_map.mp hcl
      exact (eval_altClauseToCoBiclique_iff c u v).mp (hgev c hcg)
    · rintro ⟨_, ⟨g, hgF, rfl⟩, hall⟩
      refine ⟨g, hgF, fun c hcg => ?_⟩
      exact (eval_altClauseToCoBiclique_iff c u v).mpr
        (hall (altClauseToCoBiclique c) (List.mem_map_of_mem hcg))
  have hle := (Cslib.bipartiteStarCoverCost_le_of_isBipartiteStarCover hcov).trans (hsum_list F)
  change Cslib.bipartiteStarCoverCost _ + 1 ≤ 1 + (F.map AltFormula.size).sum
  omega

/-- Conditional step reducing simultaneous `O(n)`-size, `O(log n)`-depth (`SIZE-DEPTH(O(n),
O(log n))`) `B₂` lower bounds to pure bipartite star-cover lower bounds `bipartiteStarCoverCost`
via Valiant's depth reduction [Valiant1977]. -/
theorem not_linear_size_log_depth_b2_of_starCoverCost_lb
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool)
    (hlb : ∀ K : ℕ, ∃ᶠ m : ℕ in Filter.atTop,
      2 ^ (K * (2 * m) / (Nat.log 2 (Nat.log 2 (2 * m + 2) + 2) + 1)) <
        Cslib.bipartiteStarCoverCost (G m)) :
    ¬ ∃ (c_s c_d : ℕ), ∀ n, ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.Computes fullInterpretation (single ((languageOfBipartiteFamily G).slice n)) ∧
      C.size ≤ c_s * (n + 1) ∧ C.depth ≤ c_d * (Nat.log 2 (n + 1) + 1) := by
  rintro ⟨c_s, c_d, hC⟩
  have hσ : ∀ op : (fullSignature 2 Bool).Op, (fullSignature 2 Bool).Arity op ≤ 2 :=
    fun op => by cases op <;> simp [fullSignature]
  obtain ⟨K, hEv⟩ := valiant_depth_reduction_linear_log hσ (languageOfBipartiteFamily G) hC
    (ε := (1 / 2 : ℝ)) (by norm_num)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N₀, hN₀⟩ := hEv
  obtain ⟨m, hm_gt, hm_ge⟩ := ((hlb K).and_eventually (Filter.eventually_ge_atTop N₀)).exists
  obtain ⟨F, -, hFsz, hFev⟩ := hN₀ (2 * m) (by omega)
  let ρ : Fin (2 * m) → Logic.PL.Literal (Fin (m + m)) :=
    fun k => (Fin.cast (Nat.two_mul m) k, true)
  let F' : AltFormula (m + m) 3 := AltFormula.mapInputs ρ F
  have hsplit : splitMatrix (AltFormula.eval .or F') = G m := by
    ext u v
    simp only [splitMatrix, Matrix.of_apply, F', AltFormula.eval_mapInputs]
    simp only [ρ, Logic.PL.Literal.eval, beq_true]
    rw [hFev]
    exact slice_two_mul_languageOfBipartiteFamily G m u v
  have hsc_le : Cslib.bipartiteStarCoverCost (G m) + 1 ≤ AltFormula.size F := by
    rw [← hsplit, ← AltFormula.size_mapInputs ρ F]
    exact bipartiteStarCoverCost_add_one_le_altFormula_three_size F'
  omega

/-- Conditional step reducing `DepthThreeStronglyExpForP` [Valiant1977], [PaturiSaksZane2000] to
strongly exponential bipartite star-cover lower bounds `2 ^ (c * m) < bipartiteStarCoverCost (G m)`
for a bipartite family with `languageOfBipartiteFamily G ∈ P` [Jukna2006]. -/
theorem depthThreeStronglyExpForP_of_starCoverCost_exp_lb
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool) {c : ℝ} {M₀ : ℕ} (hc : 0 < c)
    (hP : (languageOfBipartiteFamily G : Set (List Bool)) ∈
      Cslib.Complexity.P Turing.MultiTapeTM.encBits)
    (hlb : ∀ m ≥ M₀, (2 : ℝ) ^ (c * (m : ℝ)) < (Cslib.bipartiteStarCoverCost (G m) : ℝ)) :
    DepthThreeStronglyExpForP := by
  -- Step 1: Build the self-dualized language `L_sd ∈ P` by XOR-ing a leading selector bit.
  obtain ⟨fG, hfG_poly, hfG_iff⟩ := hP
  let L_sd : Language Bool := {w : List Bool | (w.headD false != fG (w.drop 1)) = true}
  have hL_P : (L_sd : Set (List Bool)) ∈ Cslib.Complexity.P encBits := by
    refine ⟨fun w => w.headD false != fG (w.drop 1), ?_, fun _ => Iff.rfl⟩
    have hdrop : ComputableInPolyTime (fun w : List Bool => w.drop 1) encBits encBits :=
      ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const 1)
    have hhead : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
      ComputableInPolyTime.headD false
    have hfG_drop : ComputableInPolyTime (fun w : List Bool => fG (w.drop 1)) encBits encBool :=
      hfG_poly.comp hdrop
    fun_prop
  -- Step 2: Convert any depth-3 circuit for `L_sd` at length `n ≥ N` into a star cover of `G m`.
  let N : ℕ := max (2 * M₀ + 7) (⌈(48 : ℝ) / c⌉₊ + 7)
  refine ⟨L_sd, c / 8, N, by positivity, hL_P, fun n hn C hComp hDepth => ?_⟩
  have hn7 : 7 ≤ n := (Nat.le_add_left 7 _).trans ((le_max_left _ _).trans hn)
  let m := (n - 1) / 2
  have hm_M0 : M₀ ≤ m := by
    have : 2 * M₀ + 7 ≤ n := (le_max_left _ _).trans hn
    omega
  let isLeftCoord (idx : Fin n) : Bool := decide (0 < idx.val ∧ idx.val - 1 < m)
  have hsplit : ∀ sel, IsSplitInput (selfDualInp (n := n) sel) isLeftCoord := fun sel =>
    { left_indep := fun i u v₁ v₂ hl => by
        simp only [isLeftCoord, decide_eq_true_eq] at hl
        have h0 : i.val ≠ 0 := by omega
        have h1 : i.val - 1 < (n - 1) / 2 := hl.2
        simp only [selfDualInp, h0, ↓reduceIte, h1, ↓reduceDIte]
      right_indep := fun i u₁ u₂ v hr => by
        simp only [isLeftCoord, decide_eq_false_iff_not, not_and] at hr
        by_cases h0 : i.val = 0
        · simp only [selfDualInp, h0, ↓reduceIte]
        · have hnot1 : ¬ (i.val - 1 < (n - 1) / 2) := hr (Nat.pos_of_ne_zero h0)
          simp only [selfDualInp, h0, ↓reduceIte, hnot1, ↓reduceDIte] }
  have hC_eval : ∀ sel u v,
      C.eval Unbounded.interpretation (selfDualInp (n := n) sel u v) 0 = (sel != G m u v) :=
    fun sel u v =>
      (congrFun (hComp (selfDualInp (n := n) sel u v)) 0).trans
        (selfDualInp_slice_eq G hfG_iff (by omega) sel u v)
  have hsc_sq : Cslib.bipartiteStarCoverCost (G m) ≤ (C.size + 2) ^ 2 :=
    starCoverCost_le_sq_of_depthThree_selfDual (G m) (selfDualInp (n := n)) isLeftCoord
      hsplit C hDepth hC_eval
  exact starCoverCost_exp_to_circuitSize_gt hc (by omega)
    ((Nat.le_add_right _ 7).trans ((le_max_right _ _).trans hn))
    ((hlb m hm_M0).trans_le (by exact_mod_cast hsc_sq))

end StarCoverCircuitReductions

/-! ### Section 4: Characteristic-free Pudlák–Rödl projective-dimension bridge -/

section ProjectiveDimLowerBounds

/-- **Characteristic-free Pudlák–Rödl projective-dimension bound** [PudlakRodl1992]: over every
division ring `K`, every deterministic branching program
`bp : BranchingProgram (Fin (m₁ + m₂)) Bool` satisfies
`bipartiteProjDim K (splitMatrix bp.eval) ≤ bp.size + 1`. -/
theorem bipartiteProjDim_le_branchingProgram_size_add_one (K : Type*) [DivisionRing K] {m₁ m₂ : ℕ}
    (bp : Cslib.BranchingPrograms.BranchingProgram (Fin (m₁ + m₂)) Bool) :
    Cslib.bipartiteProjDim K (splitMatrix bp.eval) ≤ bp.size + 1 := by
  refine Cslib.bipartiteProjDim_le_of_isBipartiteProjRep
    (L := bpLeftSubmodule K bp) (R := bpRightSubmodule K bp) fun u v => ?_
  simp only [splitMatrix, Matrix.of_apply, BranchingProgram.eval]
  constructor
  · intro hev hbot
    let ψ : Fin (bp.size + 1) → K :=
      Fin.lastCases (1 : K) fun q => if bp.nodes.eval (Fin.append u v) q then (1 : K) else 0
    have hψ_mem : ψ ∈ bpLeftSubmodule K bp u ⊓ bpRightSubmodule K bp v :=
      (mem_inf_bpSubmodules_iff_eval K bp u v ψ).mpr ⟨fun q => by simp [ψ], by simp [ψ, hev]⟩
    have hψ0 : ψ = 0 := (Submodule.mem_bot K).mp (hbot ▸ hψ_mem)
    have h10 : (1 : K) = 0 := by simpa [ψ] using congrFun hψ0 (Fin.last bp.size)
    exact one_ne_zero h10
  · intro hne
    obtain ⟨ψ, hψ_mem, hψ_ne⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨hall, hstart⟩ := (mem_inf_bpSubmodules_iff_eval K bp u v ψ).mp hψ_mem
    cases hev : bp.nodes.eval (Fin.append u v) bp.start with
    | true => rfl
    | false =>
      have h0_start : ψ bp.start.castSucc = 0 := by
        have h1 := hall bp.start
        simpa only [hev, Bool.false_eq_true, ↓reduceIte] using h1
      have hlast0 : ψ (Fin.last bp.size) = 0 := hstart.symm.trans h0_start
      have hψ_eq0 : ψ = 0 := by
        ext w
        refine Fin.lastCases ?_ (fun q => ?_) w
        · simpa only [Pi.zero_apply] using hlast0
        · simp only [Pi.zero_apply, hall q, hlast0, ite_self]
      exact False.elim (hψ_ne hψ_eq0)

private theorem three_mul_two_pow_log_le_pow {m c d : ℕ} (hm2 : 2 ≤ m)
    (hd : d ≤ c * (Nat.log 2 (2 * m) + 1) + 1) :
    3 * 2 ^ d + 1 ≤ m ^ (3 * c + 3) := by
  have h2log : 2 ^ (Nat.log 2 (2 * m) + 1) ≤ m ^ 3 := by
    have h1 : 2 ^ Nat.log 2 (2 * m) ≤ 2 * m := Nat.pow_log_le_self 2 (by omega)
    have hm2_sq : 4 ≤ m * m := Nat.mul_le_mul hm2 hm2
    calc 2 ^ (Nat.log 2 (2 * m) + 1) = 2 * 2 ^ Nat.log 2 (2 * m) := pow_succ' 2 _
      _ ≤ 4 * m := by omega
      _ ≤ (m * m) * m := Nat.mul_le_mul_right m hm2_sq
      _ = m ^ 3 := by ring
  calc 3 * 2 ^ d + 1
      ≤ 3 * 2 ^ (c * (Nat.log 2 (2 * m) + 1) + 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hd)) 1
    _ = 6 * (2 ^ (Nat.log 2 (2 * m) + 1)) ^ c + 1 := by
        rw [pow_succ, pow_mul']
        ring
    _ ≤ 6 * (m ^ 3) ^ c + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2log c)) 1
    _ = 6 * m ^ (3 * c) + 1 := by rw [← pow_mul]
    _ ≤ m ^ 3 * m ^ (3 * c) := by
        have hm3 : 8 ≤ m ^ 3 :=
          (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hm2 3)
        have hmc_pos : 1 ≤ m ^ (3 * c) := Nat.one_le_pow _ _ (by omega)
        have h6 : 6 * m ^ (3 * c) + 1 ≤ 7 * m ^ (3 * c) := by omega
        exact h6.trans (Nat.mul_le_mul_right _ (by omega))
    _ = m ^ (3 * c + 3) := by rw [← pow_add, add_comm]

/-- Conditional step transferring superpolynomial `bipartiteProjDim K (G m)` over any division ring
`K` to non-membership of `languageOfBipartiteFamily G` in nonuniform `NC 1`, `TC0`, and `ACC0`
[PudlakRodl1992]. -/
theorem notMem_NC_one_of_bipartiteProjDim (K : Type*) [DivisionRing K]
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool)
    (hlb : ∀ k : ℕ, ∃ᶠ m : ℕ in Filter.atTop, m ^ k < Cslib.bipartiteProjDim K (G m)) :
    languageOfBipartiteFamily G ∉ NC 1 ∧
    languageOfBipartiteFamily G ∉ TC0 ∧
    languageOfBipartiteFamily G ∉ ACC0 := by
  have hnot_NC1 : languageOfBipartiteFamily G ∉ NC 1 := by
    intro hmem
    obtain ⟨c, s, -, hC⟩ := PolylogDepth.mem_iff.1 hmem
    let k_exp : ℕ := 3 * c + 3
    obtain ⟨m, hgt, hm4⟩ := ((hlb k_exp).and_eventually (Filter.eventually_ge_atTop 4)).exists
    obtain ⟨C, hComp, hCd, -⟩ := hC (2 * m)
    rw [pow_one] at hCd
    -- Step 1: Unfold the `NC 1` circuit into a logarithmic-depth NNF formula and branching program.
    let F₁ : Formula Boolean.signature (m + m) :=
      (C.toFormula 0).rename (Fin.cast (Nat.two_mul m))
    let F₀ : Formula Boolean.signature (m + m) := F₁.nnf false
    have hF₀_nnf : F₀.IsNNF := F₁.isNNF_nnf false
    have hF₀_depth : F₀.depth ≤ c * (Nat.log 2 (2 * m) + 1) + 1 := by
      calc F₀.depth
          ≤ F₁.depthWith binaryCost + 1 := F₁.depth_nnf_le false
        _ = (C.toFormula 0).depthWith binaryCost + 1 := by rw [Formula.depthWith_rename]
        _ ≤ (C.toFormula 0).depth + 1 :=
          Nat.add_le_add_right ((C.toFormula 0).depthWith_le_depth binaryCost_le_one) 1
        _ ≤ C.depth + 1 := Nat.add_le_add_right (C.depth_toFormula_le 0) 1
        _ ≤ c * (Nat.log 2 (2 * m) + 1) + 1 := Nat.add_le_add_right hCd 1
    obtain ⟨bp, hbp_ev, hbp_sz⟩ := exists_bp_of_isNNF F₀ hF₀_nnf
    -- Step 2: Apply the Pudlák–Rödl projective-dimension bound and contradict `m ^ k_exp < pd_K`.
    have hsplit_eq : splitMatrix bp.eval = G m := by
      ext u v
      simp only [splitMatrix, Matrix.of_apply, hbp_ev, F₀, F₁, Formula.eval_nnf,
        Formula.eval_rename, Bool.bne_false, Function.comp_def, Circuit.eval_toFormula]
      have hc0 := congrFun (hComp (fun k => (Fin.append u v) (Fin.cast (Nat.two_mul m) k))) 0
      rw [hc0, single_apply]
      exact slice_two_mul_languageOfBipartiteFamily G m u v
    have hpd_le : Cslib.bipartiteProjDim K (G m) ≤ bp.size + 1 :=
      hsplit_eq ▸ bipartiteProjDim_le_branchingProgram_size_add_one K bp
    have hfinal : Cslib.bipartiteProjDim K (G m) ≤ m ^ k_exp :=
      hpd_le.trans
        ((Nat.add_le_add_right hbp_sz 1).trans (three_mul_two_pow_log_le_pow (by omega) hF₀_depth))
    omega
  exact ⟨hnot_NC1, fun h => hnot_NC1 (TC0_subset_NC_one h),
    fun h => hnot_NC1 (ACC0_subset_NC_one h)⟩

end ProjectiveDimLowerBounds

end Cslib.Circuits.Boolean
