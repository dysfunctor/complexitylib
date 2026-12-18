/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter.Semantics
public import CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter.DeclaredCertificate
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Native sparse `k`-CNF leaf model counter and occurring-support normalization

Implements the deterministic sparse `k`-CNF model-counting algorithm of Section 6.3 (equation
(6.4), printed p. 43) of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] on
native multi-tape Turing machines, parameterized over a sparse `𝔽₂` polynomial-system counter.
This umbrella module re-exports the two submodules and completes the right-shift occurring-support
normalization layer:

* `CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter.Semantics`: guards
  (`hasEmptyClause`, `entersSparseFastPath`), compiled-system invariant (`IsCompiledSparseSystem`),
  core counters (`compiledRowCounter`, `sparseCNFFastPath`, `sparseCNFDeclaredCounter`,
  `sparseCNFLeafCounter`), and exactness of `sparseCNFDeclaredCounter`.
* `CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter.DeclaredCertificate`: runtime
  envelope (`sparseCNFTimeBound`), contract (`ValidPolyTimeBound`), and native resource certificate
  (`sparseCNFDeclaredCertificate`) with global polynomial workspace and split time bounds.

## Main definitions

* `Cslib.Complexity.SparseCNFLeafCounter.normalizeDeclaredLeafCertificate`: native resource
  certificate for `Cslib.Logic.PL.CNF.normalizeDeclaredLeaf`.
* `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFLeafCertificate`: native resource certificate
  for `sparseCNFLeafCounter`.

## Main results

* `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFLeafCounter_le_two_pow_numVars`,
  `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFLeafCounter_eq_modelCount`,
  `Cslib.Complexity.SparseCNFLeafCounter.sparseCNFLeafCounter_exhaustive_eq_modelCount`:
  occurring-support output cap and exactness against `CNF.modelCount`.
* `Cslib.Complexity.SparseCNFLeafCounter.polyBounded_normalizeDeclaredLeafCertificate_space`,
  `Cslib.Complexity.SparseCNFLeafCounter.exists_normalizeDeclaredLeafCertificate_bounds`,
  `Cslib.Complexity.SparseCNFLeafCounter.computableInO_normalizeDeclaredLeaf`:
  right-shift normalization workspace and additive polynomial-time bounds.
* `Cslib.Complexity.SparseCNFLeafCounter.polyBounded_sparseCNFLeafCertificate_space`,
  `Cslib.Complexity.SparseCNFLeafCounter.exists_sparseCNFLeafCertificate_bounds`,
  `Cslib.Complexity.SparseCNFLeafCounter.computableInO_sparseCNFLeafCounter`:
  end-to-end workspace and split-time bounds for `sparseCNFLeafCounter`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.3, eq. (6.4), p. 43.
-/

public section

namespace Cslib.Complexity.SparseCNFLeafCounter

open Finset Cslib.BitString Cslib.GenericRAM Cslib.GenericRAM.ExhaustiveCountFallback
open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.CNF.GreedyContext
open Cslib.Complexity.InitialTestsSearch Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Normalized Leaf Provider Semantics -/

/-- **Unconditional leaf-accumulator bound**: `sparseCNFLeafCounter` never exceeds `2 ^ ψ.numVars`
on any input `(p, ψ)`, regardless of `polyCounter`. -/
theorem sparseCNFLeafCounter_le_two_pow_numVars {P : Type*} (NOf BOf : P → ℕ) (k N₀ : ℕ)
    (polyCounter : ℕ × List (List (List ℕ)) → ℕ) (x : P × CNF ℕ) :
    sparseCNFLeafCounter NOf BOf k N₀ polyCounter x ≤ 2 ^ x.2.numVars := by
  rcases x with ⟨p, ψ⟩
  by_cases hv : validDeclaredInput k (NOf p) ψ = true
  · exact normalizeDeclaredLeaf_le_two_pow_numVars (validDeclaredInput_eq_true_iff.mp hv).2
      (sparseCNFDeclaredCounter_le_two_pow NOf BOf k N₀ polyCounter (p, ψ))
  · simp only [Bool.not_eq_true] at hv
    simp only [sparseCNFLeafCounter, normalizeDeclaredLeaf, sparseCNFDeclaredCounter, hv,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftRight, Nat.zero_le]

/-- **Exactness of `sparseCNFLeafCounter`**: returns `ψ.modelCount` on every valid width-`≤ k`
sparse leaf `ψ` with variables in `Finset.range (NOf p)`. -/
theorem sparseCNFLeafCounter_eq_modelCount {P : Type*} {NOf BOf : P → ℕ} {k N₀ : ℕ}
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ} {p : P} {ψ : CNF ℕ}
    (hw : ∀ c ∈ ψ, c.length ≤ k) (hsub : ψ.vars.toFinset ⊆ Finset.range (NOf p))
    (hdom : ψ.length ≤ BOf p * NOf p ∨ ψ = [] ∨ [] ∈ ψ ∨ NOf p < N₀)
    (hpoly : N₀ ≤ NOf p → ∀ sys : List (List (List ℕ)),
      IsCompiledSparseSystem k (NOf p) (6 * NOf p)
        (initialRowWeightBound (BOf p) ψ.length * 2 ^ k) sys →
      polyCounter (NOf p, sys) =
        commonZeroCount (Finset.univ : Finset (Fin sys.length))
          (fun i : Fin sys.length => equationToFinset (NOf p) sys[i])) :
    sparseCNFLeafCounter NOf BOf k N₀ polyCounter (p, ψ) = ψ.modelCount :=
  normalizeDeclaredLeaf_eq_modelCount hsub
    (sparseCNFDeclaredCounter_eq_modelCountOn hw hsub hdom hpoly)

/-- Instantiation of `sparseCNFLeafCounter` with `countSystemExhaustive` computes `ψ.modelCount`. -/
theorem sparseCNFLeafCounter_exhaustive_eq_modelCount {P : Type*} {NOf BOf : P → ℕ} {k N₀ : ℕ}
    {p : P} {ψ : CNF ℕ}
    (hw : ∀ c ∈ ψ, c.length ≤ k) (hsub : ψ.vars.toFinset ⊆ Finset.range (NOf p))
    (hdom : ψ.length ≤ BOf p * NOf p ∨ ψ = [] ∨ [] ∈ ψ ∨ NOf p < N₀) :
    sparseCNFLeafCounter NOf BOf k N₀ countSystemExhaustive (p, ψ) = ψ.modelCount :=
  normalizeDeclaredLeaf_eq_modelCount hsub
    (sparseCNFDeclaredCounter_exhaustive_eq_modelCountOn hw hsub hdom)

/-! ### 2. Right-Shift Normalization and Leaf Counter Certificates -/

variable {P : Type} {encP : P ↪ List Bool} {NOf BOf : P → ℕ}

private def shiftAmount (NOf : P → ℕ) (x : P × CNF ℕ) : ℕ := NOf x.1 - x.2.distinctVars.length

private theorem computableInPolyTime_shiftAmount
    (hNOf : ComputableInPolyTime NOf encP encUnary) :
    ComputableInPolyTime (shiftAmount NOf) (encProd encP encCNF) encNat := by
  have hN := ComputableInPolyTime.unary_to_binary.comp'
    (hNOf.comp' (ComputableInPolyTime.fst encP encCNF))
  have hnv := ComputableInPolyTime.unary_to_binary.comp'
    (SAT.computableInPolyTime_numVars.comp' (ComputableInPolyTime.snd encP encCNF))
  refine (ComputableInPolyTime.binary_sub' hN hnv).of_enc_eq fun x => congrArg encNat ?_
  rw [shiftAmount, CNF.length_distinctVars]

/-- **Native resource certificate for `normalizeDeclaredLeaf NOf h`**, composing `cLeaf` with
`ComputableInPolyTime.binary_shiftRight` on `NOf x.1 - x.2.distinctVars.length`. -/
noncomputable def normalizeDeclaredLeafCertificate
    (hNOf : ComputableInPolyTime NOf encP encUnary) {h : P × CNF ℕ → ℕ}
    (cLeaf : NativeCertificate h (encProd encP encCNF) encNat) :
    NativeCertificate (normalizeDeclaredLeaf NOf h) (encProd encP encCNF) encNat :=
  ((NativeCertificate.ofPolyTime ComputableInPolyTime.binary_shiftRight).comp
    (cLeaf.prod (NativeCertificate.ofPolyTime (computableInPolyTime_shiftAmount hNOf)))).congr
    fun _ => rfl

/-- Polynomial workspace preservation for `normalizeDeclaredLeafCertificate`. -/
theorem polyBounded_normalizeDeclaredLeafCertificate_space
    (hNOf : ComputableInPolyTime NOf encP encUnary) {h : P × CNF ℕ → ℕ}
    (cLeaf : NativeCertificate h (encProd encP encCNF) encNat)
    (hSpace : PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length) cLeaf.space) :
    PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length)
      (normalizeDeclaredLeafCertificate hNOf cLeaf).space := by
  unfold normalizeDeclaredLeafCertificate
  have hSh := NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_shiftAmount hNOf)
  have hSr := NativeCertificate.ofPolyTime_isPolynomial ComputableInPolyTime.binary_shiftRight
  have hProd : PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length)
      (cLeaf.prod (NativeCertificate.ofPolyTime (computableInPolyTime_shiftAmount hNOf))).space :=
    hSpace.add hSh.2
  exact hProd.add (hSr.2.comp (NativeCertificate.polyBounded_length_of_space hProd))

/-- Explicit certificate-level workspace and additive polynomial-time overhead bounds for
`normalizeDeclaredLeafCertificate`. -/
theorem exists_normalizeDeclaredLeafCertificate_bounds
    (hNOf : ComputableInPolyTime NOf encP encUnary) {h : P × CNF ℕ → ℕ}
    (cLeaf : NativeCertificate h (encProd encP encCNF) encNat)
    (hSpace : PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length) cLeaf.space) :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      (∀ x, (normalizeDeclaredLeafCertificate hNOf cLeaf).space x ≤
        poly (encProd encP encCNF x).length) ∧
      (∀ x, (normalizeDeclaredLeafCertificate hNOf cLeaf).time x ≤
        cLeaf.time x + poly (encProd encP encCNF x).length) := by
  have hNormSpace := polyBounded_normalizeDeclaredLeafCertificate_space hNOf cLeaf hSpace
  have hPairLen : PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length)
      (fun x => (encProd encNat encNat (h x, shiftAmount NOf x)).length) := by
    growth_poly [NativeCertificate.polyBounded_length_of_space (c := cLeaf) hSpace,
      computableInPolyTime_shiftAmount hNOf]
  have hShT := (NativeCertificate.ofPolyTime_isPolynomial (computableInPolyTime_shiftAmount hNOf)).1
  have hSrT := (NativeCertificate.ofPolyTime_isPolynomial
    ComputableInPolyTime.binary_shiftRight).1.comp hPairLen
  obtain ⟨poly, hpoly, _, hB⟩ := exists_mono_poly ((hNormSpace.add hShT).add hSrT)
  refine ⟨poly, hpoly, fun x => by have hx := hB x; omega, fun x => ?_⟩
  have hx := hB x
  change cLeaf.time x +
    (NativeCertificate.ofPolyTime (computableInPolyTime_shiftAmount hNOf)).time x +
    (NativeCertificate.ofPolyTime ComputableInPolyTime.binary_shiftRight).time
      (h x, shiftAmount NOf x) ≤ _; omega

/-- Split `ComputableInOWithOutput` time and polynomial-workspace bound for `normalizeDeclaredLeaf`.
-/
theorem computableInO_normalizeDeclaredLeaf
    (hNOf : ComputableInPolyTime NOf encP encUnary) {h : P × CNF ℕ → ℕ}
    (cLeaf : NativeCertificate h (encProd encP encCNF) encNat)
    (hSpace : PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length) cLeaf.space) :
    ∃ poly : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      ComputableInOWithOutput (normalizeDeclaredLeaf NOf h) (encProd encP encCNF) encNat
        (fun x => cLeaf.time x + poly (encProd encP encCNF x).length)
        (fun x => poly (encProd encP encCNF x).length) := by
  obtain ⟨poly, hpoly, hS, hT⟩ := exists_normalizeDeclaredLeafCertificate_bounds hNOf cLeaf hSpace
  exact ⟨poly, hpoly, (normalizeDeclaredLeafCertificate hNOf cLeaf).computes.mono_le hT hS⟩

/-- **Native resource certificate for `sparseCNFLeafCounter`.** -/
noncomputable def sparseCNFLeafCertificate (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ}
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat) :
    NativeCertificate (sparseCNFLeafCounter NOf BOf k N₀ polyCounter)
      (encProd encP encCNF) encNat :=
  (normalizeDeclaredLeafCertificate hNOf
    (sparseCNFDeclaredCertificate k N₀ hNOf hBOf cPoly)).congr fun _ => rfl

/-- **Polynomial workspace of `sparseCNFLeafCertificate`.** -/
theorem polyBounded_sparseCNFLeafCertificate_space (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ}
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    PolyBounded (fun x : P × CNF ℕ => (encProd encP encCNF x).length)
      (sparseCNFLeafCertificate k N₀ hNOf hBOf cPoly).space := by
  unfold sparseCNFLeafCertificate
  exact polyBounded_normalizeDeclaredLeafCertificate_space hNOf _
    (polyBounded_sparseCNFDeclaredCertificate_space k N₀ hNOf hBOf cPoly hSpace)

/-- **Certificate-level workspace and split-time bounds for `sparseCNFLeafCertificate`.** -/
theorem exists_sparseCNFLeafCertificate_bounds (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ}
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    ∃ poly qInit polySys : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      Cslib.PolynomiallyBounded qInit ∧ Cslib.PolynomiallyBounded polySys ∧
      (∀ x, (sparseCNFLeafCertificate k N₀ hNOf hBOf cPoly).space x ≤
        poly (encProd encP encCNF x).length) ∧
      ∀ R, ValidPolyTimeBound encP NOf BOf k N₀ cPoly polySys R → ∀ x,
        (sparseCNFLeafCertificate k N₀ hNOf hBOf cPoly).time x ≤
          2 * (sparseCNFTimeBound encP NOf BOf k N₀ poly qInit R x + 1) := by
  obtain ⟨pDecl, qInit, polySys, hpDecl, hqInit, hpolySys, _, hDeclT⟩ :=
    exists_sparseCNFDeclaredCertificate_bounds k N₀ hNOf hBOf cPoly hSpace
  obtain ⟨pNorm, hpNorm, hNormS, hNormT⟩ := exists_normalizeDeclaredLeafCertificate_bounds hNOf
    (sparseCNFDeclaredCertificate k N₀ hNOf hBOf cPoly)
    (polyBounded_sparseCNFDeclaredCertificate_space k N₀ hNOf hBOf cPoly hSpace)
  let poly (L : ℕ) : ℕ := pDecl L + pNorm L
  refine ⟨poly, qInit, polySys, hpDecl.add hpNorm, hqInit, hpolySys,
    fun x => by unfold sparseCNFLeafCertificate; exact (hNormS x).trans (Nat.le_add_left _ _),
    fun R hR x => ?_⟩
  have h1 : (sparseCNFLeafCertificate k N₀ hNOf hBOf cPoly).time x ≤
      (sparseCNFDeclaredCertificate k N₀ hNOf hBOf cPoly).time x +
        pNorm (encProd encP encCNF x).length := by
    unfold sparseCNFLeafCertificate; exact hNormT x
  have h2 := hDeclT R hR x
  unfold sparseCNFTimeBound at h2 ⊢; dsimp only at h2 ⊢
  cases hfast : entersSparseFastPath k N₀ (NOf x.1) (BOf x.1) x.2
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; dsimp only [poly]; omega
  · simp only [hfast, ↓reduceIte] at h2 ⊢
    have hmul := Nat.mul_le_mul_left ((3 * NOf x.1 + 1) *
      (candidateTupleCount x.2.length (greedyRowListLength (BOf x.1) x.2.length) + 1))
      (show pDecl (encProd encP encCNF x).length + R x ≤
        poly (encProd encP encCNF x).length + R x by dsimp only [poly]; omega)
    dsimp only [poly] at hmul ⊢; omega

/-- **Split `ComputableInOWithOutput` time and polynomial-workspace bound for
`sparseCNFLeafCounter`.** -/
theorem computableInO_sparseCNFLeafCounter (k N₀ : ℕ)
    (hNOf : ComputableInPolyTime NOf encP encUnary) (hBOf : ComputableInPolyTime BOf encP encUnary)
    {polyCounter : ℕ × List (List (List ℕ)) → ℕ}
    (cPoly : NativeCertificate polyCounter (encProd encUnary encSparseSystem) encNat)
    (hSpace : PolyBounded (fun y => (encProd encUnary encSparseSystem y).length) cPoly.space) :
    ∃ poly qInit polySys : ℕ → ℕ, Cslib.PolynomiallyBounded poly ∧
      Cslib.PolynomiallyBounded qInit ∧ Cslib.PolynomiallyBounded polySys ∧
      ∀ R, ValidPolyTimeBound encP NOf BOf k N₀ cPoly polySys R →
        ComputableInOWithOutput (sparseCNFLeafCounter NOf BOf k N₀ polyCounter)
          (encProd encP encCNF) encNat (sparseCNFTimeBound encP NOf BOf k N₀ poly qInit R)
          (fun x => poly (encProd encP encCNF x).length) := by
  obtain ⟨poly, qInit, polySys, hpoly, hqInit, hpolySys, hS, hT⟩ :=
    exists_sparseCNFLeafCertificate_bounds k N₀ hNOf hBOf cPoly hSpace
  exact ⟨poly, qInit, polySys, hpoly, hqInit, hpolySys, fun R hR =>
    (sparseCNFLeafCertificate k N₀ hNOf hBOf cPoly).computes.mono 2 (hT R hR) fun x =>
      (hS x).trans (by omega)⟩

end Cslib.Complexity.SparseCNFLeafCounter
