/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PolynomialColumn
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.PlaceBranch
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.CurveValuation
import CslibFrontier.Foundations.RingTheory.LaurentSeries.JacobianPoleBound
import CslibFrontier.Foundations.RingTheory.LaurentSeries.ResidueDegree
import CslibFrontier.Foundations.RingTheory.MvPolynomial.JacobianFiberDegree

/-!
# A bounded binary column from a curve place

The equations of a curve and a finite-residue place above time zero produce a
single distinguished binary column for all signed word wirings. The degree bound
on the equations controls the Frobenius power independently of the chosen place.
This combines the geometric input of Section 17 with the counts of Sections 18–19
of [OpenAI2026HamiltonianPermanent].
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open CartierRow MvPolynomial IsLocalRing Turing.MultiTapeTM.Universal.Signed
open scoped LaurentSeries

variable {Q β : Type*} [Fintype Q] {n s h b : ℕ}
variable {k K O : Type*} [Field k] [Field K] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] [Algebra k K] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra O K] [IsFractionRing O K]

/-- A nonsingular system of bounded degree and a place with the target residues imply
a signed-count disagreement for every word wiring with one common advice column. -/
theorem exists_binary_column_of_place (B : Module.Basis β (ZMod p) k)
    (eParam : Param (n * 2) s n ≃ Fin h) (basisIndex : β ≃ Fin b)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d)
    (t : O) (ht : t ≠ 0) (ht₀ : residue O t = 0) (x : Param (n * 2) s n → K)
    (hgen : IntermediateField.adjoin k (Set.range (Option.elim' (algebraMap O K t) x)) = ⊤)
    (hz : ∀ i, aeval (Option.elim' (algebraMap O K t) x) (g i) = 0)
    (hJ : aeval (Option.elim' (algebraMap O K t) x)
      (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0)
    (hval : ∀ v : Fin n → Bool, ∃ a : O,
      algebraMap O K a = spec x (coord (n * 2) s n (parseExponent v)) ∧
      residue O a = (universalCount (List.ofFn v) : ResidueField O)) :
    let S := ∑ i, (g i).totalDegree
    let G := polynomialAmbient (∏ i, g i)
    let L := Fintype.card Q * (2 * n - 1)
    let Hmax := 4 * (L + S + 2)
    let J := Index (Param (n * 2) s n) β Hmax
    let w := Nat.clog 2 (max (2 * Hmax + 1) b)
    ∃ u : ℕ, p ^ u ≤ Nat.card k * max 1 ((d + 1) ^ (h + 1) * ((h + 2) * Hmax + S)) ∧
      ∃ (H₀ : J) (hH : 2 * Hmax < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w),
        ∀ {A : J → Type*} [∀ i, Fintype (A i)]
          (word : (i : J) → A i → Q → Fin n → Bool), ∃ H : J,
          (signedContraction (word H) : ZMod p) ≠
            (Nat.card (BinaryProcessorColumn eParam basisIndex w hH hb hL word
              (fun m => MatrixEntryChoices B u S Hmax G (ambientExponent m)) H₀ H) : ZMod p) := by
  let := charP_of_injective_algebraMap (algebraMap k K).injective p
  let := (algebraMap O K).charP (IsFractionRing.injective O K) p
  let z := Option.elim' (algebraMap O K t) x
  have hproj := projection_degree_le_of_jacobian z g hd hz
    (fun he => hJ (((aeval z).map_det _).trans he)) hgen
  let : Module.Finite (IntermediateField.adjoin k {algebraMap O K t}) K := hproj.1
  obtain ⟨ι, hι⟩ := IsIntegrallyClosed.exists_finiteField_lift (k := k) (R := O) (K := K)
  let := ι.toAlgebra
  let : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq' hι.symm
  let := (AlgHom.finrank_le_parameterDegree (K := K)
    (IsScalarTower.toAlgHom k O (ResidueField O)) residue_surjective t ht₀).1
  let := Module.finite_of_finite k (M := ResidueField O)
  let κ := ResidueField O
  let : CharP κ p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (residue O), CharP.cast_eq_zero O p, map_zero])
  let := ZMod.algebra κ p
  obtain ⟨φ, e, hc, hv, ht', hs, hl, hr⟩ :=
    BranchEvaluation.exists_branch_of_place p t ht ht₀ x hgen
  have he (P : MvPolynomial (Option (Param (n * 2) s n)) k) :
      eval₂Hom e.constants e.values P = φ (aeval z P) := by
    rw [hc, hv]; exact (map_eval₂Hom _ _ _ _).symm
  have heq (i) : eval₂Hom e.constants e.values (g i) = 0 := (he _).trans (by rw [hz, map_zero])
  have hdet : eval₂Hom e.constants e.values
      (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0 :=
    he _ ▸ (map_ne_zero _).mpr hJ
  have hj : e.jacobian (polynomialAmbient ∘ g) ≠ 0 := (e.jacobian_polynomialAmbient g).symm ▸ hdet
  have hcard : Fintype.card (Param (n * 2) s n) = h := by simpa using Fintype.card_congr eParam
  have hHilb (N : ℕ) : e.hilbertFunction N ≤ (d + 1) ^ (h + 1) * N +
      (d + 1) ^ (h + 1) * (h + 1) := by
    simpa only [hcard, ← Nat.mul_add, Nat.add_assoc] using e.hilbertFunction_le_of_jacobian g hd
      (fun i => (e.evaluate_polynomialAmbient _).trans (heq i)) hj N
  have hco : e.coordinates = φ ∘ x := funext fun j => congrFun hv (some j)
  have hboundary (v : Fin n → Bool) : (1 : WithTop ℤ) ≤
      (φ (spec x (coord (n * 2) s n (parseExponent v))) -
        HahnSeries.C (universalCount (List.ofFn v) : κ)).orderTop := by
    obtain ⟨a, ha, hb⟩ := hval v
    have hh := hr a
    rw [ha, hb] at hh
    exact hh
  obtain ⟨u, hbnd, H₀, hH, hb, hL, _, hw⟩ := exists_binary_column_of_polynomial_branch
    (Q := Q) B eParam basisIndex g e heq hdet hHilb ht' hs hl (fun v => by
      simpa only [spec, map_eval₂Hom, (φ.comp (Int.castRingHom K)).eq_intCast', hco,
        Function.comp_def] using hboundary v)
  exact ⟨u, hbnd, H₀, hH, hb, hL, hw⟩


/-- The curve equations and the boundary point on their time-and-output image suffice
to choose one bounded power and distinguished column defeating all signed word wirings. -/
theorem exists_binary_column_of_curve_center (B : Module.Basis β (ZMod p) k)
    (eParam : Param (n * 2) s n ≃ Fin h) (basisIndex : β ≃ Fin b)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d)
    (t : K) (ht : t ≠ 0) (x : Param (n * 2) s n → K)
    (hgen : IntermediateField.adjoin k (Set.range (Option.elim' (t) x)) = ⊤)
    (hz : ∀ i, aeval (Option.elim' (t) x) (g i) = 0)
    (hJ : aeval (Option.elim' (t) x)
      (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0)
    (hcenter : ∀ P : MvPolynomial (Option (Fin n → Bool)) k,
      aeval (Option.elim' t (fun v => spec x (coord (n * 2) s n (parseExponent v)))) P = 0 →
        eval (Option.elim' 0 (fun v => (universalCount (List.ofFn v) : k))) P = 0) :
    let S := ∑ i, (g i).totalDegree
    let G := polynomialAmbient (∏ i, g i)
    let L := Fintype.card Q * (2 * n - 1)
    let Hmax := 4 * (L + S + 2)
    let J := Index (Param (n * 2) s n) β Hmax
    let w := Nat.clog 2 (max (2 * Hmax + 1) b)
    ∃ u : ℕ, p ^ u ≤ Nat.card k * max 1 ((d + 1) ^ (h + 1) * ((h + 2) * Hmax + S)) ∧
      ∃ (H₀ : J) (hH : 2 * Hmax < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w),
        ∀ {A : J → Type*} [∀ i, Fintype (A i)]
          (word : (i : J) → A i → Q → Fin n → Bool), ∃ H : J,
          (signedContraction (word H) : ZMod p) ≠
            (Nat.card (BinaryProcessorColumn eParam basisIndex w hH hb hL word
              (fun m => MatrixEntryChoices B u S Hmax G (ambientExponent m)) H₀ H) : ZMod p) := by
  let y := Option.elim' t (fun v => spec x (coord (n * 2) s n (parseExponent v)))
  let b₀ := Option.elim' (0 : k) (fun v : Fin n → Bool => (universalCount (List.ofFn v) : k))
  let z := Option.elim' t x
  have hproj := projection_degree_le_of_jacobian z g hd hz
    (fun he => hJ (((aeval z).map_det _).trans he)) hgen
  let : Module.Finite (IntermediateField.adjoin k {y none}) K := hproj.1
  obtain ⟨V, σ, hV, _, hv⟩ :=
    ValuationSubring.exists_discrete_at_coordinate_values y b₀ none
      (by simpa only [b₀, y, Option.elim'_none, map_zero] using ht) hcenter
  obtain ⟨τ, hτ, hτ₀⟩ := hv none
  change (τ : K) = t at hτ
  change residue V τ = residue V (σ 0) at hτ₀
  rw [map_zero, map_zero] at hτ₀
  have hnτ : τ ≠ 0 := fun h => ht (hτ.symm.trans (congrArg Subtype.val h))
  have eq : algebraMap V K τ = t := hτ
  apply exists_binary_column_of_place (Q := Q) B eParam basisIndex g hd τ hnτ hτ₀ x
  · simpa only [eq] using hgen
  · simpa only [eq] using hz
  · simpa only [eq] using hJ
  · intro v
    obtain ⟨a, ha, hr⟩ := hv (some v)
    exact ⟨a, ha, hr.trans (map_intCast ((residue V).comp σ) _)⟩

end Cslib.Circuits.Arithmetic.ParseTable
