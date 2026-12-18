/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.NoncommABP
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ROABPGenerator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Certified quasipolynomial-time matrix hitting-set generator for non-commutative ABPs

This module gives a computable, native multi-tape quasipolynomial-time matrix hitting-set generator
`genNoncommABPHittingSet n d W` producing tuples of `n` matrices of size `(d + 1) × (d + 1)` over
`ℕ` (casting into any field `F` via `tupleToMatrices F n d`) that hit every nonzero polynomial
computed by a homogeneous layered non-commutative algebraic branching program (`NoncommABP`) of
degree `d` and width at most `W` over any field of characteristic zero.

## Construction

1. **Computable superdiagonal lift:** internally maps each `d`-coordinate point `pt : List ℕ`
   to an `n`-tuple of `(d + 1) × (d + 1)` integer matrices whose `x`-th matrix has entry
   `(pt.getD i 0) ^ x` at `(i, i + 1)` and `0` elsewhere. Casting entries into any `[Field F]`
   via `tupleToMatrices` recovers `superdiagPoint (pointToVec F d pt)` verbatim.
2. **Hitting-set transfer (`genNoncommABPHittingSet`):** maps the internal superdiagonal matrix-
   tuple pass over the certified ROABP hitting-set generator `genROABPHittingSet d W (n - 1)` from
   `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ROABPGenerator.lean`. Over any
   `[Field F]`, this reproduces `noncommABPHittingSet F n d W` verbatim
   (`toFinset_map_genNoncommABPHittingSet`); over `[Field F] [CharZero F]`, transferring
   `exists_mem_noncommABPHittingSet_lift_ne_zero` yields
   `exists_mem_genNoncommABPHittingSet_lift_ne_zero`.
3. **Native multi-tape quasipolynomial runtime (`exists_computableInO_genNoncommABPHittingSet`):**
   certifies that mapping the superdiagonal lift over a binary-encoded point list runs in
   polynomial time (`ComputableInPolyTime`) on unary `(n, d)` and `encNatPointList` (since each
   coordinate is raised to unary exponent `x < n`), then composes this polynomial-time post-pass
   with `exists_computableInO_genROABPHittingSet` at `(d, W, n - 1)`. Because raising a
   quasipolynomial bound `(n + d + W + 2) ^ (C₁ * (Nat.clog 2 d + 1))` to any constant polynomial
   degree `D` remains `(n + d + W + 2) ^ (C * (Nat.clog 2 d + 1))`, the composed generator runs in
   native multi-tape `ComputableInOWithOutput` time, workspace, and encoded output length
   `(n + d + W + 2) ^ (C * (Nat.clog 2 d + 1))` (and hence
   `(n * d * W + 2) ^ (2 * C * (Nat.clog 2 d + 1))` for `1 ≤ n, d, W` via
   `additive_quasipoly_le_mul`).

## Comparison with Forbes–Shpilka Corollary 4.7

* **Transfer vs. underlying ROABP generator:** The matrix superdiagonal reduction follows
  [ForbesShpilka2013], §4 (Construction 4.1, Lemmas 4.2–4.5, Theorem 4.6). Corollary 4.7 of
  [ForbesShpilka2013] instantiates Theorem 4.6 with Forbes–Shpilka's own known-order ROABP
  hitting-set generator, whereas `genNoncommABPHittingSet` instantiates Theorem 4.6 with the
  library's AGKS unknown-order ROABP generator `genROABPHittingSet`
  ([AgrawalGurjarKorwarSaxena2015], Theorem 1).
* **Asymptotic order:** Both constructions yield explicit matrix hitting sets of quasipolynomial
  size and native multi-tape generation time `poly(n, d, W)^{O(⌈lg d⌉ + 1)}` (here
  `(n + d + W + 2) ^ (C * (Nat.clog 2 d + 1))`, with a larger constant `C` in the exponent from the
  AGKS prime threshold `2 d² W⁸ + n` and binary bit-length padding).
* **Field and homogeneity assumptions:** [ForbesShpilka2013] works over any sufficiently large
  field (characteristic zero or sufficiently large positive characteristic) and reduces general ABPs
  to homogeneous layered ABPs; this module inherits `[CharZero F]` and homogeneous layered
  `NoncommABP F (Fin n) d` from
  `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/NoncommABP.lean` and
  `CslibFrontier/Computability/Circuit/Arithmetic/HittingSet/ROABP.lean`.

## Main definitions

* `Cslib.Circuits.Arithmetic.encNoncommABPParams`,
  `Cslib.Circuits.Arithmetic.encNatMatrixTupleList`: documented unary parameter-triple and binary
  matrix-tuple-list encodings.
* `Cslib.Circuits.Arithmetic.genNoncommABPHittingSet`: computable quasipolynomial matrix
  hitting-set generator for non-commutative ABPs.
* `Cslib.Circuits.Arithmetic.tupleToMatrices`: casts a generated `List (List (List ℕ))` tuple into
  `Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F`.

## Main results

* `Cslib.Circuits.Arithmetic.length_genNoncommABPHittingSet_le`: explicit quasipolynomial bound on
  the number of emitted matrix tuples.
* `Cslib.Circuits.Arithmetic.toFinset_map_genNoncommABPHittingSet`: exact equality with
  `noncommABPHittingSet F n d W` over any field `F`.
* `Cslib.Circuits.Arithmetic.exists_mem_genNoncommABPHittingSet_lift_ne_zero`: hitting-set
  correctness for nonzero homogeneous layered `NoncommABP F (Fin n) d` over any
  `[Field F] [CharZero F]`.
* `Cslib.Circuits.Arithmetic.exists_computableInO_genNoncommABPHittingSet`: native multi-tape
  quasipolynomial time, workspace, and encoded-output bounds on unary `(n, d, W)`.

## References

* [M. A. Forbes, A. Shpilka, *Quasipolynomial-time identity testing of non-commutative and
  read-once oblivious algebraic branching programs*][ForbesShpilka2013] (arXiv:1209.2408v2), §4,
  Construction 4.1, Lemmas 4.2–4.5, Theorem 4.6 (pp. 22–24), and Corollary 4.7 (p. 25)
  (locator not re-verified against primary PDF)
* [M. Agrawal, R. Gurjar, A. Korwar, N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015], arXiv:1406.7535v1, Theorem 1 (p. 2)
  (locator not re-verified against primary PDF)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Turing.MultiTapeTM

/-! ### Encodings and computable matrix generator definitions -/

/-- Unary encoding of a non-commutative ABP parameter triple `(n, d, W)` as a right-nested
`encProd` of `encUnary` encodings (`n` and `d` framed, `W` unframed). -/
abbrev encNoncommABPParams : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encUnary encUnary)

/-- Binary encoding of a list of `n`-tuples of `(d + 1) × (d + 1)` matrices over `ℕ` as four
nested framed `encList` encodings (tuple list, `n` variable matrices, `d + 1` rows, `d + 1`
columns) with binary-encoded (`encNat`) entries. -/
abbrev encNatMatrixTupleList : List (List (List (List ℕ))) ↪ List Bool :=
  encList (encList (encList (encList encNat)))

/-- Computable `(d + 1) × (d + 1)` integer superdiagonal matrix for variable index `x` and
coordinate list `pt`: entry `(pt.getD i 0) ^ x` at `(i, i + 1)` and `0` elsewhere. -/
private def genSuperdiagMatrix (d : ℕ) (pt : List ℕ) (x : ℕ) : List (List ℕ) :=
  (List.range (d + 1)).map fun i =>
    (List.range (d + 1)).map fun j =>
      if j = i + 1 then (pt.getD i 0) ^ x else 0

/-- Computable `n`-tuple of `(d + 1) × (d + 1)` superdiagonal integer matrices for `pt`. -/
private def genSuperdiagTuple (n d : ℕ) (pt : List ℕ) : List (List (List ℕ)) :=
  (List.range n).map fun x => genSuperdiagMatrix d pt x

/-- Computable quasipolynomial matrix hitting-set generator for homogeneous layered non-commutative
ABPs of degree `d` and width at most `W` in `n` variables. -/
def genNoncommABPHittingSet (n d W : ℕ) : List (List (List (List ℕ))) :=
  (genROABPHittingSet d W (n - 1)).map (genSuperdiagTuple n d)

/-- Cast a generated `List (List (List ℕ))` matrix tuple into a tuple of `(d + 1) × (d + 1)`
matrices over any semiring `F`, defaulting missing entries to `0`. -/
@[expose]
def tupleToMatrices (F : Type*) [Semiring F] (n d : ℕ) (T : List (List (List ℕ))) :
    Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  fun x => Matrix.of fun i j => (((T.getD x.val []).getD i.val []).getD j.val 0 : F)

/-! ### Dimensions, cardinality, and exact bridge to `noncommABPHittingSet` -/

/-- Every matrix emitted by `genSuperdiagMatrix d pt x` has `d + 1` rows. -/
private theorem length_genSuperdiagMatrix (d : ℕ) (pt : List ℕ) (x : ℕ) :
    (genSuperdiagMatrix d pt x).length = d + 1 := by
  dsimp only [genSuperdiagMatrix]
  simp

/-- Every row of `genSuperdiagMatrix d pt x` has length `d + 1`. -/
private theorem length_row_of_mem_genSuperdiagMatrix {d : ℕ} {pt : List ℕ} {x : ℕ} {row : List ℕ}
    (hrow : row ∈ genSuperdiagMatrix d pt x) : row.length = d + 1 := by
  dsimp only [genSuperdiagMatrix] at hrow
  simp only [List.mem_map, List.mem_range] at hrow
  rcases hrow with ⟨i, -, rfl⟩
  simp

/-- Every tuple emitted by `genSuperdiagTuple n d pt` contains `n` matrices. -/
private theorem length_genSuperdiagTuple (n d : ℕ) (pt : List ℕ) :
    (genSuperdiagTuple n d pt).length = n := by
  dsimp only [genSuperdiagTuple]
  simp

/-- Every matrix tuple emitted by `genNoncommABPHittingSet n d W` consists of `n` matrices, each of
size `(d + 1) × (d + 1)`. -/
theorem dims_of_mem_genNoncommABPHittingSet {n d W : ℕ} {T : List (List (List ℕ))}
    (hT : T ∈ genNoncommABPHittingSet n d W) :
    T.length = n ∧ ∀ M ∈ T, M.length = d + 1 ∧ ∀ row ∈ M, row.length = d + 1 := by
  dsimp only [genNoncommABPHittingSet] at hT
  rcases List.mem_map.1 hT with ⟨pt, -, rfl⟩
  refine ⟨length_genSuperdiagTuple n d pt, fun M hM => ?_⟩
  dsimp only [genSuperdiagTuple] at hM
  simp only [List.mem_map, List.mem_range] at hM
  rcases hM with ⟨x, -, rfl⟩
  exact ⟨length_genSuperdiagMatrix d pt x, fun row hrow =>
    length_row_of_mem_genSuperdiagMatrix hrow⟩

/-- `genNoncommABPHittingSet n d W` emits the same number of tuples as
`genROABPHittingSet d W (n - 1)`. -/
@[simp]
theorem length_genNoncommABPHittingSet (n d W : ℕ) :
    (genNoncommABPHittingSet n d W).length = (genROABPHittingSet d W (n - 1)).length := by
  dsimp only [genNoncommABPHittingSet]
  simp

/-- Explicit quasipolynomial upper bound on the number of matrix tuples emitted by
`genNoncommABPHittingSet n d W`. -/
theorem length_genNoncommABPHittingSet_le (n d W : ℕ) :
    (genNoncommABPHittingSet n d W).length ≤
      (Nat.clog 2 d + 1) * roabpPrime d W (n - 1) ^ Nat.clog 2 d *
        (d * (n - 1) *
          (d * (n - 1) * roabpPrime d W (n - 1) + 1 + roabpPrime d W (n - 1)) ^ Nat.clog 2 d +
          1) := by
  rw [length_genNoncommABPHittingSet]
  exact length_genROABPHittingSet_le d W (n - 1)

/-- Casting `genSuperdiagTuple n d pt` into any field `F` agrees exactly with
`superdiagPoint (pointToVec F d pt)`. -/
private theorem tupleToMatrices_genSuperdiagTuple {F : Type*} [Field F] (n d : ℕ)
    (pt : List ℕ) :
    tupleToMatrices F n d (genSuperdiagTuple n d pt) =
      superdiagPoint (pointToVec F d pt) := by
  funext x
  ext i j
  simp only [tupleToMatrices, Matrix.of_apply, superdiagPoint_apply, pointToVec,
    genSuperdiagTuple, genSuperdiagMatrix, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range, x.isLt, i.isLt, j.isLt, Option.map_some, Option.getD_some]
  split_ifs <;> simp

/-- Exact membership equivalence between `noncommABPHittingSet F n d W` and the matrix tuples
produced by `genNoncommABPHittingSet n d W` cast into any field `F`. -/
theorem mem_noncommABPHittingSet_iff_exists_mem_genNoncommABPHittingSet {F : Type*} [Field F]
    {n d W : ℕ} {P : Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F} :
    P ∈ noncommABPHittingSet F n d W ↔
      ∃ T ∈ genNoncommABPHittingSet n d W, tupleToMatrices F n d T = P := by
  rw [mem_noncommABPHittingSet]
  simp only [genNoncommABPHittingSet, List.mem_map,
    mem_roabpHittingSet_iff_exists_mem_genROABPHittingSet]
  constructor
  · rintro ⟨a, ⟨pt, hpt, rfl⟩, rfl⟩
    exact ⟨genSuperdiagTuple n d pt, ⟨pt, hpt, rfl⟩, tupleToMatrices_genSuperdiagTuple n d pt⟩
  · rintro ⟨T, ⟨pt, hpt, rfl⟩, rfl⟩
    exact ⟨pointToVec F d pt, ⟨pt, hpt, rfl⟩, (tupleToMatrices_genSuperdiagTuple n d pt).symm⟩

/-- Over any field `F`, mapping `tupleToMatrices F n d` over `genNoncommABPHittingSet n d W`
produces `noncommABPHittingSet F n d W` verbatim. -/
theorem toFinset_map_genNoncommABPHittingSet {F : Type*} [Field F] (n d W : ℕ)
    [DecidableEq (Fin n → Matrix (Fin (d + 1)) (Fin (d + 1)) F)] :
    ((genNoncommABPHittingSet n d W).map (tupleToMatrices F n d)).toFinset =
      noncommABPHittingSet F n d W := by
  ext P
  simp only [List.mem_toFinset, List.mem_map,
    mem_noncommABPHittingSet_iff_exists_mem_genNoncommABPHittingSet]

/-- **Certified matrix hitting-set correctness for homogeneous layered non-commutative ABPs:**
over any field `F` of characteristic zero, every nonzero polynomial computed by a homogeneous
layered `NoncommABP F (Fin n) d` of width at most `W` evaluates to a nonzero matrix on some
`n`-tuple of `(d + 1) × (d + 1)` matrices emitted by `genNoncommABPHittingSet n d W`. -/
theorem exists_mem_genNoncommABPHittingSet_lift_ne_zero {F : Type*} [Field F] [CharZero F]
    {n d W : ℕ} (A : NoncommABP F (Fin n) d) (hW : ∀ k ≤ d, A.width k ≤ W)
    (hA : A.polynomial ≠ 0) :
    ∃ T ∈ genNoncommABPHittingSet n d W,
      T.length = n ∧
        (∀ M ∈ T, M.length = d + 1 ∧ ∀ row ∈ M, row.length = d + 1) ∧
        FreeAlgebra.lift F (tupleToMatrices F n d T) A.polynomial ≠ 0 := by
  obtain ⟨P, hP, hne⟩ := exists_mem_noncommABPHittingSet_lift_ne_zero A hW hA
  obtain ⟨T, hT, rfl⟩ := mem_noncommABPHittingSet_iff_exists_mem_genNoncommABPHittingSet.1 hP
  obtain ⟨hTn, hTd⟩ := dims_of_mem_genNoncommABPHittingSet hT
  exact ⟨T, hT, hTn, hTd, hne⟩

/-! ### Native multi-tape quasipolynomial running-time certificate -/

private theorem computableInPolyTime_mapGenSuperdiagTuple :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List ℕ) => q.2.map (genSuperdiagTuple q.1.1 q.1.2))
      (encProd (encProd encUnary encUnary) encNatPointList) encNatMatrixTupleList := by
  polytime [genSuperdiagTuple, genSuperdiagMatrix]

private theorem exists_computableInO_comp_polyTime
    {α β γ : Type*} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {g : α → β} {h : β → γ} {B : α → ℕ} (hB : ∀ a, 1 ≤ B a)
    (hg : ComputableInOWithOutput g encIn encMid B B) (hh : ComputableInPolyTime h encMid encOut) :
    ∃ D : ℕ, ComputableInOWithOutput (h ∘ g) encIn encOut
      (fun a => B a ^ D) (fun a => B a ^ D) := by
  obtain ⟨c, hl⟩ := hg.length_le
  obtain ⟨D, hhO⟩ := hh.exists_computableInO_pow
  refine ⟨D + 1, (hhO.comp hg).mono ((2 * (c + 1)) ^ D + 1) ?_ ?_⟩
  all_goals
    intro a
    have hBa := hB a
    have hpow_le : B a ≤ B a ^ (D + 1) := by
      calc B a = B a ^ 1 := (pow_one _).symm
        _ ≤ B a ^ (D + 1) := Nat.pow_le_pow_right hBa (Nat.le_add_left 1 D)
    have h1 : (encMid (g a)).length + 1 ≤ 2 * (c + 1) * B a := by
      have := hl a; nlinarith
    have hmid : ((encMid (g a)).length + 1) ^ D ≤ (2 * (c + 1)) ^ D * B a ^ (D + 1) := by
      calc ((encMid (g a)).length + 1) ^ D
          ≤ (2 * (c + 1) * B a) ^ D := Nat.pow_le_pow_left h1 D
        _ = (2 * (c + 1)) ^ D * B a ^ D := mul_pow _ _ D
        _ ≤ (2 * (c + 1)) ^ D * B a ^ (D + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBa (Nat.le_succ D))
    have hadd : B a + ((encMid (g a)).length + 1) ^ D ≤
        ((2 * (c + 1)) ^ D + 1) * B a ^ (D + 1) := by
      calc B a + ((encMid (g a)).length + 1) ^ D
          ≤ B a ^ (D + 1) + (2 * (c + 1)) ^ D * B a ^ (D + 1) := Nat.add_le_add hpow_le hmid
        _ = ((2 * (c + 1)) ^ D + 1) * B a ^ (D + 1) := by ring
    exact hadd.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- **Native multi-tape quasipolynomial time, workspace, and output-length certificate for
`genNoncommABPHittingSet`:** on unary `(n, d, W)`, `genNoncommABPHittingSet n d W` (with
binary-encoded integer matrix entries) is computable in `ComputableInOWithOutput` time and space
`O((n + d + W + 2) ^ (C * (Nat.clog 2 d + 1)))` for an absolute constant `C`. For positive
parameters `1 ≤ n, d, W`, `additive_quasipoly_le_mul (n := d) (w := W) (δ := n)` bounds this by
`(n * d * W + 2) ^ (2 * C * (Nat.clog 2 d + 1))`. -/
theorem exists_computableInO_genNoncommABPHittingSet :
    ∃ C : ℕ, ComputableInOWithOutput
      (fun q : ℕ × ℕ × ℕ => let (n, d, W) := q; genNoncommABPHittingSet n d W)
      encNoncommABPParams encNatMatrixTupleList
      (fun q => let (n, d, W) := q; (n + d + W + 2) ^ (C * (Nat.clog 2 d + 1)))
      (fun q => let (n, d, W) := q; (n + d + W + 2) ^ (C * (Nat.clog 2 d + 1))) := by
  obtain ⟨C₀, hroabp⟩ := exists_computableInO_genROABPHittingSet
  obtain ⟨dp, hprep⟩ := (by polytime : ComputableInPolyTime
    (fun q : ℕ × ℕ × ℕ => (q.2.1, q.2.2, q.1 - 1))
    encNoncommABPParams encROABPParams).exists_computableInO_pow
  have hnd :=
    (by fun_prop : ComputableInOWithOutput (fun q : ℕ × ℕ × ℕ => (q.1, q.2.1))
      encNoncommABPParams (encProd encUnary encUnary) _ _)
  have hstage1 : ComputableInOWithOutput
      (fun q : ℕ × ℕ × ℕ => ((q.1, q.2.1), genROABPHittingSet q.2.1 q.2.2 (q.1 - 1)))
      encNoncommABPParams (encProd (encProd encUnary encUnary) encNatPointList)
      (fun q => (q.1 + q.2.1 + q.2.2 + 2) ^ ((C₀ + 2 * dp + 2) * (Nat.clog 2 q.2.1 + 1)))
      (fun q => (q.1 + q.2.1 + q.2.2 + 2) ^ ((C₀ + 2 * dp + 2) * (Nat.clog 2 q.2.1 + 1))) := by
    refine (hnd.prod (hroabp.comp hprep)).mono 4 (fun q => ?_) (fun q => ?_)
    all_goals
      rcases q with ⟨n, d, W⟩
      set Q := n + d + W + 2
      set L1 := Nat.clog 2 d + 1
      set P := Q ^ ((C₀ + 2 * dp + 2) * L1)
      have hQ2 : 2 ≤ Q := by omega
      have hL1 : 1 ≤ L1 := Nat.succ_pos _
      have hlen : (encNoncommABPParams (n, d, W)).length + 1 ≤ Q ^ 2 := by
        have h2Q : (encNoncommABPParams (n, d, W)).length + 1 ≤ 2 * Q := by
          enc_len [encNoncommABPParams]
        nlinarith
      have h1 : ((encNoncommABPParams (n, d, W)).length + 1) ^ dp ≤ P :=
        ((Nat.pow_le_pow_left hlen dp).trans_eq (by rw [← pow_mul])).trans
          (Nat.pow_le_pow_right (by omega)
            (le_trans (by omega) (Nat.le_mul_of_pos_right _ hL1)))
      have h2 : (d + W + (n - 1) + 2) ^ (C₀ * L1) ≤ P :=
        (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right L1 (by omega)))
      dsimp only [L1] at h2
      have h3 : Q ^ 2 ≤ P :=
        Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ hL1))
      have hm1 : (encProd encUnary encUnary (n, d)).length ≤
          (encNoncommABPParams (n, d, W)).length := by enc_len [encNoncommABPParams]
      dsimp only at hnd ⊢
      omega
  obtain ⟨D, hcomp⟩ := exists_computableInO_comp_polyTime
    (fun _ => Nat.one_le_pow _ _ (by omega)) hstage1 computableInPolyTime_mapGenSuperdiagTuple
  refine ⟨(C₀ + 2 * dp + 2) * D, hcomp.mono_le ?_ ?_⟩
  all_goals
    rintro ⟨n, d, W⟩
    simp only [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by ring_nf; rfl)

/-! ### Boundary and non-vacuity checks -/

-- Boundary check (`d = 0`): for degree `0`, `genNoncommABPHittingSet n 0 W` emits at most one
-- tuple and every matrix in an emitted tuple is the `1 × 1` zero matrix `[[0]]`.
private example (n W : ℕ) :
    (genNoncommABPHittingSet n 0 W).length ≤ 1 ∧
      ∀ T ∈ genNoncommABPHittingSet n 0 W, T = (List.range n).map fun _ => [[0]] := by
  refine ⟨by simpa using length_genNoncommABPHittingSet_le n 0 W, fun T hT => ?_⟩
  dsimp only [genNoncommABPHittingSet] at hT
  rcases List.mem_map.1 hT with ⟨pt, -, rfl⟩
  dsimp only [genSuperdiagTuple, genSuperdiagMatrix]
  simp

-- Non-vacuity check (`n = 2, d = 1, W = 1` over `ℚ`): `genNoncommABPHittingSet 2 1 1` hits the
-- nonzero degree-1 width-1 homogeneous non-commutative ABP computing `ι ℚ 1` (exercising the
-- nontrivial `x = 1` power `(pt.getD 0 0) ^ 1`).
private example :
    ∃ T ∈ genNoncommABPHittingSet 2 1 1,
      T.length = 2 ∧
        (∀ M ∈ T, M.length = 2 ∧ ∀ row ∈ M, row.length = 2) ∧
        FreeAlgebra.lift ℚ (tupleToMatrices ℚ 2 1 T) (FreeAlgebra.ι ℚ (1 : Fin 2)) ≠ 0 := by
  let A : NoncommABP ℚ (Fin 2) 1 :=
    { width := fun _ => 1
      width_zero := rfl
      width_deg := rfl
      weight := fun _ x => Matrix.of fun _ _ => if x = 1 then 1 else 0 }
  have hpoly : A.polynomial = FreeAlgebra.ι ℚ (1 : Fin 2) := by
    simp [NoncommABP.polynomial, NoncommABP.pre_succ, NoncommABP.pre_zero, NoncommABP.edge, A]
  have hne : A.polynomial ≠ 0 := by
    rw [hpoly]
    intro h0
    have h1 := congrArg (FreeAlgebra.coeff (FreeMonoid.of (1 : Fin 2))) h0
    simp [FreeAlgebra.coeff_ι] at h1
  simpa only [hpoly] using
    exists_mem_genNoncommABPHittingSet_lift_ne_zero (W := 1) A (fun _ _ => le_rfl) hne

end Cslib.Circuits.Arithmetic
