/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP

import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Formula
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converting `VP` witness circuits to Boolean sums of arithmetic formulas

Over any commutative ring `K`, every arithmetic circuit `c : Circuit (arithSignature K) n 1`
computing a formal polynomial of total degree at most `d` can be written as a Boolean sum
`booleanSum m (F.eval (arithInterpretationWith K C) X)` of an arithmetic formula `F` whose
number of Boolean variables `m` and formula size `F.size` are bounded by explicit polynomials in
`(n, d, c.size)` (`Cslib.Circuits.Arithmetic.exists_booleanSum_formula_of_circuit`).

The construction avoids depth reduction and requires no field or characteristic assumption:

1. **Homogeneous components and degree-independent linear weights:** For each wire `w` of a
   straight-line program `p : Program (arithSignature K) n s`, `MvPolynomial.homogeneousComponent k`
   separates the degree-`0` scalar `constVal p w` from higher-degree terms. Because degree-`0`
   factors in multiplication gates are scalars in `K`, the linear transition weights
   `linWeight p w u : K` between wires within any fixed degree `k ≥ 1` are independent of `k`.
   Thus degree `1` is a linear form (`homogeneousComponent_one_wireVal`), and every degree `k ≥ 2`
   expands cleanly over multiplication gates into strictly smaller-degree products
   (`homogeneousComponent_ge_two_wireVal`).
2. **Parse-tree expansion (`PTree`):** By strong induction on `k ≥ 1`,
   `homogeneousComponent k (wireVal p w)` equals the sum over all binary parse trees
   `T : PTree s k` of their multiplicative weights `T.val p w`
   (`homogeneousComponent_eq_sum_ptree`).
3. **Interval-DP Boolean-sum formula:** For each `k ≥ 2`, a parse tree `T : PTree s k` is encoded
   bijectively by Boolean indicators on splits `(a, m, b)` (`0 ≤ a < m < b ≤ k`) and
   non-unit-interval gate labels `(a, b, g)` (`a + 2 ≤ b ≤ k`, `g : Fin s`). A polynomial-size
   formula checks the four local tree-validity equations (unique gate per non-unit interval, active
   root, unique split iff active, unique parent iff active) and multiplies the corresponding gate
   transition scalars and degree-`1` linear forms, yielding `booleanSum` equal to
   `homogeneousComponent k (wireVal p w)`.
4. **Combining degrees `0..d` and lifting to `VNP`:** Padding Boolean sums across `k = 0..d` gives
   a single formula witness for any circuit of degree `≤ d`
   (`exists_booleanSum_formula_of_circuit`). Combining nested Boolean sums (`booleanSum_add`) turns
   any `f ∈ VNP K` into a Boolean sum of polynomial-size arithmetic formulas
   (`exists_booleanSum_formula_of_mem_VNP`) and, via `Formula.isProjection_permanent`, into a
   Boolean sum of polynomial-dimension permanent projections
   (`exists_booleanSum_isProjection_permanent_of_mem_VNP`).

## Main results

* `Cslib.Circuits.Arithmetic.booleanSum_add`: nested Boolean sums combine into one Boolean sum.
* `Cslib.Circuits.Arithmetic.exists_booleanSum_formula_of_circuit`: every arithmetic circuit of
  degree `≤ d` over a commutative ring is a Boolean sum of a polynomial-size arithmetic formula.
* `Cslib.Circuits.Arithmetic.exists_booleanSum_formula_of_mem_VNP`: every family in `VNP K` is a
  Boolean sum of polynomial-size arithmetic formulas.
* `Cslib.Circuits.Arithmetic.exists_booleanSum_isProjection_permanent_of_mem_VNP`: every family in
  `VNP K` is a Boolean sum of polynomial-dimension projections of the generic permanent.

## References

* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Cslib.Circuits

universe u

/-! ### Part 1: Boolean-sum combinators -/

section BooleanSumCombinators

variable {K : Type u} [CommSemiring K]

private def finAddEquivProd (m₁ m₂ : ℕ) : (Fin (m₁ + m₂) → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool)
    where
  toFun e := (fun i => e (Fin.castAdd m₂ i), fun j => e (Fin.natAdd m₁ j))
  invFun p := Fin.append p.1 p.2
  left_inv e := by
    funext i
    induction i using Fin.addCases with
    | left j => simp only [Fin.append_left]
    | right j => simp only [Fin.append_right]
  right_inv p := by
    ext i <;> simp only [Fin.append_left, Fin.append_right]

/-- Nested Boolean sums combine into a single Boolean sum over the concatenated Boolean inputs. -/
theorem booleanSum_add {n m₁ m₂ : ℕ} (P : MvPolynomial (Fin ((n + m₁) + m₂)) K) :
    booleanSum m₁ (booleanSum m₂ P) =
      booleanSum (m₁ + m₂)
        (projection (fun i : Fin ((n + m₁) + m₂) => Sum.inl (Fin.cast (Nat.add_assoc n m₁ m₂) i))
          P) := by
  dsimp only [booleanSum]
  simp only [map_sum]
  rw [← Fintype.sum_prod_type', ← (finAddEquivProd m₁ m₂).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [projection_projection, projection_projection]
  congr 2
  funext i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left x =>
      have hx : Fin.cast (Nat.add_assoc n m₁ m₂) (Fin.castAdd m₂ (Fin.castAdd m₁ x)) =
          Fin.castAdd (m₁ + m₂) x := Fin.ext rfl
      simp only [booleanAssignment, Fin.append_left, Sum.elim_inl, hx, finAddEquivProd,
        Equiv.coe_fn_mk]
    | right y =>
      have hy : Fin.cast (Nat.add_assoc n m₁ m₂) (Fin.castAdd m₂ (Fin.natAdd n y)) =
          Fin.natAdd n (Fin.castAdd m₂ y) := Fin.ext rfl
      simp only [booleanAssignment, Fin.append_left, Fin.append_right, Sum.elim_inl, hy,
        finAddEquivProd, Equiv.coe_fn_mk]
  | right z =>
    have hz : Fin.cast (Nat.add_assoc n m₁ m₂) (Fin.natAdd (n + m₁) z) =
        Fin.natAdd n (Fin.natAdd m₁ z) := by
      ext
      dsimp only [Fin.val_cast, Fin.val_natAdd]
      omega
    simp only [booleanAssignment, Fin.append_right, Sum.elim_inl, Sum.elim_inr, hz,
      finAddEquivProd, Equiv.coe_fn_mk]

private theorem booleanSum_finset_sum {ι : Type*} (s : Finset ι) {n m : ℕ}
    (P : ι → MvPolynomial (Fin (n + m)) K) :
    booleanSum m (∑ i ∈ s, P i) = ∑ i ∈ s, booleanSum m (P i) := by
  dsimp only [booleanSum]
  simp only [map_sum]
  exact Finset.sum_comm

end BooleanSumCombinators

variable {K : Type u} [CommRing K]

/-! ### Part 2: Arithmetic formula builders and size bounds -/

private def fConst {N : ℕ} (c : K) : Formula (arithSignature K) N :=
  .gate (.const c) Fin.elim0

private def fVar {N : ℕ} (i : Fin N) : Formula (arithSignature K) N :=
  .input i

private def fAdd {N : ℕ} (f g : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  .gate₂ .add rfl f g

private def fMul {N : ℕ} (f g : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  .gate₂ .mul rfl f g

private def fOneSub {N : ℕ} (f : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fAdd (fConst 1) (fMul (fConst (-1)) f)

private def fEqBool {N : ℕ} (u v : Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fAdd (fMul u v) (fMul (fOneSub u) (fOneSub v))

private abbrev fEval {N : ℕ} {R : Type*} [CommRing R] (c : K → R) (x : Fin N → R)
    (F : Formula (arithSignature K) N) : R :=
  F.eval (arithInterpretationWith K c) x

omit [CommRing K] in
private theorem fEval_const {N : ℕ} {R : Type*} [CommRing R] (c : K → R) (x : Fin N → R) (a : K) :
    fEval c x (fConst a) = c a := rfl

omit [CommRing K] in
private theorem fEval_var {N : ℕ} {R : Type*} [CommRing R] (c : K → R) (x : Fin N → R)
    (i : Fin N) : fEval c x (fVar i) = x i := rfl

omit [CommRing K] in
private theorem fEval_add {N : ℕ} {R : Type*} [CommRing R] (c : K → R) (x : Fin N → R)
    (f g : Formula (arithSignature K) N) :
    fEval c x (fAdd f g) = fEval c x f + fEval c x g := by
  simp [fEval, fAdd, Formula.eval_gate₂, arithInterpretationWith]

omit [CommRing K] in
private theorem fEval_mul {N : ℕ} {R : Type*} [CommRing R] (c : K → R) (x : Fin N → R)
    (f g : Formula (arithSignature K) N) :
    fEval c x (fMul f g) = fEval c x f * fEval c x g := by
  simp [fEval, fMul, Formula.eval_gate₂, arithInterpretationWith]

private theorem fEval_oneSub {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (f : Formula (arithSignature K) N) :
    fEval c x (fOneSub f) = 1 - fEval c x f := by
  rw [fOneSub, fEval_add, fEval_const, fEval_mul, fEval_const, map_one, map_neg, map_one]
  ring

private theorem fEval_eqBool {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (u v : Formula (arithSignature K) N) :
    fEval c x (fEqBool u v) =
      fEval c x u * fEval c x v + (1 - fEval c x u) * (1 - fEval c x v) := by
  rw [fEqBool, fEval_add, fEval_mul, fEval_mul, fEval_oneSub, fEval_oneSub]

omit [CommRing K] in
private theorem size_fConst {N : ℕ} (a : K) : (fConst (N := N) a).size = 1 := by
  simp [fConst]

omit [CommRing K] in
private theorem size_fVar {N : ℕ} (i : Fin N) : (fVar (K := K) i).size = 0 := rfl

omit [CommRing K] in
private theorem size_fAdd {N : ℕ} (f g : Formula (arithSignature K) N) :
    (fAdd f g).size = f.size + g.size + 1 := by
  simp [fAdd, Formula.size_gate₂]

omit [CommRing K] in
private theorem size_fMul {N : ℕ} (f g : Formula (arithSignature K) N) :
    (fMul f g).size = f.size + g.size + 1 := by
  simp [fMul, Formula.size_gate₂]

private theorem size_fOneSub {N : ℕ} (f : Formula (arithSignature K) N) :
    (fOneSub f).size = f.size + 4 := by
  simp only [fOneSub, size_fAdd, size_fMul, size_fConst]
  omega

private theorem size_fEqBool {N : ℕ} (u v : Formula (arithSignature K) N) :
    (fEqBool u v).size = 2 * u.size + 2 * v.size + 11 := by
  simp only [fEqBool, size_fAdd, size_fMul, size_fOneSub]
  omega

private def fSumFin {N : ℕ} : {m : ℕ} → (Fin m → Formula (arithSignature K) N) →
    Formula (arithSignature K) N
  | 0, _ => fConst 0
  | _ + 1, f => fAdd (fSumFin fun i => f i.castSucc) (f (Fin.last _))

private def fProdFin {N : ℕ} : {m : ℕ} → (Fin m → Formula (arithSignature K) N) →
    Formula (arithSignature K) N
  | 0, _ => fConst 1
  | _ + 1, f => fMul (fProdFin fun i => f i.castSucc) (f (Fin.last _))

private theorem fEval_sumFin {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    {m : ℕ} (f : Fin m → Formula (arithSignature K) N) :
    fEval c x (fSumFin f) = ∑ i : Fin m, fEval c x (f i) := by
  fun_induction fSumFin f with
  | case1 => simp [fEval_const]
  | case2 _ _ ih => rw [fEval_add, ih, Fin.sum_univ_castSucc]

private theorem fEval_prodFin {N : ℕ} {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    {m : ℕ} (f : Fin m → Formula (arithSignature K) N) :
    fEval c x (fProdFin f) = ∏ i : Fin m, fEval c x (f i) := by
  fun_induction fProdFin f with
  | case1 => simp [fEval_const]
  | case2 _ _ ih => rw [fEval_mul, ih, Fin.prod_univ_castSucc]

private theorem size_fSumFin {N : ℕ} {m : ℕ} (f : Fin m → Formula (arithSignature K) N) :
    (fSumFin f).size = 1 + ∑ i : Fin m, ((f i).size + 1) := by
  fun_induction fSumFin f with
  | case1 => simp [size_fConst]
  | case2 _ _ ih => rw [size_fAdd, ih, Fin.sum_univ_castSucc]; dsimp only; omega

private theorem size_fProdFin {N : ℕ} {m : ℕ} (f : Fin m → Formula (arithSignature K) N) :
    (fProdFin f).size = 1 + ∑ i : Fin m, ((f i).size + 1) := by
  fun_induction fProdFin f with
  | case1 => simp [size_fConst]
  | case2 _ _ ih => rw [size_fMul, ih, Fin.sum_univ_castSucc]; dsimp only; omega

private theorem one_add_sum_succ_le {m B : ℕ} {g : Fin m → ℕ} (hB : ∀ i, g i ≤ B) :
    1 + ∑ i : Fin m, (g i + 1) ≤ 1 + m * (B + 1) := by
  have hsum : ∑ i : Fin m, (g i + 1) ≤ ∑ _ : Fin m, (B + 1) :=
    Finset.sum_le_sum fun i _ => Nat.add_le_add_right (hB i) 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private theorem size_fSumFin_le {N : ℕ} {m B : ℕ} (f : Fin m → Formula (arithSignature K) N)
    (hB : ∀ i, (f i).size ≤ B) : (fSumFin f).size ≤ 1 + m * (B + 1) :=
  size_fSumFin f ▸ one_add_sum_succ_le hB

private theorem size_fProdFin_le {N : ℕ} {m B : ℕ} (f : Fin m → Formula (arithSignature K) N)
    (hB : ∀ i, (f i).size ≤ B) : (fProdFin f).size ≤ 1 + m * (B + 1) :=
  size_fProdFin f ▸ one_add_sum_succ_le hB

private noncomputable def fSum {N : ℕ} {α : Type*} [Fintype α]
    (f : α → Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fSumFin (f ∘ (Fintype.equivFin α).symm)

private noncomputable def fProd {N : ℕ} {α : Type*} [Fintype α]
    (f : α → Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fProdFin (f ∘ (Fintype.equivFin α).symm)

private theorem fEval_fSum {N : ℕ} {α : Type*} [Fintype α] {R : Type*} [CommRing R]
    (c : K →+* R) (x : Fin N → R) (f : α → Formula (arithSignature K) N) :
    fEval c x (fSum f) = ∑ a : α, fEval c x (f a) := by
  rw [fSum, fEval_sumFin]
  exact (Fintype.equivFin α).symm.sum_comp (fun a => fEval c x (f a))

private theorem fEval_fProd {N : ℕ} {α : Type*} [Fintype α] {R : Type*} [CommRing R]
    (c : K →+* R) (x : Fin N → R) (f : α → Formula (arithSignature K) N) :
    fEval c x (fProd f) = ∏ a : α, fEval c x (f a) := by
  rw [fProd, fEval_prodFin]
  exact (Fintype.equivFin α).symm.prod_comp (fun a => fEval c x (f a))

private theorem size_fSum_le {N : ℕ} {α : Type*} [Fintype α] {B : ℕ}
    (f : α → Formula (arithSignature K) N) (hB : ∀ a, (f a).size ≤ B) :
    (fSum f).size ≤ 1 + Fintype.card α * (B + 1) :=
  size_fSumFin_le _ fun _ => hB _

private theorem size_fProd_le {N : ℕ} {α : Type*} [Fintype α] {B : ℕ}
    (f : α → Formula (arithSignature K) N) (hB : ∀ a, (f a).size ≤ B) :
    (fProd f).size ≤ 1 + Fintype.card α * (B + 1) :=
  size_fProdFin_le _ fun _ => hB _

private noncomputable def fAtMostOne {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Formula (arithSignature K) N) : Formula (arithSignature K) N :=
  fProd fun p : {p : α × α // p.1 ≠ p.2} => fOneSub (fMul (f p.val.1) (f p.val.2))

private theorem size_fAtMostOne_le {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {B : ℕ}
    (f : α → Formula (arithSignature K) N) (hB : ∀ a, (f a).size ≤ B) :
    (fAtMostOne f).size ≤ 1 + Fintype.card α * Fintype.card α * (2 * B + 6) := by
  have hcard : Fintype.card {p : α × α // p.1 ≠ p.2} ≤ Fintype.card α * Fintype.card α := by
    calc Fintype.card {p : α × α // p.1 ≠ p.2} ≤ Fintype.card (α × α) :=
          Fintype.card_subtype_le _
      _ = Fintype.card α * Fintype.card α := Fintype.card_prod α α
  have hstep := size_fProd_le
    (fun p : {p : α × α // p.1 ≠ p.2} => fOneSub (fMul (f p.val.1) (f p.val.2)))
    (B := 2 * B + 5) (fun p => by
      simp only [size_fOneSub, size_fMul]
      have h1 := hB p.val.1
      have h2 := hB p.val.2
      omega)
  exact hstep.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) 1)

private theorem fEval_atMostOne_bool {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {R : Type*} [CommRing R] (c : K →+* R) (x : Fin N → R)
    (f : α → Formula (arithSignature K) N) (b : α → Bool)
    (hb : ∀ a, fEval c x (f a) = bif b a then 1 else 0) :
    fEval c x (fAtMostOne f) =
      if (∀ a₁ a₂, b a₁ = true → b a₂ = true → a₁ = a₂) then 1 else 0 := by
  rw [fAtMostOne, fEval_fProd]
  by_cases hu : ∀ a₁ a₂, b a₁ = true → b a₂ = true → a₁ = a₂
  · rw [ite_eq_left hu]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [fEval_oneSub, fEval_mul, hb, hb]
    cases h1 : b p.val.1 <;> cases h2 : b p.val.2
    · simp
    · simp
    · simp
    · exact absurd (hu p.val.1 p.val.2 h1 h2) p.property
  · rw [ite_eq_right hu]
    push Not at hu
    obtain ⟨a₁, a₂, h1, h2, hne⟩ := hu
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨(a₁, a₂), hne⟩ : {p : α × α // p.1 ≠ p.2})) ?_
    rw [fEval_oneSub, fEval_mul, hb, hb, h1, h2]
    simp

private theorem sum_bool_of_atMostOne {α : Type*} [Fintype α]
    {R : Type*} [CommRing R] (b : α → Bool)
    (hu : ∀ a₁ a₂, b a₁ = true → b a₂ = true → a₁ = a₂) :
    (∑ a : α, (bif b a then (1 : R) else 0)) = if ∃ a, b a = true then 1 else 0 := by
  by_cases hex : ∃ a, b a = true
  · rw [ite_eq_left hex]
    obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · simp [ha₀]
    · intro a _ hne
      cases ha : b a
      · rfl
      · exact absurd (hu a a₀ ha ha₀) hne
    · intro h
      exact absurd (Finset.mem_univ a₀) h
  · rw [ite_eq_right hex]
    push Not at hex
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha : b a = false := Bool.eq_false_iff.mpr (hex a)
    simp [ha]

private theorem eval_eqBool_bool {R : Type*} [CommRing R] (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : R) else 0) * (if Q then 1 else 0) +
      (1 - if P then 1 else 0) * (1 - if Q then 1 else 0) =
    if (P ↔ Q) then 1 else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem prod_ite_one_zero {ι R : Type*} [Fintype ι] [CommRing R] (P : ι → Prop)
    {_ : DecidablePred P} {_ : Decidable (∀ i, P i)} :
    (∏ i : ι, if P i then (1 : R) else 0) = if ∀ i, P i then 1 else 0 := by
  by_cases h : ∀ i, P i
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem projection_booleanAssignment_fEval {n m : ℕ}
    (F : Formula (arithSignature K) (n + m)) (e : Fin m → Bool) :
    projection (booleanAssignment e) (fEval (C : K → MvPolynomial (Fin (n + m)) K) X F) =
      fEval (C : K → MvPolynomial (Fin n) K)
        (Fin.append X fun j => C (bif e j then 1 else 0)) F := by
  let φ : Homomorphism (arithInterpretationWith K (C : K → MvPolynomial (Fin (n + m)) K))
      (arithInterpretationWith K (C : K → MvPolynomial (Fin n) K)) :=
    ⟨projection (booleanAssignment e), fun op _ => by cases op <;> simp [arithInterpretationWith]⟩
  have h := F.map_eval φ X
  refine h.trans ?_
  congr 1
  funext i
  induction i using Fin.addCases with
  | left j => simp [φ, booleanAssignment, projection_X]
  | right j => simp [φ, booleanAssignment, projection_X]

/-! ### Part 3: Homogeneous components and degree-independent linear weights -/

private theorem homogeneousComponent_mul_split {σ : Type*} {k : ℕ} (hk : 1 ≤ k)
    (p q : MvPolynomial σ K) :
    MvPolynomial.homogeneousComponent k (p * q) =
      C (q.coeff 0) * MvPolynomial.homogeneousComponent k p +
      C (p.coeff 0) * MvPolynomial.homogeneousComponent k q +
      ∑ j ∈ Finset.Ico 1 k,
        MvPolynomial.homogeneousComponent j p * MvPolynomial.homogeneousComponent (k - j) q := by
  rw [MvPolynomial.homogeneousComponent_mul_eq_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q),
    Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hk]
  simp only [Nat.sub_zero, Nat.sub_self, MvPolynomial.homogeneousComponent_zero]
  ring

private theorem sum_homogeneousComponent_of_totalDegree_le {σ : Type*} {d : ℕ}
    {p : MvPolynomial σ K} (hd : p.totalDegree ≤ d) :
    (∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k p) = p := by
  have h0 : (∑ k ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent k p) = p :=
    MvPolynomial.sum_homogeneousComponent p
  have hsub :
      (∑ k ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent k p) =
      ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k p := by
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1)) fun k hk hnot => ?_
    rw [Finset.mem_range] at hk hnot
    exact MvPolynomial.homogeneousComponent_eq_zero k p (by omega)
  exact hsub.symm.trans h0

private noncomputable def wireVal {n s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) : MvPolynomial (Fin n) K :=
  Wire.elim X (p.eval (arithInterpretationWith K C) X) w

private noncomputable def constVal {n s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) : K :=
  (wireVal p w).coeff 0

private theorem wireVal_gate_castSucc {n s : ℕ} (q : Program (arithSignature K) n s)
    (line : Line (arithSignature K) n s) (w : Wire n s) :
    wireVal (q.gate line) w.castSucc = wireVal q w := by
  cases w with
  | input i => rfl
  | gate j => simp only [Wire.castSucc, wireVal, Wire.elim_gate, Program.eval_gate_castSucc]

private theorem wireVal_gate_last {n s : ℕ} (q : Program (arithSignature K) n s)
    (line : Line (arithSignature K) n s) :
    wireVal (q.gate line) (.gate (Fin.last s)) =
      line.eval (arithInterpretationWith K C) X (q.eval (arithInterpretationWith K C) X) := by
  simp only [wireVal, Wire.elim_gate, Program.eval_gate_last]

/-- Degree-independent linear transition weight `linWeight p w u : K` from wire `u` to wire `w`
within any fixed homogeneous degree `k ≥ 1`. -/
private noncomputable def linWeight {n : ℕ} :
    {s : ℕ} → Program (arithSignature K) n s → Wire n s → Wire n s → K
  | 0, .empty, w, u => if w = u then 1 else 0
  | _ + 1, .gate q line, w, u =>
    match w with
    | .input i =>
      match u with
      | .input i' => if i = i' then 1 else 0
      | .gate _ => 0
    | .gate j =>
      Fin.lastCases
        (match u with
        | .input i' =>
          match h : line.op with
          | .const _ => 0
          | .add =>
              linWeight q (line.wires (h ▸ (0 : Fin 2))) (.input i') +
              linWeight q (line.wires (h ▸ (1 : Fin 2))) (.input i')
          | .mul =>
              constVal q (line.wires (h ▸ (1 : Fin 2))) *
                linWeight q (line.wires (h ▸ (0 : Fin 2))) (.input i') +
              constVal q (line.wires (h ▸ (0 : Fin 2))) *
                linWeight q (line.wires (h ▸ (1 : Fin 2))) (.input i')
        | .gate j' =>
          Fin.lastCases 1 (fun j'' =>
            match h : line.op with
            | .const _ => 0
            | .add =>
                linWeight q (line.wires (h ▸ (0 : Fin 2))) (.gate j'') +
                linWeight q (line.wires (h ▸ (1 : Fin 2))) (.gate j'')
            | .mul =>
                constVal q (line.wires (h ▸ (1 : Fin 2))) *
                  linWeight q (line.wires (h ▸ (0 : Fin 2))) (.gate j'') +
                constVal q (line.wires (h ▸ (0 : Fin 2))) *
                  linWeight q (line.wires (h ▸ (1 : Fin 2))) (.gate j'')) j')
        (fun j0 =>
          match u with
          | .input i' => linWeight q (.gate j0) (.input i')
          | .gate j' => Fin.lastCases 0 (fun j'' => linWeight q (.gate j0) (.gate j'')) j')
        j

private def isMulGate {n : ℕ} : {s : ℕ} → Program (arithSignature K) n s → Fin s → Bool
  | 0, .empty, g => g.elim0
  | _ + 1, .gate q line, g =>
    Fin.lastCases (match line.op with | .mul => true | _ => false) (isMulGate q) g

private def mulLhs {n : ℕ} : {s : ℕ} → Program (arithSignature K) n s → Fin s → Wire n s
  | 0, .empty, g => g.elim0
  | _ + 1, .gate q line, g =>
    Fin.lastCases
      (match h : line.op with
      | .mul => (line.wires (h ▸ (0 : Fin 2))).castSucc
      | _ => .gate (Fin.last _))
      (fun g' => (mulLhs q g').castSucc) g

private def mulRhs {n : ℕ} : {s : ℕ} → Program (arithSignature K) n s → Fin s → Wire n s
  | 0, .empty, g => g.elim0
  | _ + 1, .gate q line, g =>
    Fin.lastCases
      (match h : line.op with
      | .mul => (line.wires (h ▸ (1 : Fin 2))).castSucc
      | _ => .gate (Fin.last _))
      (fun g' => (mulRhs q g').castSucc) g

private noncomputable def mulCoeff {n s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (g : Fin s) : K :=
  if isMulGate p g then linWeight p w (.gate g) else 0

private theorem linWeight_gate_castSucc {n s : ℕ} (q : Program (arithSignature K) n s)
    (line : Line (arithSignature K) n s) (w u : Wire n s) :
    linWeight (q.gate line) w.castSucc u.castSucc = linWeight q w u := by
  cases w with
  | input i =>
    cases u with
    | input i' =>
      cases q with
      | empty => simp only [Wire.castSucc, linWeight, Wire.input.injEq]
      | gate _ _ => rfl
    | gate j' =>
      cases q with
      | empty => exact j'.elim0
      | gate _ _ => rfl
  | gate j =>
    cases u with
    | input i' => simp only [Wire.castSucc, linWeight, Fin.lastCases_castSucc]
    | gate j' => simp only [Wire.castSucc, linWeight, Fin.lastCases_castSucc]

private theorem linWeight_gate_castSucc_last {n s : ℕ} (q : Program (arithSignature K) n s)
    (line : Line (arithSignature K) n s) (w : Wire n s) :
    linWeight (q.gate line) w.castSucc (.gate (Fin.last s)) = 0 := by
  cases w with
  | input i => rfl
  | gate j => simp only [Wire.castSucc, linWeight, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem homogeneousComponent_one_gate_last {n s : ℕ}
    (q : Program (arithSignature K) n s) (line : Line (arithSignature K) n s)
    (ih : ∀ w : Wire n s, MvPolynomial.homogeneousComponent 1 (wireVal q w) =
      ∑ i : Fin n, C (linWeight q w (.input i)) * X i) :
    MvPolynomial.homogeneousComponent 1 (wireVal (q.gate line) (.gate (Fin.last s))) =
      ∑ i : Fin n, C (linWeight (q.gate line) (.gate (Fin.last s)) (.input i)) * X i := by
  rw [wireVal_gate_last]
  rcases line with ⟨op, wires⟩
  cases op with
  | const c =>
    have hhc : MvPolynomial.homogeneousComponent 1 (C c : MvPolynomial (Fin n) K) = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ c)]
      simp
    change MvPolynomial.homogeneousComponent 1 (C c) = _
    rw [hhc]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [linWeight]
  | add =>
    change MvPolynomial.homogeneousComponent 1 (wireVal q (wires 0) + wireVal q (wires 1)) = _
    rw [map_add, ih (wires 0), ih (wires 1)]
    sum_ring [linWeight, Fin.lastCases_last, map_add]
  | mul =>
    change MvPolynomial.homogeneousComponent 1 (wireVal q (wires 0) * wireVal q (wires 1)) = _
    rw [homogeneousComponent_mul_split (le_refl 1), Finset.Ico_self, Finset.sum_empty,
      add_zero, ih (wires 0), ih (wires 1)]
    sum_ring [linWeight, Fin.lastCases_last, constVal, map_add, map_mul]

private theorem homogeneousComponent_one_wireVal {n s : ℕ}
    (p : Program (arithSignature K) n s) (w : Wire n s) :
    MvPolynomial.homogeneousComponent 1 (wireVal p w) =
      ∑ i : Fin n, C (linWeight p w (.input i)) * X i := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      have hx : MvPolynomial.homogeneousComponent 1 (X i : MvPolynomial (Fin n) K) = X i :=
        MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X K i)
      rw [wireVal, Wire.elim_input, hx, Finset.sum_eq_single i]
      · simp [linWeight]
      · intro j _ hji
        have hne : (Wire.input i : Wire n 0) ≠ Wire.input j :=
          fun h => hji (Wire.input.inj h).symm
        simp [linWeight, hne]
      · intro h
        exact absurd (Finset.mem_univ i) h
    | gate g => exact g.elim0
  | gate q line ih =>
    cases w using Wire.lastCases with
    | last => exact homogeneousComponent_one_gate_last q line ih
    | castSucc w₀ =>
      rw [wireVal_gate_castSucc, ih w₀]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Wire.input i : Wire n (_ + 1)) = (Wire.input i).castSucc from rfl,
        linWeight_gate_castSucc]

private theorem mulSum_castSucc {n s k : ℕ} (q : Program (arithSignature K) n s)
    (line : Line (arithSignature K) n s) (g' : Fin s) :
    ∑ j ∈ Finset.Ico 1 k,
      MvPolynomial.homogeneousComponent j
        (wireVal (q.gate line) (mulLhs (q.gate line) g'.castSucc)) *
      MvPolynomial.homogeneousComponent (k - j)
        (wireVal (q.gate line) (mulRhs (q.gate line) g'.castSucc)) =
    ∑ j ∈ Finset.Ico 1 k,
      MvPolynomial.homogeneousComponent j (wireVal q (mulLhs q g')) *
      MvPolynomial.homogeneousComponent (k - j) (wireVal q (mulRhs q g')) := by
  simp only [mulLhs, mulRhs, Fin.lastCases_castSucc, wireVal_gate_castSucc]

private theorem homogeneousComponent_ge_two_gate_last {n s k : ℕ} (hk : 2 ≤ k)
    (q : Program (arithSignature K) n s) (line : Line (arithSignature K) n s)
    (ih : ∀ w : Wire n s, MvPolynomial.homogeneousComponent k (wireVal q w) =
      ∑ g : Fin s, C (mulCoeff q w g) *
        ∑ j ∈ Finset.Ico 1 k,
          MvPolynomial.homogeneousComponent j (wireVal q (mulLhs q g)) *
          MvPolynomial.homogeneousComponent (k - j) (wireVal q (mulRhs q g))) :
    MvPolynomial.homogeneousComponent k (wireVal (q.gate line) (.gate (Fin.last s))) =
      ∑ g : Fin (s + 1), C (mulCoeff (q.gate line) (.gate (Fin.last s)) g) *
        ∑ j ∈ Finset.Ico 1 k,
          MvPolynomial.homogeneousComponent j (wireVal (q.gate line) (mulLhs (q.gate line) g)) *
          MvPolynomial.homogeneousComponent (k - j)
            (wireVal (q.gate line) (mulRhs (q.gate line) g)) := by
  rw [wireVal_gate_last, Fin.sum_univ_castSucc]
  rcases line with ⟨op, wires⟩
  cases op with
  | const c =>
    have hhc : MvPolynomial.homogeneousComponent k (C c : MvPolynomial (Fin n) K) = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ c),
        ite_eq_right (by omega)]
    change MvPolynomial.homogeneousComponent k (C c) = _
    have hlast : mulCoeff (q.gate ⟨.const c, wires⟩) (.gate (Fin.last _)) (Fin.last _) = 0 := by
      simp [mulCoeff, isMulGate]
    rw [hhc, hlast, map_zero, zero_mul, add_zero]
    symm
    exact Finset.sum_eq_zero fun g' _ => by simp [mulCoeff, linWeight]
  | add =>
    change MvPolynomial.homogeneousComponent k (wireVal q (wires 0) + wireVal q (wires 1)) = _
    have hlast : mulCoeff (q.gate ⟨.add, wires⟩) (.gate (Fin.last _)) (Fin.last _) = 0 := by
      simp [mulCoeff, isMulGate]
    rw [map_add, ih (wires 0), ih (wires 1), ← Finset.sum_add_distrib, hlast, map_zero, zero_mul,
      add_zero]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [mulSum_castSucc]
    simp only [mulCoeff, isMulGate, Fin.lastCases_castSucc]
    cases isMulGate q g'
    · simp
    · simp only [↓reduceIte, linWeight, Fin.lastCases_last, Fin.lastCases_castSucc, map_add,
        add_mul]
  | mul =>
    change MvPolynomial.homogeneousComponent k (wireVal q (wires 0) * wireVal q (wires 1)) = _
    rw [homogeneousComponent_mul_split (by omega), ih (wires 0), ih (wires 1),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun g' _ => ?_
      rw [mulSum_castSucc]
      simp only [mulCoeff, isMulGate, Fin.lastCases_castSucc]
      cases isMulGate q g'
      · simp
      · simp only [↓reduceIte, linWeight, Fin.lastCases_last, Fin.lastCases_castSucc,
          constVal, map_add, map_mul]
        ring
    · have hlast : mulCoeff (q.gate ⟨.mul, wires⟩) (.gate (Fin.last _)) (Fin.last _) = 1 := by
        simp [mulCoeff, isMulGate, linWeight]
      rw [hlast, map_one, one_mul]
      simp only [mulLhs, mulRhs, Fin.lastCases_last, wireVal_gate_castSucc]

private theorem homogeneousComponent_ge_two_wireVal {n s : ℕ}
    (p : Program (arithSignature K) n s) (w : Wire n s) {k : ℕ} (hk : 2 ≤ k) :
    MvPolynomial.homogeneousComponent k (wireVal p w) =
      ∑ g : Fin s, C (mulCoeff p w g) *
        ∑ j ∈ Finset.Ico 1 k,
          MvPolynomial.homogeneousComponent j (wireVal p (mulLhs p g)) *
          MvPolynomial.homogeneousComponent (k - j) (wireVal p (mulRhs p g)) := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      rw [wireVal, Wire.elim_input,
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X K i),
        ite_eq_right (by omega : k ≠ 1), Finset.univ_eq_empty, Finset.sum_empty]
    | gate g => exact g.elim0
  | gate q line ih =>
    cases w using Wire.lastCases with
    | last => exact homogeneousComponent_ge_two_gate_last hk q line ih
    | castSucc w₀ =>
      rw [wireVal_gate_castSucc, ih w₀, Fin.sum_univ_castSucc]
      have hlast : mulCoeff (q.gate line) w₀.castSucc (Fin.last _) = 0 := by
        simp only [mulCoeff, linWeight_gate_castSucc_last, ite_self]
      rw [hlast, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun g' _ => ?_
      rw [mulSum_castSucc]
      simp only [mulCoeff, isMulGate, Fin.lastCases_castSucc]
      rw [show (Wire.gate g'.castSucc : Wire n (_ + 1)) = (Wire.gate g').castSucc from rfl,
        linWeight_gate_castSucc]

/-! ### Part 4: Binary parse trees and exact degree-`k` sum -/

/-- Ordered binary parse trees of degree `k` labelled by multiplication gates `g : Fin s` at
internal nodes. -/
private inductive PTree (s : ℕ) : ℕ → Type where
  | leaf : PTree s 1
  | node {k : ℕ} (m : Fin k) (hm : 1 ≤ m.val) (g : Fin s)
      (tl : PTree s m.val) (tr : PTree s (k - m.val)) : PTree s k

private def ptreeZeroEmpty (s : ℕ) : PTree s 0 → Empty
  | .node m _ _ _ _ => Fin.elim0 m

private def ptreeOneEquiv (s : ℕ) : PTree s 1 ≃ Unit where
  toFun _ := ()
  invFun _ := .leaf
  left_inv t := by
    cases t with
    | leaf => rfl
    | node m hm _ _ _ => omega
  right_inv u := by cases u; rfl

private def ptreeSuccEquiv (s : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    PTree s k ≃ Σ (m : {m : Fin k // 1 ≤ m.val}) (_ : Fin s),
      PTree s m.val.val × PTree s (k - m.val.val) where
  toFun
    | .leaf => absurd hk (by omega)
    | .node m hm g tl tr => ⟨⟨m, hm⟩, g, tl, tr⟩
  invFun x := .node x.1.val x.1.property x.2.1 x.2.2.1 x.2.2.2
  left_inv t := by
    cases t with
    | leaf => exact absurd hk (by omega)
    | node m _ g tl tr => rfl
  right_inv _ := rfl

private noncomputable def fintypePTree (s : ℕ) : ∀ k : ℕ, Fintype (PTree s k)
  | 0 => @Fintype.ofIsEmpty (PTree s 0) ⟨fun t => (ptreeZeroEmpty s t).elim⟩
  | 1 => Fintype.ofEquiv Unit (ptreeOneEquiv s).symm
  | k + 2 =>
    letI : ∀ m : {m : Fin (k + 2) // 1 ≤ m.val},
        Fintype (PTree s m.val.val × PTree s (k + 2 - m.val.val)) := fun m =>
      @instFintypeProd _ _ (fintypePTree s m.val.val) (fintypePTree s (k + 2 - m.val.val))
    letI : Fintype (Σ (m : {m : Fin (k + 2) // 1 ≤ m.val}) (_ : Fin s),
        PTree s m.val.val × PTree s (k + 2 - m.val.val)) := inferInstance
    Fintype.ofEquiv _ (ptreeSuccEquiv s (by omega : 2 ≤ k + 2)).symm
termination_by k => k
decreasing_by
  · exact m.val.isLt
  · have _hm := m.property
    omega

private noncomputable instance instFintypePTree (s k : ℕ) : Fintype (PTree s k) :=
  fintypePTree s k

/-- Polynomial value of a parse tree `T : PTree s k` rooted at wire `w` of program `p`. -/
private noncomputable def PTree.val {n s : ℕ} (p : Program (arithSignature K) n s) :
    {k : ℕ} → PTree s k → Wire n s → MvPolynomial (Fin n) K
  | 1, .leaf, w => MvPolynomial.homogeneousComponent 1 (wireVal p w)
  | _, .node _ _ g tl tr, w =>
      C (mulCoeff p w g) * tl.val p (mulLhs p g) * tr.val p (mulRhs p g)

private theorem homogeneousComponent_eq_sum_ptree {n s : ℕ}
    (p : Program (arithSignature K) n s) {k : ℕ} (hk : 1 ≤ k) (w : Wire n s) :
    MvPolynomial.homogeneousComponent k (wireVal p w) =
      ∑ T : PTree s k, T.val p w := by
  induction k using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · rw [← (ptreeOneEquiv s).symm.sum_comp, Fintype.sum_unique]
      rfl
    · have hk2' : 2 ≤ k := hk2
      rw [homogeneousComponent_ge_two_wireVal p w hk2', ← (ptreeSuccEquiv s hk2').symm.sum_comp,
        Fintype.sum_sigma]
      simp_rw [Fintype.sum_sigma]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [ptreeSuccEquiv, Equiv.coe_fn_symm_mk]
      have heq_m :
          ∑ m : {m : Fin k // 1 ≤ m.val},
            (∑ x : PTree s m.val.val × PTree s (k - m.val.val),
              (PTree.node m.val m.property g x.1 x.2).val p w) =
          C (mulCoeff p w g) * ∑ m : {m : Fin k // 1 ≤ m.val},
            (∑ tl : PTree s m.val.val, tl.val p (mulLhs p g)) *
            (∑ tr : PTree s (k - m.val.val), tr.val p (mulRhs p g)) := by
        simp only [Fintype.sum_prod_type]
        sum_ring [PTree.val]
      rw [heq_m]
      congr 1
      have hterm : ∀ m : {m : Fin k // 1 ≤ m.val},
          (∑ tl : PTree s m.val.val, tl.val p (mulLhs p g)) *
            (∑ tr : PTree s (k - m.val.val), tr.val p (mulRhs p g)) =
          MvPolynomial.homogeneousComponent m.val.val (wireVal p (mulLhs p g)) *
            MvPolynomial.homogeneousComponent (k - m.val.val) (wireVal p (mulRhs p g)) := by
        intro m
        rw [ih m.val.val m.val.isLt m.property (mulLhs p g),
          ih (k - m.val.val) (by have := m.property; omega) (by have := m.val.isLt; omega)
            (mulRhs p g)]
      simp_rw [hterm]
      refine Finset.sum_bij (fun j hj =>
          (⟨⟨j, (Finset.mem_Ico.mp hj).2⟩, (Finset.mem_Ico.mp hj).1⟩ : {m : Fin k // 1 ≤ m.val}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by simpa using congrArg (fun z => z.val.val) h)
        (fun m _ => ⟨m.val.val, Finset.mem_Ico.mpr ⟨m.property, m.val.isLt⟩, by ext; rfl⟩)
        (fun _ _ => rfl)

/-! ### Part 5: Interval-DP Boolean-sum encoding and formula witness for degree `k ≥ 2` -/

/-- Valid split triples `(a, m, b)` with `0 ≤ a < m < b ≤ k`. -/
private abbrev SplitIdx (k : ℕ) : Type :=
  {t : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) // t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val}

/-- Non-unit intervals `(a, b)` with `0 ≤ a`, `a + 2 ≤ b ≤ k`. -/
private abbrev NonUnitInt (k : ℕ) : Type :=
  {I : Fin (k + 1) × Fin (k + 1) // I.1.val + 2 ≤ I.2.val}

/-- Boolean witness index type for degree `k` and `s` gates: split indicators plus
non-unit-interval gate indicators. -/
private abbrev BoolIdx (s k : ℕ) : Type :=
  SplitIdx k ⊕ (NonUnitInt k × Fin s)

private theorem card_splitIdx_le (k : ℕ) : Fintype.card (SplitIdx k) ≤ (k + 1) ^ 3 := by
  calc Fintype.card (SplitIdx k)
      ≤ Fintype.card (Fin (k + 1) × Fin (k + 1) × Fin (k + 1)) := Fintype.card_subtype_le _
    _ = (k + 1) ^ 3 := by
        simp [pow_succ]
        ring

private theorem card_nonUnitInt_le (k : ℕ) : Fintype.card (NonUnitInt k) ≤ (k + 1) ^ 2 := by
  calc Fintype.card (NonUnitInt k)
      ≤ Fintype.card (Fin (k + 1) × Fin (k + 1)) := Fintype.card_subtype_le _
    _ = (k + 1) ^ 2 := by simp [sq]

private theorem card_boolIdx_le (s k : ℕ) :
    Fintype.card (BoolIdx s k) ≤ (k + 1) ^ 3 + (k + 1) ^ 2 * s := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact Nat.add_le_add (card_splitIdx_le k) (Nat.mul_le_mul_right s (card_nonUnitInt_le k))

private def rootInt {k : ℕ} (hk : 2 ≤ k) : NonUnitInt k :=
  ⟨(⟨0, by omega⟩, ⟨k, by omega⟩), by simpa using hk⟩

/-- Candidate split points `m` (`a < m < b`) for a non-unit interval `I = (a, b)`. -/
private abbrev ChildSplit (k : ℕ) (I : NonUnitInt k) : Type :=
  {t : SplitIdx k // t.val.1 = I.val.1 ∧ t.val.2.2 = I.val.2}

/-- Candidate parent splits having `I = (a, b)` as left child `(a, b, c)` or right child
`(c, a, b)`. -/
private abbrev ParentSplit (k : ℕ) (I : NonUnitInt k) : Type :=
  {t : SplitIdx k //
    (t.val.1 = I.val.1 ∧ t.val.2.1 = I.val.2) ∨ (t.val.2.1 = I.val.1 ∧ t.val.2.2 = I.val.2)}

private theorem card_childSplit_le (k : ℕ) (I : NonUnitInt k) :
    Fintype.card (ChildSplit k I) ≤ k + 1 := by
  let f : ChildSplit k I → Fin (k + 1) := fun t => t.val.val.2.1
  have hf : Function.Injective f := fun t₁ t₂ h => Subtype.ext (Subtype.ext
    (Prod.ext (t₁.property.1.trans t₂.property.1.symm)
      (Prod.ext h (t₁.property.2.trans t₂.property.2.symm))))
  exact (Fintype.card_le_of_injective f hf).trans (by simp)

private theorem card_parentSplit_le (k : ℕ) (I : NonUnitInt k) :
    Fintype.card (ParentSplit k I) ≤ 2 * (k + 1) := by
  let f : ParentSplit k I → Fin (k + 1) ⊕ Fin (k + 1) := fun t =>
    if t.val.val.1 = I.val.1 ∧ t.val.val.2.1 = I.val.2 then .inl t.val.val.2.2 else .inr t.val.val.1
  have hf : Function.Injective f := by
    intro t₁ t₂ h
    dsimp only [f] at h
    by_cases h1 : t₁.val.val.1 = I.val.1 ∧ t₁.val.val.2.1 = I.val.2 <;>
      by_cases h2 : t₂.val.val.1 = I.val.1 ∧ t₂.val.val.2.1 = I.val.2
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      exact Subtype.ext (Subtype.ext (Prod.ext (h1.1.trans h2.1.symm)
        (Prod.ext (h1.2.trans h2.2.symm) (Sum.inl.inj h))))
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      exact nomatch h
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      exact nomatch h
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      have h1' := t₁.property.resolve_left h1
      have h2' := t₂.property.resolve_left h2
      exact Subtype.ext (Subtype.ext (Prod.ext (Sum.inr.inj h)
        (Prod.ext (h1'.1.trans h2'.1.symm) (h1'.2.trans h2'.2.symm))))
  exact (Fintype.card_le_of_injective f hf).trans (by simp; omega)

/-! #### Encoding and decoding parse trees as Boolean assignments -/

private def treeHasGate {s : ℕ} (off : ℕ) : {len : ℕ} → PTree s len → ℕ → ℕ → Fin s → Bool
  | 1, .leaf, _, _, _ => false
  | len, .node m _ g tl tr, a, b, g' =>
      (decide (a = off) && decide (b = off + len) && decide (g' = g)) ||
      treeHasGate off tl a b g' || treeHasGate (off + m.val) tr a b g'

private def treeHasSplit {s : ℕ} (off : ℕ) : {len : ℕ} → PTree s len → ℕ → ℕ → ℕ → Bool
  | 1, .leaf, _, _, _ => false
  | len, .node m _ _ tl tr, a, mid, b =>
      (decide (a = off) && decide (mid = off + m.val) && decide (b = off + len)) ||
      treeHasSplit off tl a mid b || treeHasSplit (off + m.val) tr a mid b

private theorem treeHasGate_bounds {s : ℕ} {off len a b : ℕ} {g : Fin s} {T : PTree s len}
    (h : treeHasGate off T a b g = true) : off ≤ a ∧ a + 2 ≤ b ∧ b ≤ off + len := by
  fun_induction treeHasGate off T a b g with
  | case1 => simp at h
  | case2 _ _ m hm _ _ _ _ _ _ ihl ihr =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have := m.isLt
    rcases h with (⟨⟨rfl, rfl⟩, _⟩ | hl) | hr
    · omega
    · have := ihl hl; omega
    · have := ihr hr; omega

private theorem treeHasSplit_bounds {s : ℕ} {off len a mid b : ℕ} {T : PTree s len}
    (h : treeHasSplit off T a mid b = true) : off ≤ a ∧ a < mid ∧ mid < b ∧ b ≤ off + len := by
  fun_induction treeHasSplit off T a mid b with
  | case1 => simp at h
  | case2 _ _ m hm _ _ _ _ _ _ ihl ihr =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have := m.isLt
    rcases h with (⟨⟨rfl, rfl⟩, rfl⟩ | hl) | hr
    · omega
    · have := ihl hl; omega
    · have := ihr hr; omega

private theorem treeHasGate_root_iff {s : ℕ} {off len : ℕ} {m : Fin len} {hm : 1 ≤ m.val}
    {g₀ g : Fin s} {tl : PTree s m.val} {tr : PTree s (len - m.val)} :
    treeHasGate off (.node m hm g₀ tl tr) off (off + len) g = true ↔ g = g₀ := by
  simp only [treeHasGate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_and]
  constructor
  · rintro ((rfl | hl) | hr)
    · rfl
    · have := (treeHasGate_bounds hl).2.2
      have := m.isLt
      omega
    · have := (treeHasGate_bounds hr).1
      omega
  · rintro rfl
    exact Or.inl (Or.inl rfl)

private theorem treeHasSplit_root_iff {s : ℕ} {off len mid : ℕ} {m : Fin len} {hm : 1 ≤ m.val}
    {g₀ : Fin s} {tl : PTree s m.val} {tr : PTree s (len - m.val)} :
    treeHasSplit off (.node m hm g₀ tl tr) off mid (off + len) = true ↔ mid = off + m.val := by
  simp only [treeHasSplit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_and, and_true]
  constructor
  · rintro ((rfl | hl) | hr)
    · rfl
    · have := (treeHasSplit_bounds hl).2.2.2
      have := m.isLt
      omega
    · have := (treeHasSplit_bounds hr).1
      omega
  · rintro rfl
    exact Or.inl (Or.inl rfl)

private theorem treeHasGate_node_left {s off len a b : ℕ} {m : Fin len} {hm : 1 ≤ m.val}
    {g₀ g : Fin s} {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (hb : b ≤ off + m.val) :
    treeHasGate off (.node m hm g₀ tl tr) a b g = treeHasGate off tl a b g := by
  have hmlt := m.isLt
  have hnot_top : (decide (a = off) && decide (b = off + len) && decide (g = g₀)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hnot_r : treeHasGate (off + m.val) tr a b g = false :=
    Bool.eq_false_iff.mpr fun h => by
      have := treeHasGate_bounds h
      omega
  simp only [treeHasGate, hnot_top, hnot_r, Bool.false_or, Bool.or_false]

private theorem treeHasGate_node_right {s off len a b : ℕ} {m : Fin len} {hm : 1 ≤ m.val}
    {g₀ g : Fin s} {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (ha : off + m.val ≤ a) :
    treeHasGate off (.node m hm g₀ tl tr) a b g = treeHasGate (off + m.val) tr a b g := by
  have hnot_top : (decide (a = off) && decide (b = off + len) && decide (g = g₀)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hnot_l : treeHasGate off tl a b g = false :=
    Bool.eq_false_iff.mpr fun h => by
      have := treeHasGate_bounds h
      omega
  simp only [treeHasGate, hnot_top, hnot_l, Bool.false_or]

private theorem treeHasSplit_node_left {s off len a mid b : ℕ} {m : Fin len} {hm : 1 ≤ m.val}
    {g₀ : Fin s} {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (hb : b ≤ off + m.val) :
    treeHasSplit off (.node m hm g₀ tl tr) a mid b = treeHasSplit off tl a mid b := by
  have hmlt := m.isLt
  have hnot_top :
      (decide (a = off) && decide (mid = off + m.val) && decide (b = off + len)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hnot_r : treeHasSplit (off + m.val) tr a mid b = false :=
    Bool.eq_false_iff.mpr fun h => by
      have := treeHasSplit_bounds h
      omega
  simp only [treeHasSplit, hnot_top, hnot_r, Bool.false_or, Bool.or_false]

private theorem treeHasSplit_node_right {s off len a mid b : ℕ} {m : Fin len} {hm : 1 ≤ m.val}
    {g₀ : Fin s} {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (ha : off + m.val ≤ a) :
    treeHasSplit off (.node m hm g₀ tl tr) a mid b = treeHasSplit (off + m.val) tr a mid b := by
  have hnot_top :
      (decide (a = off) && decide (mid = off + m.val) && decide (b = off + len)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hnot_l : treeHasSplit off tl a mid b = false :=
    Bool.eq_false_iff.mpr fun h => by
      have := treeHasSplit_bounds h
      omega
  simp only [treeHasSplit, hnot_top, hnot_l, Bool.false_or]

private theorem treeHasGate_unique {s : ℕ} {off len a b : ℕ} {g₁ g₂ : Fin s} {T : PTree s len}
    (h1 : treeHasGate off T a b g₁ = true) (h2 : treeHasGate off T a b g₂ = true) : g₁ = g₂ := by
  fun_induction treeHasGate off T a b g₁ with
  | case1 => simp at h1
  | case2 _ _ _ _ _ _ _ _ _ _ ihl ihr =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with (⟨⟨rfl, rfl⟩, rfl⟩ | h1l) | h1r
    · exact (treeHasGate_root_iff.mp h2).symm
    · exact ihl h1l (by rwa [treeHasGate_node_left (treeHasGate_bounds h1l).2.2] at h2)
    · exact ihr h1r (by rwa [treeHasGate_node_right (treeHasGate_bounds h1r).1] at h2)

private theorem treeHasSplit_unique {s : ℕ} {off len a m₁ m₂ b : ℕ} {T : PTree s len}
    (h1 : treeHasSplit off T a m₁ b = true) (h2 : treeHasSplit off T a m₂ b = true) : m₁ = m₂ := by
  fun_induction treeHasSplit off T a m₁ b with
  | case1 => simp at h1
  | case2 _ _ _ _ _ _ _ _ _ _ ihl ihr =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with (⟨⟨rfl, rfl⟩, rfl⟩ | h1l) | h1r
    · exact (treeHasSplit_root_iff.mp h2).symm
    · exact ihl h1l (by rwa [treeHasSplit_node_left (treeHasSplit_bounds h1l).2.2.2] at h2)
    · exact ihr h1r (by rwa [treeHasSplit_node_right (treeHasSplit_bounds h1r).1] at h2)

private theorem treeHasGate_iff_exists_split {s : ℕ} {off len a b : ℕ} {T : PTree s len} :
    (∃ g, treeHasGate off T a b g = true) ↔ (∃ mid, treeHasSplit off T a mid b = true) := by
  induction T generalizing off with
  | leaf => simp [treeHasGate, treeHasSplit]
  | @node k m hm g₀ tl tr ihl ihr =>
    simp only [treeHasGate, treeHasSplit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨g, (⟨⟨ha, hb⟩, _⟩ | hl) | hr⟩
      · exact ⟨off + m.val, Or.inl (Or.inl ⟨⟨ha, rfl⟩, hb⟩)⟩
      · obtain ⟨mid, hmid⟩ := ihl.mp ⟨g, hl⟩
        exact ⟨mid, Or.inl (Or.inr hmid)⟩
      · obtain ⟨mid, hmid⟩ := ihr.mp ⟨g, hr⟩
        exact ⟨mid, Or.inr hmid⟩
    · rintro ⟨mid, (⟨⟨ha, _⟩, hb⟩ | hl) | hr⟩
      · exact ⟨g₀, Or.inl (Or.inl ⟨⟨ha, hb⟩, rfl⟩)⟩
      · obtain ⟨g, hg⟩ := ihl.mpr ⟨mid, hl⟩
        exact ⟨g, Or.inl (Or.inr hg)⟩
      · obtain ⟨g, hg⟩ := ihr.mpr ⟨mid, hr⟩
        exact ⟨g, Or.inr hg⟩

private theorem treeHasGate_of_len_ge_two {s off len : ℕ} (hlen : 2 ≤ len) (T : PTree s len) :
    ∃ g, treeHasGate off T off (off + len) g = true := by
  cases T with
  | leaf => omega
  | node _ _ g _ _ => exact ⟨g, treeHasGate_root_iff.mpr rfl⟩

private theorem treeHasGate_iff_exists_parent {s : ℕ} {off len a b : ℕ} {T : PTree s len}
    (hne : ¬ (a = off ∧ b = off + len)) (hlen : a + 2 ≤ b) :
    (∃ g, treeHasGate off T a b g = true) ↔
      (∃ c, treeHasSplit off T a b c = true) ∨ (∃ c, treeHasSplit off T c a b = true) := by
  induction T generalizing off with
  | leaf => simp [treeHasGate, treeHasSplit]
  | @node k m hm g₀ tl tr ihl ihr =>
    have hmlt := m.isLt
    simp only [treeHasGate, treeHasSplit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨g, (⟨⟨ha, hb⟩, _⟩ | hl) | hr⟩
      · exact absurd ⟨ha, hb⟩ hne
      · by_cases htop : a = off ∧ b = off + m.val
        · exact Or.inl ⟨off + k, Or.inl (Or.inl ⟨⟨htop.1, htop.2⟩, rfl⟩)⟩
        · rcases (ihl htop).mp ⟨g, hl⟩ with ⟨c, hc⟩ | ⟨c, hc⟩
          · exact Or.inl ⟨c, Or.inl (Or.inr hc)⟩
          · exact Or.inr ⟨c, Or.inl (Or.inr hc)⟩
      · by_cases htop : a = off + m.val ∧ b = off + k
        · exact Or.inr ⟨off, Or.inl (Or.inl ⟨⟨rfl, htop.1⟩, htop.2⟩)⟩
        · have htop' : ¬ (a = off + m.val ∧ b = off + m.val + (k - m.val)) := fun h =>
            htop ⟨h.1, by omega⟩
          rcases (ihr htop').mp ⟨g, hr⟩ with ⟨c, hc⟩ | ⟨c, hc⟩
          · exact Or.inl ⟨c, Or.inr hc⟩
          · exact Or.inr ⟨c, Or.inr hc⟩
    · rintro (⟨c, (⟨⟨ha, hb⟩, _⟩ | hl) | hr⟩ | ⟨c, (⟨⟨_, ha⟩, hb⟩ | hl) | hr⟩)
      · obtain ⟨gl, hgl⟩ := treeHasGate_of_len_ge_two (off := off) (by omega : 2 ≤ m.val) tl
        exact ⟨gl, Or.inl (Or.inr (by rwa [ha, hb]))⟩
      · have htop : ¬ (a = off ∧ b = off + m.val) := by
          have := treeHasSplit_bounds hl
          omega
        obtain ⟨g, hg⟩ := (ihl htop).mpr (Or.inl ⟨c, hl⟩)
        exact ⟨g, Or.inl (Or.inr hg)⟩
      · have htop : ¬ (a = off + m.val ∧ b = off + m.val + (k - m.val)) := by
          have := treeHasSplit_bounds hr
          omega
        obtain ⟨g, hg⟩ := (ihr htop).mpr (Or.inl ⟨c, hr⟩)
        exact ⟨g, Or.inr hg⟩
      · obtain ⟨gr, hgr⟩ :=
          treeHasGate_of_len_ge_two (off := off + m.val) (by omega : 2 ≤ k - m.val) tr
        have heq : off + m.val + (k - m.val) = off + k := by omega
        rw [heq] at hgr
        exact ⟨gr, Or.inr (by rwa [ha, hb])⟩
      · have htop : ¬ (a = off ∧ b = off + m.val) := by
          have := treeHasSplit_bounds hl
          omega
        obtain ⟨g, hg⟩ := (ihl htop).mpr (Or.inr ⟨c, hl⟩)
        exact ⟨g, Or.inl (Or.inr hg)⟩
      · have htop : ¬ (a = off + m.val ∧ b = off + m.val + (k - m.val)) := by
          have := treeHasSplit_bounds hr
          omega
        obtain ⟨g, hg⟩ := (ihr htop).mpr (Or.inr ⟨c, hr⟩)
        exact ⟨g, Or.inr hg⟩

private theorem treeHasParent_unique {s : ℕ} {off len a b : ℕ} {T : PTree s len}
    {a₁ m₁ b₁ a₂ m₂ b₂ : ℕ}
    (h1 : treeHasSplit off T a₁ m₁ b₁ = true) (h2 : treeHasSplit off T a₂ m₂ b₂ = true)
    (hp1 : (a₁ = a ∧ m₁ = b) ∨ (m₁ = a ∧ b₁ = b))
    (hp2 : (a₂ = a ∧ m₂ = b) ∨ (m₂ = a ∧ b₂ = b)) :
    a₁ = a₂ ∧ m₁ = m₂ ∧ b₁ = b₂ := by
  induction T generalizing off with
  | leaf => simp [treeHasSplit] at h1
  | @node k m hm g₀ tl tr ihl ihr =>
    have hmlt := m.isLt
    simp only [treeHasSplit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rcases h1 with (⟨⟨rfl, rfl⟩, rfl⟩ | h1) | h1
    · rcases h2 with (⟨⟨ha2, hm2⟩, hb2⟩ | h2) | h2
      · exact ⟨ha2.symm, hm2.symm, hb2.symm⟩
      all_goals
        have := treeHasSplit_bounds h2
        rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · have := treeHasSplit_bounds h1
      rcases h2 with (⟨⟨rfl, rfl⟩, rfl⟩ | h2) | h2
      · rcases hp1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · exact ihl h1 h2
      · have := treeHasSplit_bounds h2
        rcases hp1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hp2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> omega
    · have := treeHasSplit_bounds h1
      rcases h2 with (⟨⟨rfl, rfl⟩, rfl⟩ | h2) | h2
      · rcases hp1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have := treeHasSplit_bounds h2
        rcases hp1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hp2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> omega
      · exact ihr h1 h2

/-- Boolean-assignment encoding of a parse tree `T : PTree s k` on `BoolIdx s k`. -/
private def encodeTree {s k : ℕ} (T : PTree s k) : BoolIdx s k → Bool
  | .inl t => treeHasSplit 0 T t.val.1.val t.val.2.1.val t.val.2.2.val
  | .inr ⟨I, g⟩ => treeHasGate 0 T I.val.1.val I.val.2.val g

/-- Validity predicate on `e : BoolIdx s k → Bool` characterizing `Set.range encodeTree`. -/
private def IsValidTreeAssign {s k : ℕ} (hk : 2 ≤ k) (e : BoolIdx s k → Bool) : Prop :=
  (∀ I : NonUnitInt k, ∀ g₁ g₂ : Fin s,
    e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂) ∧
  (∃ g : Fin s, e (.inr (rootInt hk, g)) = true) ∧
  (∀ I : NonUnitInt k,
    (∀ t₁ t₂ : ChildSplit k I, e (.inl t₁.val) = true → e (.inl t₂.val) = true → t₁ = t₂) ∧
    ((∃ g : Fin s, e (.inr (I, g)) = true) ↔ (∃ t : ChildSplit k I, e (.inl t.val) = true))) ∧
  (∀ I : NonUnitInt k, I ≠ rootInt hk →
    (∀ t₁ t₂ : ParentSplit k I, e (.inl t₁.val) = true → e (.inl t₂.val) = true → t₁ = t₂) ∧
    ((∃ g : Fin s, e (.inr (I, g)) = true) ↔ (∃ t : ParentSplit k I, e (.inl t.val) = true)))

private theorem isValidTreeAssign_child_encodeTree {s k : ℕ} (T : PTree s k) (I : NonUnitInt k) :
    (∀ t₁ t₂ : ChildSplit k I,
      encodeTree T (.inl t₁.val) = true → encodeTree T (.inl t₂.val) = true → t₁ = t₂) ∧
    ((∃ g : Fin s, encodeTree T (.inr (I, g)) = true) ↔
      (∃ t : ChildSplit k I, encodeTree T (.inl t.val) = true)) := by
  refine ⟨fun t₁ t₂ h1 h2 => ?_, ?_⟩
  · have h1' : treeHasSplit 0 T I.val.1.val t₁.val.val.2.1.val I.val.2.val = true := by
      simpa [encodeTree, t₁.property.1, t₁.property.2] using h1
    have h2' : treeHasSplit 0 T I.val.1.val t₂.val.val.2.1.val I.val.2.val = true := by
      simpa [encodeTree, t₂.property.1, t₂.property.2] using h2
    exact Subtype.ext (Subtype.ext (Prod.ext (t₁.property.1.trans t₂.property.1.symm)
      (Prod.ext (Fin.ext (treeHasSplit_unique h1' h2')) (t₁.property.2.trans t₂.property.2.symm))))
  · rw [show (∃ g, encodeTree T (.inr (I, g)) = true) ↔
          (∃ mid, treeHasSplit 0 T I.val.1.val mid I.val.2.val = true) from
        treeHasGate_iff_exists_split]
    constructor
    · rintro ⟨mid, hmid⟩
      have hb := treeHasSplit_bounds hmid
      have hIlt := I.val.2.isLt
      exact ⟨⟨⟨(I.val.1, ⟨mid, by omega⟩, I.val.2), ⟨hb.2.1, hb.2.2.1⟩⟩, ⟨rfl, rfl⟩⟩, hmid⟩
    · rintro ⟨t, ht⟩
      exact ⟨t.val.val.2.1.val, by simpa [encodeTree, t.property.1, t.property.2] using ht⟩

private theorem isValidTreeAssign_parent_encodeTree {s k : ℕ} (hk : 2 ≤ k) (T : PTree s k)
    (I : NonUnitInt k) (hne : I ≠ rootInt hk) :
    (∀ t₁ t₂ : ParentSplit k I,
      encodeTree T (.inl t₁.val) = true → encodeTree T (.inl t₂.val) = true → t₁ = t₂) ∧
    ((∃ g : Fin s, encodeTree T (.inr (I, g)) = true) ↔
      (∃ t : ParentSplit k I, encodeTree T (.inl t.val) = true)) := by
  have hne' : ¬ (I.val.1.val = 0 ∧ I.val.2.val = 0 + k) := fun h =>
    hne (Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext (by dsimp only [rootInt]; omega))))
  refine ⟨fun t₁ t₂ h1 h2 => ?_, ?_⟩
  · have hp : ∀ t : ParentSplit k I,
        (t.val.val.1.val = I.val.1.val ∧ t.val.val.2.1.val = I.val.2.val) ∨
        (t.val.val.2.1.val = I.val.1.val ∧ t.val.val.2.2.val = I.val.2.val) := fun t =>
      t.property.imp (fun h => ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩)
        (fun h => ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩)
    obtain ⟨ha, hm, hb⟩ := treeHasParent_unique h1 h2 (hp t₁) (hp t₂)
    exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hm) (Fin.ext hb))))
  · rw [show (∃ g, encodeTree T (.inr (I, g)) = true) ↔
          (∃ c, treeHasSplit 0 T I.val.1.val I.val.2.val c = true) ∨
          (∃ c, treeHasSplit 0 T c I.val.1.val I.val.2.val = true) from
        treeHasGate_iff_exists_parent hne' I.property]
    have hI2 := I.property
    have hI1lt := I.val.1.isLt
    constructor
    · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
      · have hb := treeHasSplit_bounds hc
        exact ⟨⟨⟨(I.val.1, I.val.2, ⟨c, by omega⟩),
          ⟨by dsimp only; omega, by dsimp only; exact hb.2.2.1⟩⟩, Or.inl ⟨rfl, rfl⟩⟩, hc⟩
      · have hb := treeHasSplit_bounds hc
        exact ⟨⟨⟨(⟨c, by omega⟩, I.val.1, I.val.2),
          ⟨by dsimp only; exact hb.2.1, by dsimp only; omega⟩⟩, Or.inr ⟨rfl, rfl⟩⟩, hc⟩
    · rintro ⟨t, ht⟩
      rcases t.property with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨t.val.val.2.2.val, by simpa [encodeTree, h1, h2] using ht⟩
      · exact Or.inr ⟨t.val.val.1.val, by simpa [encodeTree, h1, h2] using ht⟩

private theorem isValidTreeAssign_encodeTree {s k : ℕ} (hk : 2 ≤ k) (T : PTree s k) :
    IsValidTreeAssign hk (encodeTree T) := by
  refine ⟨fun _ _ _ h1 h2 => treeHasGate_unique h1 h2, ?_,
    isValidTreeAssign_child_encodeTree T, isValidTreeAssign_parent_encodeTree hk T⟩
  cases T with
  | leaf => exact absurd hk (by omega)
  | node _ _ g₀ _ _ =>
    exact ⟨g₀, by simpa [encodeTree, rootInt] using treeHasGate_root_iff (off := 0).mpr rfl⟩

private theorem encodeTree_injective_aux {s : ℕ} {len off : ℕ} {T₁ T₂ : PTree s len}
    (hg : ∀ a b g, treeHasGate off T₁ a b g = treeHasGate off T₂ a b g)
    (hs : ∀ a mid b, treeHasSplit off T₁ a mid b = treeHasSplit off T₂ a mid b) :
    T₁ = T₂ := by
  induction T₁ generalizing off with
  | leaf =>
    cases T₂ with
    | leaf => rfl
    | node m hm _ _ _ => omega
  | @node k m₁ hm₁ g₁ tl₁ tr₁ ihl ihr =>
    cases T₂ with
    | leaf => omega
    | node m₂ hm₂ g₂ tl₂ tr₂ =>
      have hmlt₁ := m₁.isLt
      have hmlt₂ := m₂.isLt
      have hg_eq : g₁ = g₂ := by
        have := hg off (off + k) g₁
        rw [treeHasGate_root_iff.mpr rfl] at this
        exact treeHasGate_root_iff.mp this.symm
      have hm_eq : m₁ = m₂ := by
        have := hs off (off + m₁.val) (off + k)
        rw [treeHasSplit_root_iff.mpr rfl] at this
        have hval := treeHasSplit_root_iff.mp this.symm
        exact Fin.ext (by omega)
      subst hg_eq
      subst hm_eq
      have hgl : ∀ a b g, treeHasGate off tl₁ a b g = treeHasGate off tl₂ a b g := by
        intro a b g
        by_cases hin : b ≤ off + m₁.val
        · simpa [treeHasGate_node_left hin] using hg a b g
        · rw [Bool.eq_false_iff.mpr fun h => hin (treeHasGate_bounds h).2.2,
            Bool.eq_false_iff.mpr fun h => hin (treeHasGate_bounds h).2.2]
      have hsl : ∀ a mid b, treeHasSplit off tl₁ a mid b = treeHasSplit off tl₂ a mid b := by
        intro a mid b
        by_cases hin : b ≤ off + m₁.val
        · simpa [treeHasSplit_node_left hin] using hs a mid b
        · rw [Bool.eq_false_iff.mpr fun h => hin (treeHasSplit_bounds h).2.2.2,
            Bool.eq_false_iff.mpr fun h => hin (treeHasSplit_bounds h).2.2.2]
      have hgr : ∀ a b g,
          treeHasGate (off + m₁.val) tr₁ a b g = treeHasGate (off + m₁.val) tr₂ a b g := by
        intro a b g
        by_cases hin : off + m₁.val ≤ a
        · simpa [treeHasGate_node_right hin] using hg a b g
        · rw [Bool.eq_false_iff.mpr fun h => hin (treeHasGate_bounds h).1,
            Bool.eq_false_iff.mpr fun h => hin (treeHasGate_bounds h).1]
      have hsr : ∀ a mid b,
          treeHasSplit (off + m₁.val) tr₁ a mid b = treeHasSplit (off + m₁.val) tr₂ a mid b := by
        intro a mid b
        by_cases hin : off + m₁.val ≤ a
        · simpa [treeHasSplit_node_right hin] using hs a mid b
        · rw [Bool.eq_false_iff.mpr fun h => hin (treeHasSplit_bounds h).1,
            Bool.eq_false_iff.mpr fun h => hin (treeHasSplit_bounds h).1]
      rw [ihl hgl hsl, ihr hgr hsr]

private theorem encodeTree_injective {s k : ℕ} :
    Function.Injective (encodeTree (s := s) (k := k)) := by
  intro T₁ T₂ h
  refine encodeTree_injective_aux (off := 0) (fun a b g => ?_) (fun a mid b => ?_)
  · by_cases hin : a + 2 ≤ b ∧ b ≤ k
    · exact congrFun h (.inr (⟨(⟨a, by omega⟩, ⟨b, by omega⟩), hin.1⟩, g))
    · have hfalse : ∀ T : PTree s k, treeHasGate 0 T a b g = false := fun T =>
        Bool.eq_false_iff.mpr fun hb => hin
          ⟨(treeHasGate_bounds hb).2.1, by have := (treeHasGate_bounds hb).2.2; omega⟩
      rw [hfalse T₁, hfalse T₂]
  · by_cases hin : a < mid ∧ mid < b ∧ b ≤ k
    · exact congrFun h (.inl ⟨(⟨a, by omega⟩, ⟨mid, by omega⟩, ⟨b, by omega⟩), ⟨hin.1, hin.2.1⟩⟩)
    · have hfalse : ∀ T : PTree s k, treeHasSplit 0 T a mid b = false := fun T =>
        Bool.eq_false_iff.mpr fun hb => hin
          ⟨(treeHasSplit_bounds hb).2.1, (treeHasSplit_bounds hb).2.2.1,
            by have := (treeHasSplit_bounds hb).2.2.2; omega⟩
      rw [hfalse T₁, hfalse T₂]

private theorem active_child_of_parent_split {s k : ℕ} (hk : 2 ≤ k) {e : BoolIdx s k → Bool}
    (hpar : ∀ I : NonUnitInt k, I ≠ rootInt hk →
      (∀ t₁ t₂ : ParentSplit k I, e (.inl t₁.val) = true → e (.inl t₂.val) = true → t₁ = t₂) ∧
      ((∃ g : Fin s, e (.inr (I, g)) = true) ↔ (∃ t : ParentSplit k I, e (.inl t.val) = true)))
    {t : SplitIdx k} (ht : e (.inl t) = true) {u v : ℕ} (huv_le : u + v ≤ k)
    (hchild : (t.val.1.val = u ∧ t.val.2.1.val = u + v) ∨
      (t.val.2.1.val = u ∧ t.val.2.2.val = u + v))
    (hne_root : ¬ (u = 0 ∧ u + v = k)) :
    v = 1 ∨ ∃ (h2 : u + 2 ≤ u + v) (g : Fin s),
      e (.inr (⟨(⟨u, by omega⟩, ⟨u + v, by omega⟩), h2⟩, g)) = true := by
  by_cases hv : v = 1
  · exact Or.inl hv
  · right
    have h2 : u + 2 ≤ u + v := by
      have h1 := t.property.1
      have h2' := t.property.2
      omega
    let IC : NonUnitInt k := ⟨(⟨u, by omega⟩, ⟨u + v, by omega⟩), h2⟩
    have hIC_ne : IC ≠ rootInt hk := fun h => hne_root
      ⟨congrArg (fun z => z.val.1.val) h, congrArg (fun z => z.val.2.val) h⟩
    have htC : (t.val.1 = IC.val.1 ∧ t.val.2.1 = IC.val.2) ∨
        (t.val.2.1 = IC.val.1 ∧ t.val.2.2 = IC.val.2) :=
      hchild.imp (fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩) (fun h => ⟨Fin.ext h.1, Fin.ext h.2⟩)
    obtain ⟨gC, hgC⟩ := (hpar IC hIC_ne).2.mpr ⟨⟨t, htC⟩, ht⟩
    exact ⟨h2, gC, hgC⟩

private theorem decode_subtree_of_isValid {s k : ℕ} (hk : 2 ≤ k) {e : BoolIdx s k → Bool}
    (hv : IsValidTreeAssign hk e) :
    ∀ len : ℕ, 1 ≤ len → ∀ a : ℕ, ∀ (_hale : a + len ≤ k),
      (len = 1 ∨ ∃ (h2 : a + 2 ≤ a + len) (g : Fin s),
        e (.inr (⟨(⟨a, by omega⟩, ⟨a + len, by omega⟩), h2⟩, g)) = true) →
      ∃ T : PTree s len,
        (∀ I : NonUnitInt k, ∀ g : Fin s,
          treeHasGate a T I.val.1.val I.val.2.val g = true → e (.inr (I, g)) = true) ∧
        (∀ t : SplitIdx k,
          treeHasSplit a T t.val.1.val t.val.2.1.val t.val.2.2.val = true → e (.inl t) = true) := by
  rcases hv with ⟨_, _, hchild, hpar⟩
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro hlen1 a hale hact
    rcases Nat.eq_or_lt_of_le hlen1 with rfl | hlen2
    · exact ⟨.leaf, fun _ _ h => by simp [treeHasGate] at h,
        fun _ h => by simp [treeHasSplit] at h⟩
    · obtain ⟨h2, g₀, hg₀⟩ := hact.resolve_left (by omega)
      let I₀ : NonUnitInt k := ⟨(⟨a, by omega⟩, ⟨a + len, by omega⟩), h2⟩
      obtain ⟨t₀, ht₀⟩ := (hchild I₀).2.mp ⟨g₀, hg₀⟩
      have ha_eq : t₀.val.val.1.val = a := congrArg Fin.val t₀.property.1
      have hb_eq : t₀.val.val.2.2.val = a + len := congrArg Fin.val t₀.property.2
      have hlt1 : a < t₀.val.val.2.1.val := by
        have := t₀.val.property.1
        omega
      have hlt2 : t₀.val.val.2.1.val < a + len := by
        have := t₀.val.property.2
        omega
      let m : Fin len := ⟨t₀.val.val.2.1.val - a, by omega⟩
      have hm1 : 1 ≤ m.val := by
        dsimp only [m]
        omega
      have hmid_eq : a + m.val = t₀.val.val.2.1.val := by
        dsimp only [m]
        omega
      have hactL := active_child_of_parent_split hk hpar ht₀ (u := a) (v := m.val) (by omega)
        (Or.inl ⟨ha_eq, hmid_eq.symm⟩) (by have := m.isLt; omega)
      have hactR := active_child_of_parent_split hk hpar ht₀ (u := a + m.val) (v := len - m.val)
        (by omega) (Or.inr ⟨hmid_eq.symm, by omega⟩) (by omega)
      obtain ⟨tl, htlG, htlS⟩ := ih m.val m.isLt hm1 a (by omega) hactL
      obtain ⟨tr, htrG, htrS⟩ :=
        ih (len - m.val) (by omega) (by omega) (a + m.val) (by omega) hactR
      refine ⟨.node m hm1 g₀ tl tr, ?_, ?_⟩
      · intro I g hIg
        simp only [treeHasGate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hIg
        rcases hIg with (⟨⟨h1, h2'⟩, rfl⟩ | hl) | hr
        · have hIeq : I = I₀ := Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2'))
          exact hIeq ▸ hg₀
        · exact htlG I g hl
        · exact htrG I g hr
      · intro t ht
        simp only [treeHasSplit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
        rcases ht with (⟨⟨h1, h2'⟩, h3⟩ | hl) | hr
        · have hteq : t = t₀.val := Subtype.ext (Prod.ext (Fin.ext (h1.trans ha_eq.symm))
            (Prod.ext (Fin.ext (h2'.trans hmid_eq)) (Fin.ext (h3.trans hb_eq.symm))))
          exact hteq ▸ ht₀
        · exact htlS t hl
        · exact htrS t hr

private theorem active_in_decoded_tree {s k : ℕ} (hk : 2 ≤ k) {e : BoolIdx s k → Bool}
    (hv : IsValidTreeAssign hk e) (T : PTree s k)
    (hTS : ∀ t : SplitIdx k,
      treeHasSplit 0 T t.val.1.val t.val.2.1.val t.val.2.2.val = true → e (.inl t) = true)
    (I : NonUnitInt k) (hact : ∃ g, e (.inr (I, g)) = true) :
    ∃ g, treeHasGate 0 T I.val.1.val I.val.2.val g = true := by
  have ⟨_, _, hchild, hpar⟩ := hv
  induction I using
      (measure fun I : NonUnitInt k => k - (I.val.2.val - I.val.1.val)).wf.induction with
  | h I ih =>
    obtain ⟨g, hg⟩ := hact
    by_cases hIroot : I = rootInt hk
    · subst hIroot
      cases T with
      | leaf => exact absurd hk (by omega)
      | node _ _ g₀ _ _ =>
        exact ⟨g₀, by simpa [rootInt] using treeHasGate_root_iff (off := 0).mpr rfl⟩
    · obtain ⟨pt, hpt⟩ := (hpar I hIroot).2.mp ⟨g, hg⟩
      have hplen : pt.val.val.1.val + 2 ≤ pt.val.val.2.2.val := by
        have := pt.val.property.1
        have := pt.val.property.2
        omega
      let P : NonUnitInt k := ⟨(pt.val.val.1, pt.val.val.2.2), hplen⟩
      have hP_longer : I.val.2.val - I.val.1.val < P.val.2.val - P.val.1.val := by
        have hI2 := I.property
        have hpt1 := pt.val.property.1
        have hpt2 := pt.val.property.2
        rcases pt.property with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          dsimp only [P]
          omega
      have hP_le : P.val.2.val - P.val.1.val ≤ k := by have := P.val.2.isLt; omega
      have hP_act : ∃ gP, e (.inr (P, gP)) = true :=
        (hchild P).2.mpr ⟨⟨pt.val, ⟨rfl, rfl⟩⟩, hpt⟩
      obtain ⟨gP, hgP⟩ :=
        ih P (Nat.sub_lt_sub_left (lt_of_lt_of_le hP_longer hP_le) hP_longer) hP_act
      obtain ⟨mid, hmid⟩ := treeHasGate_iff_exists_split.mp ⟨gP, hgP⟩
      have hmid_b := treeHasSplit_bounds hmid
      have hmid_lt : mid < k + 1 := by have := P.val.2.isLt; omega
      let t_tree : ChildSplit k P :=
        ⟨⟨(P.val.1, ⟨mid, hmid_lt⟩, P.val.2), ⟨hmid_b.2.1, hmid_b.2.2.1⟩⟩, ⟨rfl, rfl⟩⟩
      have ht_eq : t_tree = ⟨pt.val, ⟨rfl, rfl⟩⟩ :=
        (hchild P).1 t_tree ⟨pt.val, ⟨rfl, rfl⟩⟩ (hTS t_tree.val hmid) hpt
      have hpt_T : treeHasSplit 0 T pt.val.val.1.val pt.val.val.2.1.val pt.val.val.2.2.val =
          true := by
        have hmid' : pt.val.val.2.1.val = mid :=
          (congrArg (fun z => z.val.val.2.1.val) ht_eq).symm
        simpa [P, hmid'] using hmid
      have hne' : ¬ (I.val.1.val = 0 ∧ I.val.2.val = 0 + k) := fun h =>
        hIroot (Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext (by omega))))
      refine (treeHasGate_iff_exists_parent hne' I.property).mpr ?_
      rcases pt.property with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨pt.val.val.2.2.val, by simpa [h1, h2] using hpt_T⟩
      · exact Or.inr ⟨pt.val.val.1.val, by simpa [h1, h2] using hpt_T⟩

private theorem exists_encodeTree_of_isValid {s k : ℕ} (hk : 2 ≤ k) {e : BoolIdx s k → Bool}
    (hv : IsValidTreeAssign hk e) : ∃ T : PTree s k, encodeTree T = e := by
  obtain ⟨g_root, hg_root⟩ := hv.2.1
  have hg_root' : e (.inr (⟨(⟨0, by omega⟩, ⟨0 + k, by omega⟩), by dsimp only; omega⟩, g_root)) =
      true := by
    have hEq : (⟨(⟨0, by omega⟩, ⟨0 + k, by omega⟩), by dsimp only; omega⟩ : NonUnitInt k) =
        rootInt hk := Subtype.ext (Prod.ext rfl (Fin.ext (zero_add k)))
    rwa [hEq]
  obtain ⟨T, hTG, hTS⟩ := decode_subtree_of_isValid hk hv k (by omega) 0 (by omega)
    (Or.inr ⟨by omega, g_root, hg_root'⟩)
  have hact_in_T := active_in_decoded_tree hk hv T hTS
  refine ⟨T, funext fun x => ?_⟩
  rcases x with t | ⟨I, g⟩
  · refine Bool.eq_iff_iff.mpr ⟨hTS t, fun ht => ?_⟩
    have hlen : t.val.1.val + 2 ≤ t.val.2.2.val := by
      have := t.property.1
      have := t.property.2
      omega
    let I : NonUnitInt k := ⟨(t.val.1, t.val.2.2), hlen⟩
    have hIact : ∃ g, e (.inr (I, g)) = true := (hv.2.2.1 I).2.mpr ⟨⟨t, ⟨rfl, rfl⟩⟩, ht⟩
    obtain ⟨gT, hgT⟩ := hact_in_T I hIact
    obtain ⟨mid, hmid⟩ := treeHasGate_iff_exists_split.mp ⟨gT, hgT⟩
    have hb := treeHasSplit_bounds hmid
    have hmlt : mid < k + 1 := by
      have := I.val.2.isLt
      omega
    let t_tree : ChildSplit k I :=
      ⟨⟨(I.val.1, ⟨mid, hmlt⟩, I.val.2), ⟨hb.2.1, hb.2.2.1⟩⟩, ⟨rfl, rfl⟩⟩
    have hteq := (hv.2.2.1 I).1 t_tree ⟨t, ⟨rfl, rfl⟩⟩ (hTS t_tree.val hmid) ht
    have hmid_eq : t.val.2.1.val = mid := (congrArg (fun z => z.val.val.2.1.val) hteq).symm
    simpa [encodeTree, I, hmid_eq] using hmid
  · refine Bool.eq_iff_iff.mpr ⟨hTG I g, fun hg => ?_⟩
    obtain ⟨gT, hgT⟩ := hact_in_T I ⟨g, hg⟩
    have hgeq : gT = g := hv.1 I gT g (hTG I gT hgT) hg
    rwa [← hgeq]

/-! #### Formula construction for fixed degree `k ≥ 2` -/

private noncomputable def bVarIdx {n s k : ℕ} (b : BoolIdx s k) :
    Fin (n + Fintype.card (BoolIdx s k)) :=
  Fin.natAdd n (Fintype.equivFin (BoolIdx s k) b)

private noncomputable def fBoolVar {n s k : ℕ} (b : BoolIdx s k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  fVar (bVarIdx b)

private noncomputable def fAct {n s k : ℕ} (I : NonUnitInt k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  fSum fun g : Fin s => fBoolVar (.inr (I, g))

private noncomputable def fHasSplit {n s k : ℕ} (I : NonUnitInt k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  fSum fun t : ChildSplit k I => fBoolVar (.inl t.val)

private noncomputable def fHasParent {n s k : ℕ} (I : NonUnitInt k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  fSum fun t : ParentSplit k I => fBoolVar (.inl t.val)

/-- Formula checking `IsValidTreeAssign hk` on Boolean inputs `BoolIdx s k`. -/
private noncomputable def fValidTree {n s k : ℕ} (hk : 2 ≤ k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  let v1 := fProd fun I : NonUnitInt k => fAtMostOne fun g : Fin s => fBoolVar (.inr (I, g))
  let v2 := fAct (rootInt hk)
  let v3 := fProd fun I : NonUnitInt k =>
    fMul (fAtMostOne fun t : ChildSplit k I => fBoolVar (.inl t.val))
      (fEqBool (fAct I) (fHasSplit I))
  let v4 := fProd fun I : {I : NonUnitInt k // I ≠ rootInt hk} =>
    fMul (fAtMostOne fun t : ParentSplit k I.val => fBoolVar (.inl t.val))
      (fEqBool (fAct I.val) (fHasParent I.val))
  fMul (fMul v1 v2) (fMul v3 v4)

/-- Formula computing the linear form `homogeneousComponent 1 (wireVal p w)` on the first `n`
variables of `Fin (n + m)`. -/
private noncomputable def fLinWire {n m s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) : Formula (arithSignature K) (n + m) :=
  fSum fun i : Fin n => fMul (fConst (linWeight p w (.input i))) (fVar (Fin.castAdd m i))

private theorem fEval_fLinWire {n m s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (e : Fin m → Bool) :
    fEval (C : K → MvPolynomial (Fin n) K) (Fin.append X fun j => C (bif e j then 1 else 0))
        (fLinWire p w) =
      MvPolynomial.homogeneousComponent 1 (wireVal p w) := by
  rw [fLinWire, fEval_fSum, homogeneousComponent_one_wireVal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fEval_mul, fEval_const, fEval_var, Fin.append_left]

private theorem size_fLinWire_le {n m s : ℕ} (p : Program (arithSignature K) n s) (w : Wire n s) :
    (fLinWire (m := m) p w).size ≤ 1 + 3 * n := by
  dsimp only [fLinWire]
  have h := size_fSum_le (B := 2)
    (fun i : Fin n => fMul (fConst (linWeight p w (.input i))) (fVar (Fin.castAdd m i)))
    (fun _ => by simp only [size_fMul, size_fConst, size_fVar]; omega)
  simp only [Fintype.card_fin] at h
  omega

/-- Child factor for subinterval `[a, b)` under wire `w`: degree-1 linear form if `b - a = 1`,
otherwise `∑ g, mulCoeff p w g * z(a, b, g)`. -/
private noncomputable def fChildFactor {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (a b : Fin (k + 1)) (_hab : a.val < b.val) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  if h2 : a.val + 2 ≤ b.val then
    fSum fun g : Fin s => fMul (fConst (mulCoeff p w g)) (fBoolVar (.inr (⟨(a, b), h2⟩, g)))
  else
    fLinWire p w

/-- Formula factor attached to a split triple `t = (a, m, b)`. -/
private noncomputable def splitFactor {n s k : ℕ} (p : Program (arithSignature K) n s)
    (t : SplitIdx k) : Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  let I : NonUnitInt k :=
    ⟨(t.val.1, t.val.2.2),
      by dsimp only; have _h1 := t.property.1; have _h2 := t.property.2; omega⟩
  let inner := fSum fun g : Fin s =>
    fMul (fBoolVar (.inr (I, g)))
      (fMul (fChildFactor p (mulLhs p g) t.val.1 t.val.2.1 t.property.1)
            (fChildFactor p (mulRhs p g) t.val.2.1 t.val.2.2 t.property.2))
  fAdd (fOneSub (fBoolVar (.inl t))) (fMul (fBoolVar (.inl t)) inner)

/-- Full Boolean-sum formula for `homogeneousComponent k (wireVal p w)` (`2 ≤ k`). -/
private noncomputable def fDegreeK {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (hk : 2 ≤ k) :
    Formula (arithSignature K) (n + Fintype.card (BoolIdx s k)) :=
  let rootWt := fSum fun g : Fin s =>
    fMul (fConst (mulCoeff p w g)) (fBoolVar (.inr (rootInt hk, g)))
  let splitWt := fProd (splitFactor p)
  fMul (fValidTree hk) (fMul rootWt splitWt)

private noncomputable def treeEvalVec {n s k : ℕ} (e : BoolIdx s k → Bool) :
    Fin (n + Fintype.card (BoolIdx s k)) → MvPolynomial (Fin n) K :=
  Fin.append X fun j => C (bif e ((Fintype.equivFin (BoolIdx s k)).symm j) then 1 else 0)

private theorem fEval_fBoolVar_append {n s k : ℕ} (e : BoolIdx s k → Bool) (b : BoolIdx s k) :
    fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec e) (fBoolVar b) =
      (bif e b then 1 else 0) := by
  rw [fBoolVar, bVarIdx, treeEvalVec, fEval_var, Fin.append_right, Equiv.symm_apply_apply]
  cases e b <;> simp

open Classical in
private theorem fEval_fAct {n s k : ℕ} (e : BoolIdx s k → Bool) (I : NonUnitInt k)
    (hI : ∀ g₁ g₂ : Fin s, e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂) :
    fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e) (fAct I) =
      if ∃ g : Fin s, e (.inr (I, g)) = true then 1 else 0 := by
  rw [fAct, fEval_fSum]
  simp_rw [show ∀ g : Fin s, fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fBoolVar (.inr (I, g))) = bif e (.inr (I, g)) then 1 else 0 from
    fun g => fEval_fBoolVar_append e _]
  convert sum_bool_of_atMostOne (R := MvPolynomial (Fin n) K)
    (fun g : Fin s => e (.inr (I, g))) hI

open Classical in
private theorem fEval_atMostOne_and_eqBool {n s k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (e : BoolIdx s k → Bool) (I : NonUnitInt k)
    (hI : ∀ g₁ g₂ : Fin s, e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂)
    (idx : α → BoolIdx s k) :
    fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fMul (fAtMostOne fun t : α => fBoolVar (idx t))
        (fEqBool (fAct I) (fSum fun t : α => fBoolVar (idx t)))) =
    if ((∀ t₁ t₂ : α, e (idx t₁) = true → e (idx t₂) = true → t₁ = t₂) ∧
        ((∃ g : Fin s, e (.inr (I, g)) = true) ↔ (∃ t : α, e (idx t) = true)))
      then 1 else 0 := by
  have hbv : ∀ b, fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e) (fBoolVar b) =
      bif e b then 1 else 0 := fun b => fEval_fBoolVar_append e b
  rw [fEval_mul]
  have ha : fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fAtMostOne fun t : α => fBoolVar (idx t)) =
      if (∀ t₁ t₂ : α, e (idx t₁) = true → e (idx t₂) = true → t₁ = t₂) then 1 else 0 := by
    convert fEval_atMostOne_bool (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fun t : α => fBoolVar (idx t)) (fun t => e (idx t)) (fun t => hbv _)
  rw [ha]
  by_cases hu : ∀ t₁ t₂ : α, e (idx t₁) = true → e (idx t₂) = true → t₁ = t₂
  · rw [ite_eq_left hu, one_mul, fEval_eqBool, fEval_fAct e I hI, fEval_fSum]
    simp_rw [hbv]
    have hs : (∑ t : α, (bif e (idx t) then (1 : MvPolynomial (Fin n) K) else 0)) =
        if ∃ t : α, e (idx t) = true then 1 else 0 := by
      convert sum_bool_of_atMostOne (R := MvPolynomial (Fin n) K) (fun t => e (idx t)) hu
    rw [hs, eval_eqBool_bool]
    by_cases hiff : (∃ g : Fin s, e (.inr (I, g)) = true) ↔ (∃ t : α, e (idx t) = true)
    · rw [ite_eq_left hiff, ite_eq_left ⟨hu, hiff⟩]
    · rw [ite_eq_right hiff, ite_eq_right fun hc => hiff hc.2]
  · rw [ite_eq_right hu, zero_mul, ite_eq_right fun hc => hu hc.1]

open Classical in
private theorem fEval_fProd_atMostOne_and_eqBool {n s k : ℕ} {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (e : BoolIdx s k → Bool) (IOf : ι → NonUnitInt k)
    (hI : ∀ i g₁ g₂, e (.inr (IOf i, g₁)) = true → e (.inr (IOf i, g₂)) = true → g₁ = g₂)
    (idx : ∀ i, α i → BoolIdx s k) :
    fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fProd fun i : ι =>
        fMul (fAtMostOne fun t : α i => fBoolVar (idx i t))
          (fEqBool (fAct (IOf i)) (fSum fun t : α i => fBoolVar (idx i t)))) =
    if ∀ i : ι,
        (∀ t₁ t₂ : α i, e (idx i t₁) = true → e (idx i t₂) = true → t₁ = t₂) ∧
        ((∃ g : Fin s, e (.inr (IOf i, g)) = true) ↔ (∃ t : α i, e (idx i t) = true))
      then 1 else 0 := by
  rw [fEval_fProd]
  have hpt : ∀ i : ι, fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fMul (fAtMostOne fun t : α i => fBoolVar (idx i t))
        (fEqBool (fAct (IOf i)) (fSum fun t : α i => fBoolVar (idx i t)))) =
      if ((∀ t₁ t₂ : α i, e (idx i t₁) = true → e (idx i t₂) = true → t₁ = t₂) ∧
        ((∃ g : Fin s, e (.inr (IOf i, g)) = true) ↔ (∃ t : α i, e (idx i t) = true)))
        then 1 else 0 := fun i => by
    convert fEval_atMostOne_and_eqBool e (IOf i) (hI i) (idx i)
  simp_rw [hpt]
  exact prod_ite_one_zero _

open Classical in
private theorem fEval_fValidTree_v1 {n s k : ℕ} (e : BoolIdx s k → Bool) :
    fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fProd fun I : NonUnitInt k => fAtMostOne fun g : Fin s => fBoolVar (.inr (I, g))) =
      if ∀ I : NonUnitInt k, ∀ g₁ g₂ : Fin s,
        e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂ then 1 else 0 := by
  rw [fEval_fProd]
  have hpt : ∀ I : NonUnitInt k, fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fAtMostOne fun g : Fin s => fBoolVar (.inr (I, g))) =
      if (∀ g₁ g₂ : Fin s, e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂)
        then 1 else 0 := fun I => by
    convert fEval_atMostOne_bool (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
      (fun g : Fin s => fBoolVar (.inr (I, g))) (fun g => e (.inr (I, g)))
      (fun g => fEval_fBoolVar_append e _)
  simp_rw [hpt]
  exact prod_ite_one_zero _

open Classical in
private theorem fEval_fValidTree {n s k : ℕ} (hk : 2 ≤ k) (e : BoolIdx s k → Bool) :
    fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec e) (fValidTree hk) =
      if IsValidTreeAssign hk e then 1 else 0 := by
  change fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e) (fValidTree hk) = _
  dsimp only [fValidTree]
  rw [fEval_mul, fEval_mul, fEval_mul, fEval_fValidTree_v1 e]
  let P1 : Prop := ∀ I : NonUnitInt k, ∀ g₁ g₂ : Fin s,
    e (.inr (I, g₁)) = true → e (.inr (I, g₂)) = true → g₁ = g₂
  let P2 : Prop := ∃ g : Fin s, e (.inr (rootInt hk, g)) = true
  let P3 : Prop := ∀ I : NonUnitInt k,
    (∀ t₁ t₂ : ChildSplit k I, e (.inl t₁.val) = true → e (.inl t₂.val) = true → t₁ = t₂) ∧
    ((∃ g : Fin s, e (.inr (I, g)) = true) ↔ (∃ t : ChildSplit k I, e (.inl t.val) = true))
  let P4 : Prop := ∀ I : NonUnitInt k, I ≠ rootInt hk →
    (∀ t₁ t₂ : ParentSplit k I, e (.inl t₁.val) = true → e (.inl t₂.val) = true → t₁ = t₂) ∧
    ((∃ g : Fin s, e (.inr (I, g)) = true) ↔ (∃ t : ParentSplit k I, e (.inl t.val) = true))
  by_cases h1 : P1
  · rw [ite_eq_left h1, one_mul, fEval_fAct e (rootInt hk) (h1 (rootInt hk))]
    by_cases h2 : P2
    · rw [ite_eq_left h2, one_mul]
      have hv3 : fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
          (fProd fun I : NonUnitInt k =>
            fMul (fAtMostOne fun t : ChildSplit k I => fBoolVar (.inl t.val))
              (fEqBool (fAct I) (fHasSplit I))) = if P3 then 1 else 0 := by
        dsimp only [fHasSplit]
        convert fEval_fProd_atMostOne_and_eqBool (α := fun I => ChildSplit k I)
          e (fun I => I) h1 fun _ t => .inl t.val
      have hv4 : fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
          (fProd fun I : {I : NonUnitInt k // I ≠ rootInt hk} =>
            fMul (fAtMostOne fun t : ParentSplit k I.val => fBoolVar (.inl t.val))
              (fEqBool (fAct I.val) (fHasParent I.val))) = if P4 then 1 else 0 := by
        have h4eq : fEval (C : K →+* MvPolynomial (Fin n) K) (treeEvalVec e)
            (fProd fun I : {I : NonUnitInt k // I ≠ rootInt hk} =>
              fMul (fAtMostOne fun t : ParentSplit k I.val => fBoolVar (.inl t.val))
                (fEqBool (fAct I.val) (fHasParent I.val))) =
            if ∀ I : {I : NonUnitInt k // I ≠ rootInt hk},
                (∀ t₁ t₂ : ParentSplit k I.val, e (.inl t₁.val) = true → e (.inl t₂.val) = true →
                  t₁ = t₂) ∧
                ((∃ g : Fin s, e (.inr (I.val, g)) = true) ↔
                  (∃ t : ParentSplit k I.val, e (.inl t.val) = true)) then 1 else 0 := by
          dsimp only [fHasParent]
          convert fEval_fProd_atMostOne_and_eqBool (α := fun I => ParentSplit k I.val)
            e Subtype.val (fun I => h1 I.val) fun _ t => .inl t.val
        rw [h4eq]
        by_cases h4 : P4
        · rw [ite_eq_left fun (I : {I : NonUnitInt k // I ≠ rootInt hk}) => h4 I.val I.property,
            ite_eq_left h4]
        · rw [ite_eq_right fun h => h4 fun I hI => h ⟨I, hI⟩, ite_eq_right h4]
      rw [hv3, hv4]
      by_cases h3 : P3 <;> by_cases h4 : P4
      · rw [ite_eq_left h3, ite_eq_left h4, mul_one, ite_eq_left ⟨h1, h2, h3, h4⟩]
      · rw [ite_eq_left h3, ite_eq_right h4, mul_zero, ite_eq_right fun hv => h4 hv.2.2.2]
      · rw [ite_eq_right h3, zero_mul, ite_eq_right fun hv => h3 hv.2.2.1]
      · rw [ite_eq_right h3, zero_mul, ite_eq_right fun hv => h3 hv.2.2.1]
    · rw [ite_eq_right h2, zero_mul, ite_eq_right fun hv => h2 hv.2.1]
  · rw [ite_eq_right h1, zero_mul, zero_mul, ite_eq_right fun hv => h1 hv.1]

private theorem fChildFactor_congr {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) {a b₁ b₂ : Fin (k + 1)} (h : b₁ = b₂) (h1 : a.val < b₁.val)
    (h2 : a.val < b₂.val) :
    fChildFactor p w a b₁ h1 = fChildFactor p w a b₂ h2 := by
  subst h
  rfl

private theorem encodeTree_node_root_gate {s k len off : ℕ} (T_full : PTree s k)
    (hof : off + len ≤ k) {m : Fin len} {hm : 1 ≤ m.val} {g₀ : Fin s}
    {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (hG : ∀ a b g, off ≤ a → b ≤ off + len →
      treeHasGate 0 T_full a b g = treeHasGate off (.node m hm g₀ tl tr) a b g)
    (g : Fin s) :
    encodeTree T_full (.inr (⟨(⟨off, by have := m.isLt; omega⟩, ⟨off + len, by omega⟩),
      by dsimp only; have := m.isLt; omega⟩, g)) = decide (g = g₀) := by
  change treeHasGate 0 T_full off (off + len) g = decide (g = g₀)
  rw [hG off (off + len) g le_rfl le_rfl]
  exact Bool.eq_iff_iff.mpr (by rw [treeHasGate_root_iff, decide_eq_true_iff])

private theorem fEval_fChildFactor_node {n s k len off : ℕ} (p : Program (arithSignature K) n s)
    (T_full : PTree s k) (hof : off + len ≤ k) {m : Fin len} {hm : 1 ≤ m.val} {g₀ : Fin s}
    {tl : PTree s m.val} {tr : PTree s (len - m.val)} (w : Wire n s)
    (hG : ∀ a b g, off ≤ a → b ≤ off + len →
      treeHasGate 0 T_full a b g = treeHasGate off (.node m hm g₀ tl tr) a b g) :
    fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
      (fChildFactor p w ⟨off, by omega⟩ ⟨off + len, by omega⟩
        (by dsimp only; have := m.isLt; omega)) = C (mulCoeff p w g₀) := by
  have hmlt := m.isLt
  have h2 : off + 2 ≤ off + len := by omega
  dsimp only [fChildFactor]
  rw [dite_eq_left h2, fEval_fSum, Finset.sum_eq_single g₀]
  · rw [fEval_mul, fEval_const, fEval_fBoolVar_append, encodeTree_node_root_gate T_full hof hG g₀]
    simp
  · intro g _ hne
    rw [fEval_mul, fEval_const, fEval_fBoolVar_append, encodeTree_node_root_gate T_full hof hG g]
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ g₀) h

private theorem fEval_splitFactor_node_root {n s k len off : ℕ} (p : Program (arithSignature K) n s)
    (T_full : PTree s k) (hof : off + len ≤ k) {m : Fin len} {hm : 1 ≤ m.val} {g₀ : Fin s}
    {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (hG : ∀ a b g, off ≤ a → b ≤ off + len →
      treeHasGate 0 T_full a b g = treeHasGate off (.node m hm g₀ tl tr) a b g)
    (hS : ∀ a mid b, off ≤ a → b ≤ off + len →
      treeHasSplit 0 T_full a mid b = treeHasSplit off (.node m hm g₀ tl tr) a mid b) :
    fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
        (splitFactor p ⟨(⟨off, by have := m.isLt; omega⟩,
            ⟨off + m.val, by have := m.isLt; omega⟩, ⟨off + len, by omega⟩),
          ⟨by dsimp only; omega, by dsimp only; have := m.isLt; omega⟩⟩) =
      fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
        (fChildFactor p (mulLhs p g₀) ⟨off, by have := m.isLt; omega⟩
          ⟨off + m.val, by have := m.isLt; omega⟩ (by dsimp only; omega)) *
      fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
        (fChildFactor p (mulRhs p g₀) ⟨off + m.val, by have := m.isLt; omega⟩
          ⟨off + len, by omega⟩ (by dsimp only; have := m.isLt; omega)) := by
  have hmlt := m.isLt
  let t₀ : SplitIdx k :=
    ⟨(⟨off, by omega⟩, ⟨off + m.val, by omega⟩, ⟨off + len, by omega⟩),
      ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  change fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
      (splitFactor p t₀) = _
  have ht0_true : encodeTree T_full (.inl t₀) = true := by
    change treeHasSplit 0 T_full off (off + m.val) (off + len) = true
    rw [hS off (off + m.val) (off + len) le_rfl le_rfl]
    exact treeHasSplit_root_iff.mpr rfl
  dsimp only [splitFactor]
  rw [fEval_add, fEval_oneSub, fEval_mul, fEval_fBoolVar_append, ht0_true]
  simp only [Bool.cond_true, sub_self, zero_add, one_mul, fEval_fSum]
  rw [Finset.sum_eq_single g₀]
  · rw [fEval_mul, fEval_fBoolVar_append]
    have hgate := encodeTree_node_root_gate T_full hof hG g₀
    change (bif encodeTree T_full (.inr (⟨(⟨off, by omega⟩, ⟨off + len, by omega⟩),
      by dsimp only; omega⟩, g₀)) then 1 else 0) * _ = _
    rw [hgate]
    simp only [decide_true, Bool.cond_true, one_mul, fEval_mul]
    rfl
  · intro g _ hne
    rw [fEval_mul, fEval_fBoolVar_append]
    have hgate := encodeTree_node_root_gate T_full hof hG g
    change (bif encodeTree T_full (.inr (⟨(⟨off, by omega⟩, ⟨off + len, by omega⟩),
      by dsimp only; omega⟩, g)) then 1 else 0) * _ = 0
    rw [hgate]
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ g₀) h

private theorem prod_splitFactor_node_split {n s k len off : ℕ}
    (p : Program (arithSignature K) n s) (T_full : PTree s k) (hof : off + len ≤ k)
    {m : Fin len} {hm : 1 ≤ m.val} {g₀ : Fin s}
    {tl : PTree s m.val} {tr : PTree s (len - m.val)}
    (hS : ∀ a mid b, off ≤ a → b ≤ off + len →
      treeHasSplit 0 T_full a mid b = treeHasSplit off (.node m hm g₀ tl tr) a mid b) :
    ∏ t ∈ Finset.univ.filter (fun t : SplitIdx k => off ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + len),
        fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full)) (splitFactor p t) =
      fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
          (splitFactor p ⟨(⟨off, by have := m.isLt; omega⟩,
              ⟨off + m.val, by have := m.isLt; omega⟩, ⟨off + len, by omega⟩),
            ⟨by dsimp only; omega, by dsimp only; have := m.isLt; omega⟩⟩) *
        (∏ t ∈ Finset.univ.filter
            (fun t : SplitIdx k => off ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + m.val),
          fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
            (splitFactor p t)) *
        (∏ t ∈ Finset.univ.filter
            (fun t : SplitIdx k => off + m.val ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + len),
          fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
            (splitFactor p t)) := by
  have hmlt := m.isLt
  set S := Finset.univ.filter
    (fun t : SplitIdx k => off ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + len)
  set SL := Finset.univ.filter
    (fun t : SplitIdx k => off ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + m.val)
  set SR := Finset.univ.filter
    (fun t : SplitIdx k => off + m.val ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + len)
  let t₀ : SplitIdx k :=
    ⟨(⟨off, by omega⟩, ⟨off + m.val, by omega⟩, ⟨off + len, by omega⟩),
      ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
  have hsub : insert t₀ (SL ∪ SR) ⊆ S := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htU
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨le_rfl, le_rfl⟩⟩
    · rcases Finset.mem_union.mp htU with htL | htR
      · have h := (Finset.mem_filter.mp htL).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h.1, by omega⟩⟩
      · have h := (Finset.mem_filter.mp htR).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by omega, h.2⟩⟩
  have hdisjLR : Disjoint SL SR := Finset.disjoint_left.mpr fun t htL htR => by
    have h1 := (Finset.mem_filter.mp htL).2
    have h2 := (Finset.mem_filter.mp htR).2
    have h3 := t.property.1
    have h4 := t.property.2
    omega
  have ht0_not : t₀ ∉ SL ∪ SR := by
    simp only [Finset.mem_union, not_or, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and, t₀]
    omega
  have hterm_one : ∀ t ∈ S, t ∉ insert t₀ (SL ∪ SR) →
      fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
        (splitFactor p t) = 1 := by
    intro t ht hnot
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hnot
    have htb := (Finset.mem_filter.mp ht).2
    have hfalse : encodeTree T_full (.inl t) = false := by
      change treeHasSplit 0 T_full t.val.1.val t.val.2.1.val t.val.2.2.val = false
      rw [hS t.val.1.val t.val.2.1.val t.val.2.2.val htb.1 htb.2]
      refine Bool.eq_false_iff.mpr fun h => ?_
      simp only [treeHasSplit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (⟨⟨h1, h2'⟩, h3⟩ | hl) | hr
      · exact hnot.1 (Subtype.ext (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2') (Fin.ext h3))))
      · exact hnot.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨(treeHasSplit_bounds hl).1, (treeHasSplit_bounds hl).2.2.2⟩⟩)
      · exact hnot.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨(treeHasSplit_bounds hr).1, by have := (treeHasSplit_bounds hr).2.2.2; omega⟩⟩)
    dsimp only [splitFactor]
    rw [fEval_add, fEval_oneSub, fEval_mul, fEval_fBoolVar_append, hfalse]
    simp
  rw [← Finset.prod_subset hsub hterm_one, Finset.prod_insert ht0_not,
    Finset.prod_union hdisjLR, mul_assoc]

private theorem fEval_splitWeight_subtree {n s k : ℕ} (p : Program (arithSignature K) n s)
    (T_full : PTree s k) {len : ℕ} (off : ℕ) (hlen : 1 ≤ len) (hof : off + len ≤ k)
    (T : PTree s len) (w : Wire n s)
    (hG : ∀ a b g, off ≤ a → b ≤ off + len →
      treeHasGate 0 T_full a b g = treeHasGate off T a b g)
    (hS : ∀ a mid b, off ≤ a → b ≤ off + len →
      treeHasSplit 0 T_full a mid b = treeHasSplit off T a mid b) :
    fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
        (fChildFactor p w ⟨off, by omega⟩ ⟨off + len, by omega⟩ (by dsimp only; omega)) *
      ∏ t ∈ Finset.univ.filter (fun t : SplitIdx k =>
          off ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + len),
        fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
          (splitFactor p t) =
    T.val p w := by
  fun_induction PTree.val p T w generalizing off with
  | case1 w =>
    have hchild_eq : fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec (encodeTree T_full))
        (fChildFactor p w ⟨off, by omega⟩ ⟨off + 1, by omega⟩ (by dsimp only; omega)) =
        MvPolynomial.homogeneousComponent 1 (wireVal p w) := by
      dsimp only [fChildFactor]
      rw [dite_eq_right (by omega : ¬ (off + 2 ≤ off + 1))]
      exact fEval_fLinWire p w _
    have hempty : Finset.univ.filter
        (fun t : SplitIdx k => off ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun t _ h => by
        have := t.property.1
        have := t.property.2
        omega
    rw [hchild_eq, hempty, Finset.prod_empty, mul_one]
  | case2 len m hm g₀ tl tr w ihL ihR =>
    have hmlt := m.isLt
    have hchild_eq := fEval_fChildFactor_node p T_full hof w hG
    have hprod_eq := prod_splitFactor_node_split p T_full hof hS
    have hterm_t0 := fEval_splitFactor_node_root p T_full hof hG hS
    have ihL' := ihL off hm (by omega)
      (fun a b g ha hb => (hG a b g ha (by omega)).trans (treeHasGate_node_left hb))
      (fun a mid b ha hb => (hS a mid b ha (by omega)).trans (treeHasSplit_node_left hb))
    have ihR' := ihR (off + m.val) (by omega) (by omega)
      (fun a b g ha hb => (hG a b g (by omega) (by omega)).trans (treeHasGate_node_right ha))
      (fun a mid b ha hb => (hS a mid b (by omega) (by omega)).trans (treeHasSplit_node_right ha))
    have hSR_eq : Finset.univ.filter
        (fun t : SplitIdx k =>
          off + m.val ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + m.val + (len - m.val)) =
        Finset.univ.filter
          (fun t : SplitIdx k => off + m.val ≤ t.val.1.val ∧ t.val.2.2.val ≤ off + len) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : off + m.val + (len - m.val) = off + len := by omega
      rw [this]
    have hchR_eq := fChildFactor_congr (k := k) p (mulRhs p g₀)
      (a := ⟨off + m.val, by omega⟩) (b₁ := ⟨off + m.val + (len - m.val), by omega⟩)
      (b₂ := ⟨off + len, by omega⟩) (Fin.ext (by dsimp only; omega))
      (by dsimp only; omega) (by dsimp only; omega)
    rw [hSR_eq, hchR_eq] at ihR'
    rw [hchild_eq, hprod_eq, hterm_t0, ← ihL', ← ihR']
    ring

open Classical in
private theorem fEval_fDegreeK_eq {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (hk : 2 ≤ k) (e : BoolIdx s k → Bool) :
    fEval (C : K → MvPolynomial (Fin n) K) (treeEvalVec e) (fDegreeK p w hk) =
      if h : IsValidTreeAssign hk e then
        (Classical.choose (exists_encodeTree_of_isValid hk h)).val p w
      else 0 := by
  dsimp only [fDegreeK]
  rw [fEval_mul, fEval_fValidTree hk e]
  by_cases hv : IsValidTreeAssign hk e
  · rw [ite_eq_left hv, dite_eq_left hv, one_mul]
    set T := Classical.choose (exists_encodeTree_of_isValid hk hv)
    have hTe : encodeTree T = e := Classical.choose_spec (exists_encodeTree_of_isValid hk hv)
    rw [← hTe]
    have hsub := fEval_splitWeight_subtree p T 0 (by omega) (by omega) T w
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    have hall : Finset.univ.filter
        (fun t : SplitIdx k => 0 ≤ t.val.1.val ∧ t.val.2.2.val ≤ 0 + k) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, zero_add]
      have hlt := t.val.2.2.isLt
      exact (iff_true _).mpr (by omega)
    rw [hall] at hsub
    have hch_root : fChildFactor p w ⟨0, by omega⟩ ⟨0 + k, by omega⟩ (by dsimp only; omega) =
        fSum fun g : Fin s =>
          fMul (fConst (mulCoeff p w g)) (fBoolVar (.inr (rootInt hk, g))) := by
      rw [fChildFactor_congr p w (Fin.ext (by dsimp only; omega) :
          (⟨0 + k, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩) _ (by dsimp only; omega)]
      dsimp only [fChildFactor]
      rw [dite_eq_left (by dsimp only; omega : (⟨0, by omega⟩ : Fin (k + 1)).val + 2 ≤
        (⟨k, by omega⟩ : Fin (k + 1)).val)]
      rfl
    rw [hch_root] at hsub
    rw [fEval_mul, fEval_fProd]
    exact hsub
  · rw [ite_eq_right hv, dite_eq_right hv, zero_mul]

open Classical in
private theorem booleanSum_fDegreeK {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (hk : 2 ≤ k) :
    booleanSum (Fintype.card (BoolIdx s k))
        (fEval (C : K → MvPolynomial (Fin (n + Fintype.card (BoolIdx s k))) K) X
          (fDegreeK p w hk)) =
      MvPolynomial.homogeneousComponent k (wireVal p w) := by
  rw [homogeneousComponent_eq_sum_ptree p (by omega) w]
  dsimp only [booleanSum]
  simp_rw [projection_booleanAssignment_fEval]
  let eqvB : (BoolIdx s k → Bool) ≃ (Fin (Fintype.card (BoolIdx s k)) → Bool) :=
    Equiv.arrowCongr (Fintype.equivFin (BoolIdx s k)) (Equiv.refl Bool)
  rw [← eqvB.sum_comp]
  have hterm : ∀ e : BoolIdx s k → Bool,
      fEval (C : K → MvPolynomial (Fin n) K)
        (Fin.append X fun j => C (bif eqvB e j then 1 else 0)) (fDegreeK p w hk) =
      if h : IsValidTreeAssign hk e then
        (Classical.choose (exists_encodeTree_of_isValid hk h)).val p w
      else 0 := fun e => fEval_fDegreeK_eq p w hk e
  simp_rw [hterm]
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  symm
  refine Finset.sum_bij (fun T _ => (⟨encodeTree T,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidTreeAssign_encodeTree hk T⟩⟩ :
        {e // e ∈ Finset.univ.filter (IsValidTreeAssign hk)}))
    (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ _ _ h => encodeTree_injective (congrArg Subtype.val h))
    (fun e _ => by
      have hv := (Finset.mem_filter.mp e.property).2
      refine ⟨Classical.choose (exists_encodeTree_of_isValid hk hv), Finset.mem_univ _, ?_⟩
      exact Subtype.ext (Classical.choose_spec (exists_encodeTree_of_isValid hk hv)))
    (fun T _ => by
      have hv := isValidTreeAssign_encodeTree hk T
      have hEq : Classical.choose (exists_encodeTree_of_isValid hk hv) = T :=
        encodeTree_injective (Classical.choose_spec (exists_encodeTree_of_isValid hk hv))
      dsimp only
      rw [hEq])

private theorem size_fAct_le {n s k : ℕ} (I : NonUnitInt k) :
    (fAct (K := K) (n := n) (s := s) I).size ≤ 1 + s := by
  have h := size_fSum_le (B := 0) (fun g : Fin s => fBoolVar (K := K) (n := n) (.inr (I, g)))
    (fun _ => le_rfl)
  simp only [Fintype.card_fin, Nat.zero_add, mul_one] at h
  exact h

private theorem size_fValidTree_v1_le {n s k : ℕ} :
    (fProd fun I : NonUnitInt k =>
      fAtMostOne fun g : Fin s => fBoolVar (K := K) (n := n) (.inr (I, g))).size ≤
      1 + 2 * ((k + 1) ^ 4 * (s + 1)) + 6 * ((k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1)) := by
  have hv1 : (fProd fun I : NonUnitInt k =>
      fAtMostOne fun g : Fin s => fBoolVar (K := K) (n := n) (.inr (I, g))).size ≤
      1 + (k + 1) ^ 2 * (1 + 6 * s * s + 1) :=
    (size_fProd_le (B := 1 + 6 * s * s) _ fun I => by
      have h1 := size_fAtMostOne_le (B := 0)
        (fun g : Fin s => fBoolVar (K := K) (n := n) (.inr (I, g))) (fun _ => le_rfl)
      simp only [Fintype.card_fin] at h1
      nlinarith).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_nonUnitInt_le k)) 1)
  have h24 : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hA : (k + 1) ^ 4 ≤ (k + 1) ^ 4 * (s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
  have hs6 : 6 * s * s ≤ 6 * (s + 1) ^ 2 * (n + 1) := by
    calc 6 * s * s ≤ 6 * (s + 1) * (s + 1) := by gcongr <;> omega
      _ = 6 * (s + 1) ^ 2 * 1 := by ring
      _ ≤ 6 * (s + 1) ^ 2 * (n + 1) := by
          gcongr
          exact Nat.succ_pos n
  calc _ ≤ 1 + (k + 1) ^ 2 * (1 + 6 * s * s + 1) := hv1
    _ = 1 + 2 * (k + 1) ^ 2 + (k + 1) ^ 2 * (6 * s * s) := by ring
    _ ≤ 1 + 2 * (k + 1) ^ 4 + (k + 1) ^ 4 * (6 * (s + 1) ^ 2 * (n + 1)) := by gcongr
    _ ≤ 1 + 2 * ((k + 1) ^ 4 * (s + 1)) + (k + 1) ^ 4 * (6 * (s + 1) ^ 2 * (n + 1)) := by gcongr
    _ = 1 + 2 * ((k + 1) ^ 4 * (s + 1)) + 6 * ((k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1)) := by ring

private theorem size_fProd_atMostOne_and_eqBool_le {n s k : ℕ} {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (c : ℕ) (IOf : ι → NonUnitInt k) (idx : ∀ i, α i → BoolIdx s k)
    (hι : Fintype.card ι ≤ (k + 1) ^ 2) (hα : ∀ i, Fintype.card (α i) ≤ c * (k + 1)) :
    (fProd fun i : ι =>
      fMul (fAtMostOne fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t))
        (fEqBool (fAct (IOf i))
          (fSum fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t)))).size ≤
      1 + (6 * c ^ 2 + 2 * c + 20) * ((k + 1) ^ 4 * (s + 1)) := by
  have hv : (fProd fun i : ι =>
      fMul (fAtMostOne fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t))
        (fEqBool (fAct (IOf i))
          (fSum fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t)))).size ≤
      1 + (k + 1) ^ 2 * (6 * c ^ 2 * (k + 1) ^ 2 + 2 * s + 2 * c * (k + 1) + 18) :=
    (size_fProd_le (B := 6 * c ^ 2 * (k + 1) ^ 2 + 2 * s + 2 * c * (k + 1) + 17) _ fun i => by
      rw [size_fMul, size_fEqBool]
      have h1 := size_fAtMostOne_le (B := 0)
        (fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t)) (fun _ => le_rfl)
      have hsum := size_fSum_le (B := 0)
        (fun t : α i => fBoolVar (K := K) (n := n) (s := s) (idx i t)) (fun _ => le_rfl)
      have hc := hα i
      have hc2 : Fintype.card (α i) * Fintype.card (α i) ≤ c ^ 2 * (k + 1) ^ 2 := by
        calc Fintype.card (α i) * Fintype.card (α i)
            ≤ (c * (k + 1)) * (c * (k + 1)) := Nat.mul_le_mul hc hc
          _ = c ^ 2 * (k + 1) ^ 2 := by ring
      have h2 := size_fAct_le (K := K) (n := n) (s := s) (IOf i)
      have h6 : 6 * (Fintype.card (α i) * Fintype.card (α i)) ≤ 6 * c ^ 2 * (k + 1) ^ 2 := by
        calc 6 * (Fintype.card (α i) * Fintype.card (α i))
            ≤ 6 * (c ^ 2 * (k + 1) ^ 2) := Nat.mul_le_mul_left 6 hc2
          _ = 6 * c ^ 2 * (k + 1) ^ 2 := by ring
      have h2c : 2 * Fintype.card (α i) ≤ 2 * c * (k + 1) := by
        calc 2 * Fintype.card (α i) ≤ 2 * (c * (k + 1)) := Nat.mul_le_mul_left 2 hc
          _ = 2 * c * (k + 1) := by ring
      omega).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hι) 1)
  have h24 : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h34 : (k + 1) ^ 2 * (k + 1) ≤ (k + 1) ^ 4 := by
    calc (k + 1) ^ 2 * (k + 1) = (k + 1) ^ 3 := by ring
      _ ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : (k + 1) ^ 2 * (k + 1) ^ 2 = (k + 1) ^ 4 := by ring
  have hA : (k + 1) ^ 4 ≤ (k + 1) ^ 4 * (s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
  calc _ ≤ 1 + (k + 1) ^ 2 * (6 * c ^ 2 * (k + 1) ^ 2 + 2 * s + 2 * c * (k + 1) + 18) := hv
    _ = 1 + 6 * c ^ 2 * ((k + 1) ^ 2 * (k + 1) ^ 2) + 2 * ((k + 1) ^ 2 * s) +
        2 * c * ((k + 1) ^ 2 * (k + 1)) + 18 * (k + 1) ^ 2 := by ring
    _ ≤ 1 + 6 * c ^ 2 * (k + 1) ^ 4 + 2 * ((k + 1) ^ 4 * (s + 1)) +
        2 * c * (k + 1) ^ 4 + 18 * (k + 1) ^ 4 := by
        rw [hsq]
        gcongr
        exact Nat.le_succ s
    _ = 1 + (6 * c ^ 2 + 2 * c + 18) * (k + 1) ^ 4 + 2 * ((k + 1) ^ 4 * (s + 1)) := by ring
    _ ≤ 1 + (6 * c ^ 2 + 2 * c + 18) * ((k + 1) ^ 4 * (s + 1)) +
        2 * ((k + 1) ^ 4 * (s + 1)) := by gcongr
    _ = 1 + (6 * c ^ 2 + 2 * c + 20) * ((k + 1) ^ 4 * (s + 1)) := by ring

private theorem size_fValidTree_le {n s k : ℕ} (hk : 2 ≤ k) :
    (fValidTree (K := K) (n := n) (s := s) hk).size ≤
      6 * (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 79 * (k + 1) ^ 4 * (s + 1) + 7 := by
  dsimp only [fValidTree, fHasSplit, fHasParent]
  rw [size_fMul, size_fMul, size_fMul]
  have hv1 := size_fValidTree_v1_le (K := K) (n := n) (s := s) (k := k)
  have hv2 := size_fAct_le (K := K) (n := n) (s := s) (rootInt hk)
  have hv3 := size_fProd_atMostOne_and_eqBool_le (K := K) (n := n) (s := s)
    (α := fun I => ChildSplit k I) 1 (fun I => I) (fun _ t => .inl t.val)
    (card_nonUnitInt_le k) (fun I => by simpa using card_childSplit_le k I)
  have hv4 := size_fProd_atMostOne_and_eqBool_le (K := K) (n := n) (s := s)
    (α := fun I : {I : NonUnitInt k // I ≠ rootInt hk} => ParentSplit k I.val)
    2 Subtype.val (fun _ t => .inl t.val)
    ((Fintype.card_subtype_le _).trans (card_nonUnitInt_le k))
    (fun I => card_parentSplit_le k I.val)
  have hsY : s ≤ (k + 1) ^ 4 * (s + 1) := by
    calc s ≤ 1 * (s + 1) := by omega
      _ ≤ (k + 1) ^ 4 * (s + 1) := by
          gcongr
          exact Nat.one_le_pow 4 (k + 1) (by omega)
  have hX : 6 * ((k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1)) =
      6 * (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by ring
  have hY : 79 * ((k + 1) ^ 4 * (s + 1)) = 79 * (k + 1) ^ 4 * (s + 1) := by ring
  omega

private theorem size_splitWt_le {n s k : ℕ} (p : Program (arithSignature K) n s) :
    (fProd (splitFactor p (k := k))).size ≤
      1 + 8 * (k + 1) ^ 4 * (s + 1) + 12 * (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by
  have hcf : ∀ (w' : Wire n s) (a b : Fin (k + 1)) (hab : a.val < b.val),
      (fChildFactor p w' a b hab).size ≤ 1 + 3 * s + 3 * n := by
    intro w' a b hab
    dsimp only [fChildFactor]
    by_cases h2 : a.val + 2 ≤ b.val
    · rw [dite_eq_left h2]
      have h := size_fSum_le (B := 2)
        (fun g : Fin s =>
          fMul (fConst (mulCoeff p w' g)) (fBoolVar (n := n) (.inr (⟨(a, b), h2⟩, g))))
        (fun _ => by simp only [size_fMul, size_fConst, fBoolVar, size_fVar]; omega)
      simp only [Fintype.card_fin] at h
      omega
    · rw [dite_eq_right h2]
      have h := size_fLinWire_le (m := Fintype.card (BoolIdx s k)) p w'
      omega
  have hsplitWt : (fProd (splitFactor p (k := k))).size ≤
      1 + (k + 1) ^ 3 * (7 + s * (6 * s + 6 * n + 5) + 1) := by
    have h := size_fProd_le (B := 7 + s * (6 * s + 6 * n + 5)) (splitFactor p (k := k)) fun t => by
      dsimp only [splitFactor]
      rw [size_fAdd, size_fOneSub, size_fMul]
      have hfv : (fBoolVar (K := K) (n := n) (s := s) (.inl t)).size = 0 := rfl
      have hinner := size_fSum_le (B := 6 * s + 6 * n + 4)
        (fun g : Fin s =>
          fMul (fBoolVar (.inr (⟨(t.val.1, t.val.2.2),
            by dsimp only; have _h1 := t.property.1; have _h2 := t.property.2; omega⟩, g)))
            (fMul (fChildFactor p (mulLhs p g) t.val.1 t.val.2.1 t.property.1)
                  (fChildFactor p (mulRhs p g) t.val.2.1 t.val.2.2 t.property.2)))
        (fun g => by
          rw [size_fMul, size_fMul, fBoolVar, size_fVar]
          have h1 := hcf (mulLhs p g) t.val.1 t.val.2.1 t.property.1
          have h2 := hcf (mulRhs p g) t.val.2.1 t.val.2.2 t.property.2
          omega)
      simp only [Fintype.card_fin] at hinner
      have heq5 : 6 * s + 6 * n + 4 + 1 = 6 * s + 6 * n + 5 := by omega
      rw [heq5] at hinner
      omega
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_splitIdx_le k)) 1)
  have h34 : (k + 1) ^ 3 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h34s : (k + 1) ^ 3 ≤ (k + 1) ^ 4 * (s + 1) :=
    h34.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos s))
  have hs12 : s * (6 * s + 6 * n + 5) ≤ 12 * (s + 1) ^ 2 * (n + 1) := by
    have ha : 6 * s + 6 * n + 5 ≤ 12 * (s + 1) * (n + 1) := by nlinarith
    calc s * (6 * s + 6 * n + 5) ≤ (s + 1) * (12 * (s + 1) * (n + 1)) := by
          gcongr
          exact Nat.le_succ s
      _ = 12 * (s + 1) ^ 2 * (n + 1) := by ring
  calc (fProd (splitFactor p (k := k))).size
      ≤ 1 + (k + 1) ^ 3 * (7 + s * (6 * s + 6 * n + 5) + 1) := hsplitWt
    _ = 1 + 8 * (k + 1) ^ 3 + (k + 1) ^ 3 * (s * (6 * s + 6 * n + 5)) := by ring
    _ ≤ 1 + 8 * ((k + 1) ^ 4 * (s + 1)) +
          (k + 1) ^ 4 * (12 * (s + 1) ^ 2 * (n + 1)) := by gcongr
    _ = 1 + 8 * (k + 1) ^ 4 * (s + 1) + 12 * (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by ring

private theorem size_fDegreeK_le {n s k : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (hk : 2 ≤ k) :
    (fDegreeK p w hk).size ≤
      60 * (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 50 * (k + 1) ^ 4 * (s + 1) + 50 := by
  have hrootWt : (fSum fun g : Fin s =>
      fMul (fConst (mulCoeff p w g)) (fBoolVar (n := n) (.inr (rootInt hk, g)))).size ≤
      1 + 3 * s := by
    have h := size_fSum_le (B := 2)
      (fun g : Fin s => fMul (fConst (mulCoeff p w g)) (fBoolVar (n := n) (.inr (rootInt hk, g))))
      (fun _ => by simp only [size_fMul, size_fConst, fBoolVar, size_fVar]; omega)
    simp only [Fintype.card_fin] at h
    omega
  dsimp only [fDegreeK]
  rw [size_fMul, size_fMul]
  have hv := size_fValidTree_le (K := K) (n := n) (s := s) hk
  have hsp := size_splitWt_le p (k := k)
  have h1p : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow 4 (k + 1) (by omega)
  have hYX : (k + 1) ^ 4 * (s + 1) ≤ (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by
    calc (k + 1) ^ 4 * (s + 1) = (k + 1) ^ 4 * (s + 1) * 1 := by ring
      _ ≤ (k + 1) ^ 4 * ((s + 1) * (s + 1)) * (n + 1) := by
          gcongr
          · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
          · exact Nat.succ_pos n
      _ = (k + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by ring
  nlinarith

/-! ### Part 6: Padding Boolean sums across `k = 0..d` and full `VNP` formula witness -/

private def padFormula {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (F : Formula (arithSignature K) (n + m₁)) :
    Formula (arithSignature K) (n + m₂) :=
  let liftF : Formula (arithSignature K) (n + m₂) :=
    F.rename fun i => Fin.castLE (Nat.add_le_add_left h n) i
  let zeros : Formula (arithSignature K) (n + m₂) :=
    fProdFin fun j : Fin (m₂ - m₁) =>
      fOneSub (fVar (Fin.natAdd n ⟨m₁ + j.val, by have := j.isLt; omega⟩))
  fMul liftF zeros

private theorem size_padFormula_le {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (F : Formula (arithSignature K) (n + m₁)) :
    (padFormula h F).size ≤ F.size + 5 * (m₂ - m₁) + 2 := by
  dsimp only [padFormula]
  rw [size_fMul, Formula.size_rename]
  have hz := size_fProdFin_le (B := 4)
    (fun j : Fin (m₂ - m₁) =>
      fOneSub (fVar (K := K) (N := n + m₂) (Fin.natAdd n ⟨m₁ + j.val, by have := j.isLt; omega⟩)))
    (fun _ => by rw [size_fOneSub, size_fVar])
  omega

private theorem fEval_padZeros {n m₁ m₂ : ℕ} (hsplit : m₂ = m₁ + (m₂ - m₁))
    (e₁ : Fin m₁ → Bool) (e₂ : Fin (m₂ - m₁) → Bool) :
    fEval (C : K → MvPolynomial (Fin n) K)
      (Fin.append X fun i => C (bif Fin.append e₁ e₂ (finCongr hsplit i) then 1 else 0))
      (fProdFin fun j : Fin (m₂ - m₁) =>
        fOneSub (fVar (Fin.natAdd n ⟨m₁ + j.val, by have := j.isLt; omega⟩))) =
      if e₂ = fun _ => false then 1 else 0 := by
  rw [fEval_prodFin]
  by_cases he₂ : e₂ = fun _ => false
  · rw [ite_eq_left he₂]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [fEval_oneSub, fEval_var, Fin.append_right]
    have hcast : finCongr hsplit ⟨m₁ + j.val, by omega⟩ = Fin.natAdd m₁ j := Fin.ext rfl
    rw [hcast, Fin.append_right, he₂]
    simp
  · rw [ite_eq_right he₂]
    have hex : ∃ j : Fin (m₂ - m₁), e₂ j = true := by
      by_contra hall
      push Not at hall
      exact he₂ (funext fun j => Bool.eq_false_iff.mpr (hall j))
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [fEval_oneSub, fEval_var, Fin.append_right]
    have hcast : finCongr hsplit ⟨m₁ + j₀.val, by omega⟩ = Fin.natAdd m₁ j₀ := Fin.ext rfl
    rw [hcast, Fin.append_right, hj₀]
    simp

private theorem booleanSum_padFormula {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (F : Formula (arithSignature K) (n + m₁)) :
    booleanSum m₂ (fEval (C : K → MvPolynomial (Fin (n + m₂)) K) X (padFormula h F)) =
      booleanSum m₁ (fEval (C : K → MvPolynomial (Fin (n + m₁)) K) X F) := by
  dsimp only [booleanSum]
  simp_rw [projection_booleanAssignment_fEval]
  have hsplit : m₂ = m₁ + (m₂ - m₁) := by omega
  let eqv : (Fin m₂ → Bool) ≃ (Fin m₁ → Bool) × (Fin (m₂ - m₁) → Bool) :=
    (Equiv.arrowCongr (finCongr hsplit) (Equiv.refl Bool)).trans (finAddEquivProd m₁ (m₂ - m₁))
  have heqv_symm : ∀ e₁ e₂ i, eqv.symm (e₁, e₂) i = Fin.append e₁ e₂ (finCongr hsplit i) :=
    fun _ _ _ => rfl
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_eq_single (fun _ : Fin (m₂ - m₁) => false)]
  · dsimp only [padFormula]
    simp_rw [heqv_symm]
    rw [fEval_mul, fEval_padZeros hsplit e₁ (fun _ => false), ite_eq_left rfl, mul_one, fEval,
      Formula.eval_rename]
    congr 1
    funext i
    induction i using Fin.addCases with
    | left x =>
      have hcast : Fin.castLE (Nat.add_le_add_left h n) (Fin.castAdd m₁ x) = Fin.castAdd m₂ x :=
        Fin.ext rfl
      simp only [Function.comp_apply, hcast, Fin.append_left]
    | right y =>
      have hcast : Fin.castLE (Nat.add_le_add_left h n) (Fin.natAdd n y) =
          Fin.natAdd n (Fin.castLE h y) := Fin.ext rfl
      have hcast2 : finCongr hsplit (Fin.castLE h y) = Fin.castAdd (m₂ - m₁) y := Fin.ext rfl
      simp only [Function.comp_apply, hcast, Fin.append_right, hcast2, Fin.append_left]
  · intro e₂ _ hne
    dsimp only [padFormula]
    simp_rw [heqv_symm]
    rw [fEval_mul, fEval_padZeros hsplit e₁ e₂, ite_eq_right hne, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem card_boolIdx_le_bound {s d : ℕ} (k : Fin (d + 1)) :
    Fintype.card (BoolIdx s k.val) ≤ (d + 1) ^ 3 + (d + 1) ^ 2 * s := by
  have hk : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
  exact (card_boolIdx_le s k.val).trans (Nat.add_le_add
    (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 3)
    (Nat.mul_le_mul_right s (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 2)))

private noncomputable def circuitDegreeTerm {n s : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (d : ℕ) (k : Fin (d + 1)) :
    Formula (arithSignature K) (n + ((d + 1) ^ 3 + (d + 1) ^ 2 * s)) :=
  if hk0 : k.val = 0 then
    padFormula (Nat.zero_le _) (fConst (constVal p w))
  else if hk1 : k.val = 1 then
    padFormula (Nat.zero_le _) (fLinWire (m := 0) p w)
  else
    padFormula (card_boolIdx_le_bound k) (fDegreeK p w (by omega))

private theorem size_circuitDegreeTerm_le {n s d : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (k : Fin (d + 1)) :
    (circuitDegreeTerm p w d k).size ≤
      60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) +
      50 * (d + 1) ^ 4 * (s + 1) + 5 * ((d + 1) ^ 3 + (d + 1) ^ 2 * s) + 60 := by
  let M := (d + 1) ^ 3 + (d + 1) ^ 2 * s
  have hkle : k.val + 1 ≤ d + 1 := k.isLt
  dsimp only [circuitDegreeTerm]
  by_cases hk0 : k.val = 0
  · rw [dite_eq_left hk0]
    have h := size_padFormula_le (Nat.zero_le M) (fConst (K := K) (N := n + 0) (constVal p w))
    rw [size_fConst, Nat.sub_zero] at h
    omega
  · rw [dite_eq_right hk0]
    by_cases hk1 : k.val = 1
    · rw [dite_eq_left hk1]
      have h := size_padFormula_le (Nat.zero_le M) (fLinWire (m := 0) p w)
      rw [Nat.sub_zero] at h
      have hl := size_fLinWire_le (m := 0) p w
      have h1 : 1 ≤ (d + 1) ^ 4 := Nat.one_le_pow 4 (d + 1) (by omega)
      have h2 : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow 2 (s + 1) (by omega)
      have h3 : 3 * n ≤ 60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by
        calc 3 * n ≤ 60 * (n + 1) := by omega
          _ = 60 * 1 * 1 * (n + 1) := by ring
          _ ≤ 60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by gcongr
      omega
    · rw [dite_eq_right hk1]
      have h := size_padFormula_le (card_boolIdx_le_bound (s := s) k) (fDegreeK p w (by omega))
      have hd2 := size_fDegreeK_le p w (by omega : 2 ≤ k.val)
      have hp4 : (k.val + 1) ^ 4 ≤ (d + 1) ^ 4 := Nat.pow_le_pow_left hkle 4
      have hsub : M - Fintype.card (BoolIdx s k.val) ≤ M := Nat.sub_le _ _
      have ha : 60 * (k.val + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) ≤
          60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) := by gcongr
      have hb : 50 * (k.val + 1) ^ 4 * (s + 1) ≤ 50 * (d + 1) ^ 4 * (s + 1) := by gcongr
      omega

private theorem size_fSumFin_circuitDegreeTerm_le {n s d : ℕ}
    (p : Program (arithSignature K) n s) (w : Wire n s) :
    (fSumFin (circuitDegreeTerm p w d)).size ≤
      70 * (d + 1) ^ 5 * (s + 1) ^ 2 * (n + 1) +
      60 * (d + 1) ^ 5 * (s + 1) + 100 * (d + 1) ^ 2 + 100 := by
  let M := (d + 1) ^ 3 + (d + 1) ^ 2 * s
  have hF := size_fSumFin_le (circuitDegreeTerm p w d) (size_circuitDegreeTerm_le p w)
  have hM_le : 5 * M ≤ 5 * (d + 1) ^ 4 * (s + 1) := by
    have h1 : (d + 1) ^ 3 ≤ (d + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : (d + 1) ^ 2 ≤ (d + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc 5 * M = 5 * ((d + 1) ^ 3 + (d + 1) ^ 2 * s) := rfl
      _ ≤ 5 * ((d + 1) ^ 4 + (d + 1) ^ 4 * s) := by gcongr
      _ = 5 * (d + 1) ^ 4 * (s + 1) := by ring
  have hlin : (d + 1) * 61 ≤ 100 * (d + 1) ^ 2 := by
    calc (d + 1) * 61 ≤ (d + 1) * (100 * (d + 1)) := by
          gcongr
          omega
      _ = 100 * (d + 1) ^ 2 := by ring
  have hstep1 : 1 + (d + 1) *
      (60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 50 * (d + 1) ^ 4 * (s + 1) + 5 * M + 60 + 1) ≤
      1 + (d + 1) *
      (60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 55 * (d + 1) ^ 4 * (s + 1) + 61) := by
    refine Nat.add_le_add_left (Nat.mul_le_mul_left (d + 1) ?_) 1
    have : 50 * (d + 1) ^ 4 * (s + 1) + 5 * (d + 1) ^ 4 * (s + 1) =
        55 * (d + 1) ^ 4 * (s + 1) := by ring
    omega
  have hstep2 : 1 + (d + 1) *
      (60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 55 * (d + 1) ^ 4 * (s + 1) + 61) =
      60 * (d + 1) ^ 5 * (s + 1) ^ 2 * (n + 1) +
      55 * (d + 1) ^ 5 * (s + 1) + (d + 1) * 61 + 1 := by ring
  have h60 : 60 * (d + 1) ^ 5 * (s + 1) ^ 2 * (n + 1) ≤
      70 * (d + 1) ^ 5 * (s + 1) ^ 2 * (n + 1) := by
    gcongr
    norm_num
  have h55 : 55 * (d + 1) ^ 5 * (s + 1) ≤ 60 * (d + 1) ^ 5 * (s + 1) := by
    gcongr
    norm_num
  calc (fSumFin (circuitDegreeTerm p w d)).size
      ≤ 1 + (d + 1) *
          (60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 50 * (d + 1) ^ 4 * (s + 1) +
            5 * M + 60 + 1) := hF
    _ ≤ 1 + (d + 1) *
          (60 * (d + 1) ^ 4 * (s + 1) ^ 2 * (n + 1) + 55 * (d + 1) ^ 4 * (s + 1) + 61) := hstep1
    _ = 60 * (d + 1) ^ 5 * (s + 1) ^ 2 * (n + 1) +
          55 * (d + 1) ^ 5 * (s + 1) + (d + 1) * 61 + 1 := hstep2
    _ ≤ 70 * (d + 1) ^ 5 * (s + 1) ^ 2 * (n + 1) +
          60 * (d + 1) ^ 5 * (s + 1) + 100 * (d + 1) ^ 2 + 100 := by omega

private theorem booleanSum_circuitDegreeTerm {n s d : ℕ} (p : Program (arithSignature K) n s)
    (w : Wire n s) (k : Fin (d + 1)) :
    booleanSum ((d + 1) ^ 3 + (d + 1) ^ 2 * s)
        (fEval (C : K → MvPolynomial (Fin (n + ((d + 1) ^ 3 + (d + 1) ^ 2 * s))) K) X
          (circuitDegreeTerm p w d k)) =
      MvPolynomial.homogeneousComponent k.val (wireVal p w) := by
  dsimp only [circuitDegreeTerm]
  by_cases hk0 : k.val = 0
  · rw [dite_eq_left hk0, booleanSum_padFormula, booleanSum_zero, fEval_const, hk0,
      MvPolynomial.homogeneousComponent_zero, constVal]
  · rw [dite_eq_right hk0]
    by_cases hk1 : k.val = 1
    · rw [dite_eq_left hk1, booleanSum_padFormula, booleanSum_zero, hk1,
        fLinWire, fEval_fSum, homogeneousComponent_one_wireVal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fEval_mul, fEval_const, fEval_var]
      rfl
    · rw [dite_eq_right hk1, booleanSum_padFormula]
      exact booleanSum_fDegreeK p w (by omega)

/-- **Circuit-to-Boolean-sum-of-formulas conversion:** over every commutative ring `K`, any
arithmetic circuit `c : Circuit (arithSignature K) n 1` computing a formal polynomial of total
degree at most `d` equals `booleanSum m (F.eval (arithInterpretationWith K C) X)` for a formula
`F` with `m ≤ (d + 1) ^ 3 + (d + 1) ^ 2 * c.size` Boolean variables and explicitly polynomially
bounded size `F.size`. -/
theorem exists_booleanSum_formula_of_circuit {n d : ℕ}
    (c : Circuit (arithSignature K) n 1) (hd : (c.polynomial 0).totalDegree ≤ d) :
    ∃ (m : ℕ) (F : Formula (arithSignature K) (n + m)),
      m ≤ (d + 1) ^ 3 + (d + 1) ^ 2 * c.size ∧
      F.size ≤ 70 * (d + 1) ^ 5 * (c.size + 1) ^ 2 * (n + 1) +
        60 * (d + 1) ^ 5 * (c.size + 1) + 100 * (d + 1) ^ 2 + 100 ∧
      booleanSum m (F.eval (arithInterpretationWith K C) X) = c.polynomial 0 := by
  refine ⟨(d + 1) ^ 3 + (d + 1) ^ 2 * c.size, fSumFin (circuitDegreeTerm c.program (c.outputs 0) d),
    le_rfl, size_fSumFin_circuitDegreeTerm_le c.program (c.outputs 0), ?_⟩
  change booleanSum _ (fEval (C : K → MvPolynomial (Fin _) K) X (fSumFin _)) = _
  rw [fEval_sumFin, booleanSum_finset_sum]
  simp_rw [booleanSum_circuitDegreeTerm]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
      MvPolynomial.homogeneousComponent k (wireVal c.program (c.outputs 0))) (d + 1)]
  exact sum_homogeneousComponent_of_totalDegree_le hd

/-- **Formula witnesses for `VNP`:** over every commutative ring `K`, every family `f ∈ VNP K` is
the Boolean sum of polynomially bounded arithmetic formulas. -/
theorem exists_booleanSum_formula_of_mem_VNP {f : PolynomialFamily K} (hf : f ∈ VNP K) :
    ∃ (M S : ℕ → ℕ) (F : ∀ n, Formula (arithSignature K) (f.vars n + M n)),
      PolynomiallyBounded M ∧ PolynomiallyBounded S ∧
      (∀ n, (F n).size ≤ S n) ∧
      (∀ n, f.poly n = booleanSum (M n) ((F n).eval (arithInterpretationWith K C) X)) := by
  obtain ⟨m, g, ⟨⟨hgvars, hgdeg⟩, c, hcsize, hcg⟩, hfg⟩ := hf
  have hdeg_c : ∀ n, ((c n).polynomial 0).totalDegree ≤ (g n).totalDegree := fun n => by
    rw [hcg n]
  choose k F hk_le hF_size hF_sum using
    fun n => exists_booleanSum_formula_of_circuit (c n) (hdeg_c n)
  let F' : ∀ n, Formula (arithSignature K) (f.vars n + (m n + k n)) :=
    fun n => (F n).rename (Fin.cast (Nat.add_assoc (f.vars n) (m n) (k n)))
  let M : ℕ → ℕ := fun n => m n + k n
  let S : ℕ → ℕ := fun n =>
    70 * ((g n).totalDegree + 1) ^ 5 * ((c n).size + 1) ^ 2 * ((f.vars n + m n) + 1) +
      60 * ((g n).totalDegree + 1) ^ 5 * ((c n).size + 1) +
      100 * ((g n).totalDegree + 1) ^ 2 + 100
  have hm_pb : PolynomiallyBounded m :=
    hgvars.mono_of_le fun n => Nat.le_add_left (m n) (f.vars n)
  have hd1_pb : PolynomiallyBounded (fun n => (g n).totalDegree + 1) :=
    hgdeg.add (PolynomiallyBounded.const 1)
  have hc1_pb : PolynomiallyBounded (fun n => (c n).size + 1) :=
    hcsize.add (PolynomiallyBounded.const 1)
  have hv1_pb : PolynomiallyBounded (fun n => (f.vars n + m n) + 1) :=
    hgvars.add (PolynomiallyBounded.const 1)
  have hk_pb : PolynomiallyBounded k :=
    ((hd1_pb.pow 3).add ((hd1_pb.pow 2).mul hcsize)).mono_of_le hk_le
  have hM_pb : PolynomiallyBounded M := hm_pb.add hk_pb
  have hS_pb : PolynomiallyBounded S :=
    ((((((PolynomiallyBounded.const 70).mul (hd1_pb.pow 5)).mul (hc1_pb.pow 2)).mul hv1_pb).add
      (((PolynomiallyBounded.const 60).mul (hd1_pb.pow 5)).mul hc1_pb)).add
      ((PolynomiallyBounded.const 100).mul (hd1_pb.pow 2))).add (PolynomiallyBounded.const 100)
  refine ⟨M, S, F', hM_pb, hS_pb, fun n => ?_, fun n => ?_⟩
  · dsimp only [F']
    rw [Formula.size_rename]
    exact hF_size n
  · have hcg' : (c n).polynomial 0 = g n := hcg n
    rw [hfg n, ← hcg', ← hF_sum n, booleanSum_add]
    congr 1
    let φ : Homomorphism
        (arithInterpretationWith K (C : K → MvPolynomial (Fin ((f.vars n + m n) + k n)) K))
        (arithInterpretationWith K (C : K → MvPolynomial (Fin (f.vars n + (m n + k n))) K)) :=
      ⟨projection (fun i => Sum.inl (Fin.cast (Nat.add_assoc (f.vars n) (m n) (k n)) i)),
        fun op _ => by cases op <;> simp [arithInterpretationWith]⟩
    have hmap := (F n).map_eval φ X
    dsimp only [F']
    rw [Formula.eval_rename]
    refine hmap.trans ?_
    congr 1
    funext i
    simp [φ, projection_X]

/-- **Permanent-projection witnesses for `VNP`:** over every commutative ring `K`, every family
`f ∈ VNP K` is the Boolean sum of polynomially bounded projections of the generic permanent. -/
theorem exists_booleanSum_isProjection_permanent_of_mem_VNP {f : PolynomialFamily K}
    (hf : f ∈ VNP K) :
    ∃ (M D : ℕ → ℕ) (Q : ∀ n, MvPolynomial (Fin (f.vars n + M n)) K),
      PolynomiallyBounded M ∧ PolynomiallyBounded D ∧
      (∀ n, IsProjection (Q n) (genericMatrix K (D n)).permanent) ∧
      (∀ n, f.poly n = booleanSum (M n) (Q n)) := by
  obtain ⟨M, S, F, hM, hS, hFsize, hFsum⟩ := exists_booleanSum_formula_of_mem_VNP hf
  refine ⟨M, fun n => S n + 1, fun n => (F n).eval (arithInterpretationWith K C) X,
    hM, hS.add (PolynomiallyBounded.const 1), fun n => ?_, hFsum⟩
  exact isProjection_permanent_mono (Nat.add_le_add_right (hFsize n) 1) (F n).isProjection_permanent

end Cslib.Circuits.Arithmetic
