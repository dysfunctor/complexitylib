/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Baby-Step/Giant-Step Polynomial Evaluation

Scheme-agnostic baby-step/giant-step (BSGS) polynomial evaluation tables, algebraic correctness,
and a generic relational invariant over arbitrary rings (background: [PatersonStockmeyer1973]
§3.2, using balanced binary giant-step recombination as the variant implemented here):

1. **Operation-parameterized evaluator (`polyEvalBSGSWith`)**: descending `List` tables of
   baby-step powers (`babyOf`, each `j ≥ 2` built via balanced split
   `⌊j / 2⌋ + (j - ⌊j / 2⌋)`) and giant-step powers (`gs`, each built by squaring), linear
   chunk evaluation (`chunkOf`, skipping zero coefficients), and balanced binary tree
   recombination (`treeOf`).
2. **Algebraic evaluation (`evalPolyBSGS`, `evalPolyBSGS_eq_eval`, `sum_range_zsmul_eq_eval₂`)**:
   instantiates `polyEvalBSGSWith` over any `CommSemiring R` with decidable equality and relates
   truncated `S`-scaled sums to `Polynomial.eval₂`.
3. **Relational invariant (`polyEvalBSGSWith_rel`)**: relates two instantiations of
   `polyEvalBSGSWith` over any `[Ring R]` with tight structural guards on `k`, `r`, and `c`.

## Main definitions

* `Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith`: exposed operation-parameterized BSGS
  evaluator shared across algebraic evaluation, homomorphic evaluators, and worst-case `ℕ` noise
  tracking.
* `Cslib.ForMathlib.Polynomial.BSGS.evalPolyBSGS`: algebraic BSGS evaluation of
  `f : Polynomial R`.

## Main results

* `Cslib.ForMathlib.Polynomial.BSGS.evalPolyBSGS_eq_eval`: `evalPolyBSGS k r f x = f.eval x`
  for any `CommSemiring R`, `k r : ℕ`, and `f : Polynomial R` supported below `k * 2 ^ r`.
* `Cslib.ForMathlib.Polynomial.BSGS.polyEvalBSGSWith_rel`: generic relational invariant for
  `polyEvalBSGSWith` over any `[Ring R]`.

## References

Background reference only:

* [M. S. Paterson and L. J. Stockmeyer, *On the Number of Nonscalar Multiplications Necessary to
  Evaluate Polynomials*][PatersonStockmeyer1973], SIAM Journal on Computing, vol. 2, no. 1,
  pp. 60--66, 1973.
-/

public section

namespace Cslib.ForMathlib.Polynomial.BSGS

/-- Descending table `[x ^ n, …, x ^ 1, x ^ 0]` of baby-step powers, computing each `j ≥ 2` as
`mul x ^ ⌊j / 2⌋ x ^ (j - ⌊j / 2⌋)`. -/
@[expose] def polyEvalBSGSWith.babyOf {α : Type*} (mul : α → α → α) (one x : α) : ℕ → List α :=
  Nat.rec [one] fun n ih =>
    Nat.casesOn n [x, one] fun n' =>
      let m := (n' + 2) / 2
      let m' := (n' + 2) - m
      mul (ih.getD (n' + 1 - m) one) (ih.getD (n' + 1 - m') one) :: ih

/-- Descending table `[xk ^ (2 ^ (r' - 1)), …, xk ^ 2, xk]` of giant-step powers (`[]` for
`r' = 0`). -/
@[expose] def polyEvalBSGSWith.gs {α : Type*} (mul : α → α → α) (xk : α) : ℕ → List α :=
  Nat.rec [] fun r' ih =>
    Nat.casesOn r' [xk] fun _ =>
      let p := ih.headD xk
      mul p p :: ih

/-- Evaluates one baby-step chunk
`∑ j < m, cs (base + j) • baby.getD (baby.length - 1 - j) zero`, skipping zero coefficients. -/
@[expose] def polyEvalBSGSWith.chunkOf {S α : Type*} [Zero S] [DecidableEq S]
    (add : α → α → α) (scale : S → α → α) (zero : α)
    (cs : ℕ → S) (baby : List α) (base : ℕ) : ℕ → α :=
  Nat.rec zero fun j rest =>
    let c := cs (base + j)
    if c = 0 then rest else add rest (scale c (baby.getD (baby.length - 1 - j) zero))

/-- Binary giant-step evaluation tree combining `2 ^ r'` baby-step chunks from `offset`. -/
@[expose] def polyEvalBSGSWith.treeOf {α : Type*} (add mul : α → α → α)
    (chunk : ℕ → α) (g : List α) : ℕ → ℕ → α :=
  Nat.rec chunk fun r' ih offset =>
    let lo := ih offset
    let hi := ih (offset + 2 ^ r')
    add lo (mul (g.getD (g.length - 1 - r') lo) hi)

/-- Operation-parameterized BSGS polynomial evaluator using the single shared `Nat.rec` helpers
`polyEvalBSGSWith.{babyOf,gs,chunkOf,treeOf}` across algebraic evaluation, homomorphic
evaluation, and worst-case `ℕ` noise tracking. -/
@[expose] def polyEvalBSGSWith {S α : Type*} [Zero S] [DecidableEq S]
    (add mul : α → α → α) (scale : S → α → α) (zero one : α)
    (k r : ℕ) (cs : ℕ → S) (x : α) : α :=
  if k = 0 then zero
  else if r = 0 then
    polyEvalBSGSWith.chunkOf add scale zero cs (polyEvalBSGSWith.babyOf mul one x (k - 1)) 0 k
  else
    let baby := polyEvalBSGSWith.babyOf mul one x k
    polyEvalBSGSWith.treeOf add mul
      (fun offset => polyEvalBSGSWith.chunkOf add scale zero cs baby (offset * k) k)
      (polyEvalBSGSWith.gs mul (baby.getD 0 one) r) r 0

private theorem babyTableWith_zero {α : Type*} (mul : α → α → α) (one x : α) :
    polyEvalBSGSWith.babyOf mul one x 0 = [one] := rfl

private theorem babyTableWith_one {α : Type*} (mul : α → α → α) (one x : α) :
    polyEvalBSGSWith.babyOf mul one x 1 = [x, one] := rfl

private theorem babyTableWith_add_two {α : Type*} (mul : α → α → α) (one x : α) (n : ℕ) :
    polyEvalBSGSWith.babyOf mul one x (n + 2) =
      let prev := polyEvalBSGSWith.babyOf mul one x (n + 1)
      let m := (n + 2) / 2
      let m' := (n + 2) - m
      mul (prev.getD (n + 1 - m) one) (prev.getD (n + 1 - m') one) :: prev := rfl

private theorem length_babyTableWith {α : Type*} (mul : α → α → α) (one x : α) :
    ∀ n : ℕ, (polyEvalBSGSWith.babyOf mul one x n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [babyTableWith_add_two, List.length_cons, length_babyTableWith mul one x (n + 1)]

private theorem giantTableWith_one {α : Type*} (mul : α → α → α) (xk : α) :
    polyEvalBSGSWith.gs mul xk 1 = [xk] := rfl

private theorem giantTableWith_add_two {α : Type*} (mul : α → α → α) (xk : α) (r : ℕ) :
    polyEvalBSGSWith.gs mul xk (r + 2) =
      let prev := polyEvalBSGSWith.gs mul xk (r + 1)
      let p := prev.headD xk
      mul p p :: prev := rfl

private theorem length_giantTableWith {α : Type*} (mul : α → α → α) (xk : α) :
    ∀ r : ℕ, (polyEvalBSGSWith.gs mul xk r).length = r
  | 0 => rfl
  | 1 => rfl
  | r + 2 => by
    rw [giantTableWith_add_two, List.length_cons, length_giantTableWith mul xk (r + 1)]

private theorem evalBabyChunkWith_zero {S α : Type*} [Zero S] [DecidableEq S]
    (add : α → α → α) (scale : S → α → α) (zero : α)
    (cs : ℕ → S) (baby : List α) (base : ℕ) :
    polyEvalBSGSWith.chunkOf add scale zero cs baby base 0 = zero := rfl

private theorem evalBabyChunkWith_succ {S α : Type*} [Zero S] [DecidableEq S]
    (add : α → α → α) (scale : S → α → α) (zero : α)
    (cs : ℕ → S) (baby : List α) (base j : ℕ) :
    polyEvalBSGSWith.chunkOf add scale zero cs baby base (j + 1) =
      let rest := polyEvalBSGSWith.chunkOf add scale zero cs baby base j
      let c := cs (base + j)
      if c = 0 then rest else add rest (scale c (baby.getD (baby.length - 1 - j) zero)) := rfl

private theorem evalGiantTreeWith_zero {α : Type*} (add mul : α → α → α)
    (chunk : ℕ → α) (gs : List α) (offset : ℕ) :
    polyEvalBSGSWith.treeOf add mul chunk gs 0 offset = chunk offset := rfl

private theorem evalGiantTreeWith_succ {α : Type*} (add mul : α → α → α)
    (chunk : ℕ → α) (gs : List α) (r' offset : ℕ) :
    polyEvalBSGSWith.treeOf add mul chunk gs (r' + 1) offset =
      let lo := polyEvalBSGSWith.treeOf add mul chunk gs r' offset
      let hi := polyEvalBSGSWith.treeOf add mul chunk gs r' (offset + 2 ^ r')
      add lo (mul (gs.getD (gs.length - 1 - r') lo) hi) := rfl

private theorem polyEvalBSGSWith_r_zero {S α : Type*} [Zero S] [DecidableEq S]
    (add mul : α → α → α) (scale : S → α → α) (zero one : α)
    {k : ℕ} (hk : k ≠ 0) (cs : ℕ → S) (x : α) :
    polyEvalBSGSWith add mul scale zero one k 0 cs x =
      polyEvalBSGSWith.chunkOf add scale zero cs
        (polyEvalBSGSWith.babyOf mul one x (k - 1)) 0 k := by
  simp only [polyEvalBSGSWith, hk, ↓reduceIte]

private theorem polyEvalBSGSWith_r_pos {S α : Type*} [Zero S] [DecidableEq S]
    (add mul : α → α → α) (scale : S → α → α) (zero one : α)
    {k r : ℕ} (hk : k ≠ 0) (hr : r ≠ 0) (cs : ℕ → S) (x : α) :
    polyEvalBSGSWith add mul scale zero one k r cs x =
      let baby := polyEvalBSGSWith.babyOf mul one x k
      let gs := polyEvalBSGSWith.gs mul (baby.getD 0 one) r
      let chunk := fun offset =>
        polyEvalBSGSWith.chunkOf add scale zero cs baby (offset * k) k
      polyEvalBSGSWith.treeOf add mul chunk gs r 0 := by
  simp only [polyEvalBSGSWith, hk, hr, ↓reduceIte]

private theorem babyTableWith_rel {α β : Type*} {P : ℕ → α → β → Prop}
    (mul₁ : α → α → α) (mul₂ : β → β → β) (one₁ : α) (one₂ : β) (x₁ : α) (x₂ : β)
    (h0 : P 0 one₁ one₂) (h1 : P 1 x₁ x₂)
    (hmul : ∀ i j a₁ a₂ b₁ b₂, 1 ≤ i → 1 ≤ j →
      P i a₁ a₂ → P j b₁ b₂ → P (i + j) (mul₁ a₁ b₁) (mul₂ a₂ b₂)) :
    ∀ n j, j ≤ n →
      P j ((polyEvalBSGSWith.babyOf mul₁ one₁ x₁ n).getD (n - j) one₁)
          ((polyEvalBSGSWith.babyOf mul₂ one₂ x₂ n).getD (n - j) one₂)
  | 0, j, hj => by
    have : j = 0 := by omega
    subst this
    simpa [babyTableWith_zero] using h0
  | 1, j, hj => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simpa [babyTableWith_one] using h0
    · simpa [babyTableWith_one] using h1
  | n + 2, j, hj => by
    by_cases htop : j = n + 2
    · subst htop
      set m := (n + 2) / 2
      set m' := (n + 2) - m
      have hadd : m + m' = n + 2 := by omega
      have ih1 := babyTableWith_rel mul₁ mul₂ one₁ one₂ x₁ x₂ h0 h1 hmul (n + 1) m (by omega)
      have ih2 := babyTableWith_rel mul₁ mul₂ one₁ one₂ x₁ x₂ h0 h1 hmul (n + 1) m' (by omega)
      rw [← hadd]
      have hres := hmul m m' _ _ _ _ (by omega) (by omega) ih1 ih2
      simpa only [babyTableWith_add_two, hadd, Nat.sub_self, List.getD_cons_zero] using hres
    · have hsub : n + 2 - j = (n + 1 - j) + 1 := by omega
      simp only [babyTableWith_add_two, hsub, List.getD_cons_succ]
      exact babyTableWith_rel mul₁ mul₂ one₁ one₂ x₁ x₂ h0 h1 hmul (n + 1) j (by omega)

private theorem giantTableWith_rel {α β : Type*} {P : ℕ → α → β → Prop}
    (mul₁ : α → α → α) (mul₂ : β → β → β) (xk₁ : α) (xk₂ : β)
    (h0 : P 0 xk₁ xk₂)
    (hmul : ∀ s a₁ a₂ b₁ b₂, P s a₁ a₂ → P s b₁ b₂ → P (s + 1) (mul₁ a₁ b₁) (mul₂ a₂ b₂)) :
    ∀ r s, s < r →
      P s ((polyEvalBSGSWith.gs mul₁ xk₁ r).getD (r - 1 - s) xk₁)
          ((polyEvalBSGSWith.gs mul₂ xk₂ r).getD (r - 1 - s) xk₂)
  | 0, _, hs => absurd hs (Nat.not_lt_zero _)
  | 1, s, hs => by
    have : s = 0 := by omega
    subst this
    simpa [giantTableWith_one] using h0
  | r + 2, s, hs => by
    by_cases htop : s = r + 1
    · subst htop
      have ih := giantTableWith_rel mul₁ mul₂ xk₁ xk₂ h0 hmul (r + 1) r (by omega)
      have hz : r + 1 - 1 - r = 0 := by omega
      rw [hz] at ih
      have hidx : r + 2 - 1 - (r + 1) = 0 := by omega
      rw [hidx]
      simp only [giantTableWith_add_two, List.getD_cons_zero, List.headD_eq_getD]
      exact hmul r _ _ _ _ ih ih
    · have hsub : r + 2 - 1 - s = (r + 1 - 1 - s) + 1 := by omega
      simp only [giantTableWith_add_two, hsub, List.getD_cons_succ]
      exact giantTableWith_rel mul₁ mul₂ xk₁ xk₂ h0 hmul (r + 1) s (by omega)

private theorem babyTableWith_pow_eq {R : Type*} [CommSemiring R] (x : R) (k j : ℕ)
    (hj : j ≤ k) : (polyEvalBSGSWith.babyOf (· * ·) (1 : R) x k).getD (k - j) 0 = x ^ j := by
  have hlen : (polyEvalBSGSWith.babyOf (· * ·) (1 : R) x k).length = k + 1 :=
    length_babyTableWith _ _ _ k
  have h1 := babyTableWith_rel (P := fun j a _ => a = x ^ j) (· * ·) (fun _ _ => ()) 1 () x ()
    (by simp) (by simp) (fun _ _ _ _ _ _ _ _ ha hb => by rw [ha, hb, pow_add]) k j hj
  exact (List.getD_congr_default (i := k - j) (by omega) 0 1).trans h1

private theorem giantTableWith_pow_eq {R : Type*} [CommSemiring R] (x : R) (k r u : ℕ)
    (hu : u < r) :
    let gs :=
      polyEvalBSGSWith.gs (· * ·) ((polyEvalBSGSWith.babyOf (· * ·) (1 : R) x k).getD 0 1) r
    gs.getD (gs.length - 1 - u) 0 = x ^ (k * 2 ^ u) := by
  have hlen_b : (polyEvalBSGSWith.babyOf (· * ·) (1 : R) x k).length = k + 1 :=
    length_babyTableWith _ _ _ k
  have hxk : (polyEvalBSGSWith.babyOf (· * ·) (1 : R) x k).getD 0 1 = x ^ k := by
    have h := babyTableWith_pow_eq x k k le_rfl
    rwa [Nat.sub_self, List.getD_congr_default (i := 0) (by omega) 0 1] at h
  have hlen_g := length_giantTableWith (· * ·)
    ((polyEvalBSGSWith.babyOf (· * ·) (1 : R) x k).getD 0 1) r
  have h1 := giantTableWith_rel (P := fun s a _ => a = x ^ (k * 2 ^ s)) (· * ·) (fun _ _ => ())
    ((polyEvalBSGSWith.babyOf (· * ·) (1 : R) x k).getD 0 1) ()
    (by simpa only [pow_zero, mul_one] using hxk)
    (fun s _ _ _ _ ha hb => by
      rw [ha, hb, ← pow_add]
      congr 1
      ring) r u hu
  dsimp only
  rw [hlen_g, List.getD_congr_default (i := r - 1 - u) (by omega) 0 _]
  exact h1

/-- Algebraic BSGS evaluation of `f : Polynomial R` at `x` using baby-step width `k` and giant-step
depth `r`. -/
noncomputable def evalPolyBSGS {R : Type*} [CommSemiring R] [DecidableEq R]
    (k r : ℕ) (f : Polynomial R) (x : R) : R :=
  polyEvalBSGSWith (· + ·) (· * ·) (· * ·) (0 : R) 1 k r f.coeff x

private theorem evalBabyChunkWith_eq_sum {R : Type*} [CommSemiring R] [DecidableEq R]
    (cs : ℕ → R) (x : R) (baby : List R) (n_top base : ℕ)
    (hlen : baby.length = n_top + 1)
    (hbaby : ∀ j, j ≤ n_top → baby.getD (n_top - j) 0 = x ^ j) :
    ∀ m, m ≤ n_top + 1 →
      polyEvalBSGSWith.chunkOf (· + ·) (· * ·) (0 : R) cs baby base m =
        ∑ j ∈ Finset.range m, cs (base + j) * x ^ j
  | 0, _ => by simp [evalBabyChunkWith_zero]
  | j + 1, hj => by
    have ih := evalBabyChunkWith_eq_sum cs x baby n_top base hlen hbaby j (by omega)
    rw [evalBabyChunkWith_succ, Finset.sum_range_succ, ← ih]
    dsimp only
    have hidx : baby.length - 1 - j = n_top - j := by omega
    have hxj : baby.getD (baby.length - 1 - j) 0 = x ^ j := by
      rw [hidx]
      exact hbaby j (by omega)
    split_ifs with hc
    · simp [hc]
    · congr 1
      rw [hxj]

private theorem evalGiantTreeWith_eq_sum {R : Type*} [CommSemiring R]
    (chunk : ℕ → R) (cs : ℕ → R) (x : R) (gs : List R) (k : ℕ)
    (hchunk : ∀ offset, chunk offset = ∑ j ∈ Finset.range k, cs (offset * k + j) * x ^ j) :
    ∀ r, gs.length ≥ r →
      (∀ s, s < r → gs.getD (gs.length - 1 - s) 0 = x ^ (k * 2 ^ s)) →
      ∀ offset,
        polyEvalBSGSWith.treeOf (· + ·) (· * ·) chunk gs r offset =
          ∑ idx ∈ Finset.range (k * 2 ^ r), cs (offset * k + idx) * x ^ idx
  | 0, _, _, offset => by
    simp [evalGiantTreeWith_zero, hchunk offset]
  | r' + 1, hlen, hgs, offset => by
    have ih_lo := evalGiantTreeWith_eq_sum chunk cs x gs k hchunk r' (by omega)
      (fun s hs => hgs s (by omega)) offset
    have ih_hi := evalGiantTreeWith_eq_sum chunk cs x gs k hchunk r' (by omega)
      (fun s hs => hgs s (by omega)) (offset + 2 ^ r')
    have hg : gs.getD (gs.length - 1 - r')
        (polyEvalBSGSWith.treeOf (· + ·) (· * ·) chunk gs r' offset) = x ^ (k * 2 ^ r') :=
      (List.getD_congr_default (l := gs) (i := gs.length - 1 - r') (by omega) _ 0).trans
        (hgs r' (by omega))
    rw [evalGiantTreeWith_succ]
    dsimp only
    rw [hg, ih_lo, ih_hi]
    have hpow : k * 2 ^ (r' + 1) = k * 2 ^ r' + k * 2 ^ r' := by ring
    rw [hpow, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hidx : (offset + 2 ^ r') * k + idx = offset * k + (k * 2 ^ r' + idx) := by ring
    rw [hidx, pow_add]
    ring

/-- Algebraic correctness of BSGS evaluation: for any `CommSemiring R` with decidable equality,
any `k r : ℕ`, and any `f : Polynomial R` supported below `k * 2 ^ r`,
`evalPolyBSGS k r f x = f.eval x`. -/
theorem evalPolyBSGS_eq_eval {R : Type*} [CommSemiring R] [DecidableEq R]
    {k r : ℕ} (f : Polynomial R) (x : R)
    (hsupp : ∀ i, k * 2 ^ r ≤ i → f.coeff i = 0) :
    evalPolyBSGS k r f x = f.eval x := by
  by_cases hk0 : k = 0
  · subst hk0
    have hf0 : f = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun i => by
      simpa using hsupp i (by simp))
    simp [evalPolyBSGS, polyEvalBSGSWith, hf0]
  have hsum_eq : (∑ idx ∈ Finset.range (k * 2 ^ r), f.coeff idx * x ^ idx) = f.eval x := by
    by_cases hf : f = 0
    · simp [hf]
    · have hdeg : f.natDegree < k * 2 ^ r :=
        (Polynomial.natDegree_lt_iff_degree_lt hf).mpr
          ((Polynomial.degree_lt_iff_coeff_zero f (k * 2 ^ r)).mpr hsupp)
      exact (Polynomial.eval_eq_sum_range' hdeg x).symm
  by_cases hr0 : r = 0
  · subst hr0
    simp only [pow_zero, mul_one] at hsum_eq
    rw [evalPolyBSGS, polyEvalBSGSWith_r_zero _ _ _ _ _ hk0,
      evalBabyChunkWith_eq_sum f.coeff x _ (k - 1) 0
        (length_babyTableWith _ _ _ (k - 1)) (babyTableWith_pow_eq x (k - 1)) k (by omega)]
    simpa only [zero_add] using hsum_eq
  · set baby := polyEvalBSGSWith.babyOf (· * ·) (1 : R) x k
    have hlen_b : baby.length = k + 1 := length_babyTableWith (· * ·) 1 x k
    have hbaby0 : ∀ j, j ≤ k → baby.getD (k - j) 0 = x ^ j := babyTableWith_pow_eq x k
    set gs := polyEvalBSGSWith.gs (· * ·) (baby.getD 0 1) r
    have hlen_g : gs.length = r := length_giantTableWith (· * ·) _ r
    have hgs0 : ∀ s, s < r → gs.getD (gs.length - 1 - s) 0 = x ^ (k * 2 ^ s) :=
      giantTableWith_pow_eq x k r
    have hchunk : ∀ offset,
        polyEvalBSGSWith.chunkOf (· + ·) (· * ·) (0 : R) f.coeff baby (offset * k) k =
          ∑ j ∈ Finset.range k, f.coeff (offset * k + j) * x ^ j :=
      fun offset =>
        evalBabyChunkWith_eq_sum f.coeff x baby k (offset * k) hlen_b hbaby0 k (by omega)
    have heval := evalGiantTreeWith_eq_sum _ f.coeff x gs k hchunk r (by omega) hgs0 0
    rw [evalPolyBSGS, polyEvalBSGSWith_r_pos _ _ _ _ _ hk0 hr0]
    dsimp only
    rw [heval]
    simpa only [zero_mul, zero_add] using hsum_eq

private theorem babyOf_rel_gen {R α β : Type*} [Ring R] {P : R → α → β → Prop}
    (mul₁ : α → α → α) (mul₂ : β → β → β) (one₁ : α) (one₂ : β) (x : R) (x₁ : α) (x₂ : β)
    (n_top k r : ℕ) (hmul_ok : 1 < n_top → 2 < k ∨ (0 < k ∧ 0 < r))
    (h1k_of : 1 ≤ n_top → 1 < k * 2 ^ r)
    (h1 : P 1 one₁ one₂) (hx : 1 < k * 2 ^ r → P x x₁ x₂)
    (hmul : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
        P (r₁ * r₂) (mul₁ a₁ b₁) (mul₂ a₂ b₂)) :
    ∀ j ≤ n_top,
      P (x ^ j) ((polyEvalBSGSWith.babyOf mul₁ one₁ x₁ n_top).getD (n_top - j) one₁)
                ((polyEvalBSGSWith.babyOf mul₂ one₂ x₂ n_top).getD (n_top - j) one₂) := by
  intro j hj
  have h0 : P (x ^ 0) one₁ one₂ := by simpa only [pow_zero] using h1
  by_cases hm : 1 < n_top
  · have hok := hmul_ok hm
    exact babyTableWith_rel (P := fun j a b => P (x ^ j) a b) mul₁ mul₂ one₁ one₂ x₁ x₂ h0
      (by simpa only [pow_one] using hx (h1k_of (by omega)))
      (fun _ _ _ _ _ _ _ _ ha hb => by simpa only [pow_add] using hmul hok ha hb) n_top j hj
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rcases (by omega : n_top = 0 ∨ n_top = 1) with rfl | rfl <;>
        simpa [polyEvalBSGSWith.babyOf] using h0
    · have : n_top = 1 := by omega
      subst this
      simpa [polyEvalBSGSWith.babyOf] using hx (h1k_of le_rfl)

private theorem chunkOf_rel_gen {R α β : Type*} [Ring R] {P : R → α → β → Prop}
    (add₁ : α → α → α) (scale₁ : ℤ → α → α) (zero₁ one₁ : α)
    (add₂ : β → β → β) (scale₂ : ℤ → β → β) (zero₂ one₂ : β)
    (cs : ℕ → ℤ) (x : R) (baby₁ : List α) (baby₂ : List β) (n_top base : ℕ)
    (hlen₁ : baby₁.length = n_top + 1) (hlen₂ : baby₂.length = n_top + 1)
    (h0 : P 0 zero₁ zero₂)
    (hadd : ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
      P (r₁ + r₂) (add₁ a₁ b₁) (add₂ a₂ b₂))
    (hscale : ∀ (c : ℤ), c ≠ 0 → ∀ {r₁ a₁ a₂}, P r₁ a₁ a₂ →
      P (c • r₁) (scale₁ c a₁) (scale₂ c a₂))
    (hbaby : ∀ j ≤ n_top,
      P (x ^ j) (baby₁.getD (n_top - j) one₁) (baby₂.getD (n_top - j) one₂)) :
    ∀ n ≤ n_top + 1,
      P (∑ j ∈ Finset.range n, cs (base + j) • x ^ j)
        (polyEvalBSGSWith.chunkOf add₁ scale₁ zero₁ cs baby₁ base n)
        (polyEvalBSGSWith.chunkOf add₂ scale₂ zero₂ cs baby₂ base n)
  | 0, _ => by
    simpa only [Finset.range_zero, Finset.sum_empty, evalBabyChunkWith_zero] using h0
  | j + 1, hj => by
    have hlo := chunkOf_rel_gen add₁ scale₁ zero₁ one₁ add₂ scale₂ zero₂ one₂
      cs x baby₁ baby₂ n_top base hlen₁ hlen₂ h0 hadd hscale hbaby j (by omega)
    simp only [evalBabyChunkWith_succ, Finset.sum_range_succ]
    split_ifs with hc
    · simpa only [hc, zero_smul, add_zero] using hlo
    · have hb := hbaby j (by omega)
      rw [← List.getD_congr_default (l := baby₁) (i := n_top - j) (by omega) zero₁ one₁,
          ← List.getD_congr_default (l := baby₂) (i := n_top - j) (by omega) zero₂ one₂] at hb
      rw [show baby₁.length - 1 - j = n_top - j by omega,
          show baby₂.length - 1 - j = n_top - j by omega]
      exact hadd hlo (hscale (cs (base + j)) hc hb)

private theorem treeOf_rel_gen {R α β : Type*} [Ring R] {P : R → α → β → Prop}
    (add₁ mul₁ : α → α → α) (add₂ mul₂ : β → β → β)
    (chunk₁ : ℕ → α) (chunk₂ : ℕ → β) (gs₁ : List α) (gs₂ : List β)
    (d₁ : α) (d₂ : β) (cs : ℕ → ℤ) (x : R) (k : ℕ)
    (hadd : ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
      P (r₁ + r₂) (add₁ a₁ b₁) (add₂ a₂ b₂))
    (hmul : ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
      P (r₁ * r₂) (mul₁ a₁ b₁) (mul₂ a₂ b₂))
    (hchunk : ∀ offset, P (∑ j ∈ Finset.range k, cs (offset * k + j) • x ^ j)
      (chunk₁ offset) (chunk₂ offset)) :
    ∀ r, r ≤ gs₁.length → r ≤ gs₂.length →
      (∀ u < r, P (x ^ (k * 2 ^ u))
        (gs₁.getD (gs₁.length - 1 - u) d₁) (gs₂.getD (gs₂.length - 1 - u) d₂)) →
      ∀ offset,
        P (∑ idx ∈ Finset.range (k * 2 ^ r), cs (offset * k + idx) • x ^ idx)
          (polyEvalBSGSWith.treeOf add₁ mul₁ chunk₁ gs₁ r offset)
          (polyEvalBSGSWith.treeOf add₂ mul₂ chunk₂ gs₂ r offset)
  | 0, _, _, _, offset => by
    simpa only [pow_zero, mul_one, evalGiantTreeWith_zero] using hchunk offset
  | r' + 1, hl₁, hl₂, hgs, offset => by
    have hlo := treeOf_rel_gen add₁ mul₁ add₂ mul₂ chunk₁ chunk₂ gs₁ gs₂ d₁ d₂ cs x k
      hadd hmul hchunk r' (by omega) (by omega) (fun u hu => hgs u (by omega)) offset
    have hhi := treeOf_rel_gen add₁ mul₁ add₂ mul₂ chunk₁ chunk₂ gs₁ gs₂ d₁ d₂ cs x k
      hadd hmul hchunk r' (by omega) (by omega) (fun u hu => hgs u (by omega)) (offset + 2 ^ r')
    have hg : P (x ^ (k * 2 ^ r'))
        (gs₁.getD (gs₁.length - 1 - r')
          (polyEvalBSGSWith.treeOf add₁ mul₁ chunk₁ gs₁ r' offset))
        (gs₂.getD (gs₂.length - 1 - r')
          (polyEvalBSGSWith.treeOf add₂ mul₂ chunk₂ gs₂ r' offset)) := by
      rw [List.getD_congr_default (l := gs₁) (i := gs₁.length - 1 - r') (by omega) _ d₁,
          List.getD_congr_default (l := gs₂) (i := gs₂.length - 1 - r') (by omega) _ d₂]
      exact hgs r' (by omega)
    have hsum :
        (∑ idx ∈ Finset.range (k * 2 ^ (r' + 1)), cs (offset * k + idx) • x ^ idx) =
        (∑ idx ∈ Finset.range (k * 2 ^ r'), cs (offset * k + idx) • x ^ idx) +
        x ^ (k * 2 ^ r') *
          (∑ idx ∈ Finset.range (k * 2 ^ r'), cs ((offset + 2 ^ r') * k + idx) • x ^ idx) := by
      rw [show k * 2 ^ (r' + 1) = k * 2 ^ r' + k * 2 ^ r' by ring,
        Finset.sum_range_add, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun idx _ => by
        rw [show (offset + 2 ^ r') * k + idx = offset * k + (k * 2 ^ r' + idx) by ring,
          pow_add, mul_smul_comm])
    rw [hsum, evalGiantTreeWith_succ, evalGiantTreeWith_succ]
    exact hadd hlo (hmul hg hhi)

/-- Generic relational invariant for `polyEvalBSGSWith`: given a relation `P : R → α → β → Prop`
over a ring `R` preserved by `0`, `1` (when `k ≠ 0`), `add` (when `k ≠ 0`), `scale` (when `k ≠ 0`
and `c ≠ 0`), and `mul` (when `2 < k ∨ (0 < k ∧ 0 < r)`), evaluating `polyEvalBSGSWith` relates
`∑ idx ∈ Finset.range (k * 2 ^ r), cs idx • x ^ idx` to the two concrete outputs. The input
hypothesis `hx` is guarded by `1 < k * 2 ^ r →`. -/
theorem polyEvalBSGSWith_rel {R α β : Type*} [Ring R] {P : R → α → β → Prop}
    (add₁ mul₁ : α → α → α) (scale₁ : ℤ → α → α) (zero₁ one₁ : α)
    (add₂ mul₂ : β → β → β) (scale₂ : ℤ → β → β) (zero₂ one₂ : β)
    (k r : ℕ) (cs : ℕ → ℤ) (x : R) (x₁ : α) (x₂ : β)
    (h0 : P 0 zero₁ zero₂) (h1 : k ≠ 0 → P 1 one₁ one₂)
    (hx : 1 < k * 2 ^ r → P x x₁ x₂)
    (hadd : k ≠ 0 → ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
      P (r₁ + r₂) (add₁ a₁ b₁) (add₂ a₂ b₂))
    (hscale : k ≠ 0 → ∀ (c : ℤ), c ≠ 0 → ∀ {r₁ a₁ a₂}, P r₁ a₁ a₂ →
      P (c • r₁) (scale₁ c a₁) (scale₂ c a₂))
    (hmul : 2 < k ∨ (0 < k ∧ 0 < r) →
      ∀ {r₁ r₂ a₁ a₂ b₁ b₂}, P r₁ a₁ a₂ → P r₂ b₁ b₂ →
        P (r₁ * r₂) (mul₁ a₁ b₁) (mul₂ a₂ b₂)) :
    P (∑ idx ∈ Finset.range (k * 2 ^ r), cs idx • x ^ idx)
      (polyEvalBSGSWith add₁ mul₁ scale₁ zero₁ one₁ k r cs x₁)
      (polyEvalBSGSWith add₂ mul₂ scale₂ zero₂ one₂ k r cs x₂) := by
  by_cases hk0 : k = 0
  · subst hk0
    simpa only [zero_mul, Finset.range_zero, Finset.sum_empty, polyEvalBSGSWith, ↓reduceIte]
      using h0
  by_cases hr0 : r = 0
  · subst hr0
    have hbaby := babyOf_rel_gen mul₁ mul₂ one₁ one₂ x x₁ x₂ (k - 1) k 0
      (fun h => Or.inl (by omega))
      (fun h => by simpa only [pow_zero, mul_one] using (show 1 < k by omega))
      (h1 hk0) hx hmul
    have hchunk := chunkOf_rel_gen add₁ scale₁ zero₁ one₁ add₂ scale₂ zero₂ one₂ cs x _ _
      (k - 1) 0 (length_babyTableWith _ _ _ _) (length_babyTableWith _ _ _ _)
      h0 (hadd hk0) (hscale hk0) hbaby k (by omega)
    rw [polyEvalBSGSWith_r_zero _ _ _ _ _ hk0, polyEvalBSGSWith_r_zero _ _ _ _ _ hk0]
    simpa only [pow_zero, mul_one, zero_add] using hchunk
  have hm : 2 < k ∨ (0 < k ∧ 0 < r) := Or.inr ⟨Nat.pos_of_ne_zero hk0, Nat.pos_of_ne_zero hr0⟩
  have hbaby := babyOf_rel_gen mul₁ mul₂ one₁ one₂ x x₁ x₂ k k r
    (fun _ => hm) (fun _ => by nlinarith [Nat.one_lt_pow hr0 Nat.one_lt_two]) (h1 hk0) hx hmul
  let g0₁ := (polyEvalBSGSWith.babyOf mul₁ one₁ x₁ k).getD 0 one₁
  let g0₂ := (polyEvalBSGSWith.babyOf mul₂ one₂ x₂ k).getD 0 one₂
  have hgs := giantTableWith_rel (P := fun u a b => P (x ^ (k * 2 ^ u)) a b) mul₁ mul₂ g0₁ g0₂
    (by simpa only [Nat.sub_self, pow_zero, mul_one] using hbaby k le_rfl)
    (fun u _ _ _ _ ha hb => by
      simpa only [pow_add, show k * (2 ^ u * 2 ^ 1) = k * 2 ^ u + k * 2 ^ u by ring] using
        hmul hm ha hb) r
  have hl1 := length_giantTableWith mul₁ g0₁ r
  have hl2 := length_giantTableWith mul₂ g0₂ r
  have hres := treeOf_rel_gen add₁ mul₁ add₂ mul₂
    (fun offset => polyEvalBSGSWith.chunkOf add₁ scale₁ zero₁ cs _ (offset * k) k)
    (fun offset => polyEvalBSGSWith.chunkOf add₂ scale₂ zero₂ cs _ (offset * k) k)
    (polyEvalBSGSWith.gs mul₁ g0₁ r) (polyEvalBSGSWith.gs mul₂ g0₂ r)
    zero₁ zero₂ cs x k (hadd hk0) (hmul hm)
    (fun offset => chunkOf_rel_gen add₁ scale₁ zero₁ one₁ add₂ scale₂ zero₂ one₂ cs x _ _
      k (offset * k) (length_babyTableWith _ _ _ _) (length_babyTableWith _ _ _ _)
      h0 (hadd hk0) (hscale hk0) hbaby k (by omega))
    r hl1.ge hl2.ge
    (fun u hu => by
      rw [hl1, hl2,
        List.getD_congr_default (l := polyEvalBSGSWith.gs mul₁ g0₁ r)
          (i := r - 1 - u) (by omega) zero₁ g0₁,
        List.getD_congr_default (l := polyEvalBSGSWith.gs mul₂ g0₂ r)
          (i := r - 1 - u) (by omega) zero₂ g0₂]
      exact hgs u hu) 0
  rw [polyEvalBSGSWith_r_pos _ _ _ _ _ hk0 hr0, polyEvalBSGSWith_r_pos _ _ _ _ _ hk0 hr0]
  simpa only [zero_mul, zero_add] using hres

/-- For `f : Polynomial ℤ` supported below `n`, the truncated `S`-scaled sum over `Finset.range n`
equals `f.eval₂ (Int.castRingHom A) m`. -/
theorem sum_range_zsmul_eq_eval₂ {S A : Type*} [CommRing S] [Ring A] {n : ℕ} [Algebra S A]
    (f : Polynomial ℤ) (m : A) (hsupp : ∀ i, n ≤ i → f.coeff i = 0) :
    (∑ idx ∈ Finset.range n, (f.coeff idx : S) • m ^ idx) =
      f.eval₂ (Int.castRingHom A) m := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [Polynomial.eval₂_eq_sum_range' _
      ((Polynomial.natDegree_lt_iff_degree_lt hf).mpr
        ((Polynomial.degree_lt_iff_coeff_zero f n).mpr hsupp))]
    exact Finset.sum_congr rfl fun _ _ => by simp [_root_.Algebra.smul_def]

end Cslib.ForMathlib.Polynomial.BSGS
