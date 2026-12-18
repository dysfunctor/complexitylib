/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BBS04GroupSig
public import Mathlib.Algebra.Polynomial.Div
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.FinCases

/-!
# BBS04 Short Group Signatures: Fixed-Group `k`-SDH Polynomial Core

Formalizes the fixed-group `k`-SDH polynomial embedding and extraction core of Boneh, Boyen, and
Shacham [BonehBoyenShacham2004] (CRYPTO 2004, LNCS 3152, pp. 41–55; section, lemma, and page
locators follow `groupsigs.pdf`, 19 pp., §3.1 & §5.1, pp. 3, 11–12), stacked on Layer 1
(`CslibFrontier.Crypto.Protocols.BBS04GroupSig`).

## Scope

This module formalizes the **fixed-group algebraic `k`-SDH embedding and extraction step** toward
full traceability ([BonehBoyenShacham2004], Theorem 5.3, §5.1, pp. 11–12, attributed there to Boneh
and Boyen, EUROCRYPT 2004): it is not an asymptotic strict-PPT security theorem and is not
registered in `CslibFrontierResults/`.

* Power table `sdhPowers`, exponent polynomial evaluation `evalPowers_sdhPowers`, unified blinded
  product `bbPoly` over arbitrary `S : Finset (Fin n)` with `S.card + 1 ≤ k`, setup correctness
  `bbSetup_sdhPowers`, and fresh-SDH extraction soundness `bbExtractSDH_sound`.
* The full-traceability forking reduction (Theorem 5.3, pp. 10–12), the random-oracle
  CPA-full-anonymity reductions to Linear encryption and DLIN (Theorem 5.2 and §3.2.1, pp. 3–4,
  8–9), and their word-level `IsPPT` / `IsOraclePPT` certificates remain open follow-up work tracked
  in `#5293`.

## Main definitions

* `Cslib.Crypto.Protocols.BBS04GroupSig.sdhPowers`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.evalPowers`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbPoly`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.BBSetupData`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbSetup`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbExtractSDH`: fixed-group `k`-SDH polynomial
  embedding/extraction core.

## Main results

* `Cslib.Crypto.Protocols.BBS04GroupSig.evalPowers_sdhPowers`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.natDegree_bbPoly_le`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.natDegree_X_mul_bbPoly_le`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.eval_bbPoly`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbSetup_sdhPowers`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.bbExtractSDH_sound`: `k`-SDH polynomial embedding and
  fresh-SDH extraction soundness ([BonehBoyenShacham2004], §5.1, pp. 11–12).

## References

* [D. Boneh, X. Boyen, and H. Shacham, *Short Group Signatures*][BonehBoyenShacham2004],
  CRYPTO 2004, LNCS 3152, pp. 41–55 (full version `groupsigs.pdf`, §3.1 & §5.1, pp. 3, 11–12).
* D. Boneh and X. Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73 (cited via [BonehBoyenShacham2004], §5.1, p. 11 for the `q`-SDH polynomial
  embedding/extraction technique).
-/

public section

namespace Cslib.Crypto.Protocols.BBS04GroupSig

/-! ### 1. Fixed-Group `k`-SDH Polynomial Embedding and Extraction -/

section QSDHAlgebra

variable {G₁ G₂ GT : Type} {q n : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- `k`-SDH power table `(g₂, γ • g₂, γ² • g₂, …, γ^k • g₂)`
([BonehBoyenShacham2004], §3.1, p. 3). -/
@[expose] def sdhPowers (g₂ : G₂) (k : ℕ) (γ : ZMod q) : Fin (k + 1) → G₂ :=
  fun j => γ ^ j.val • g₂

/-- Evaluate a degree-`≤ k` polynomial `p ∈ (ZMod q)[X]` in the exponent of a `k`-SDH power
table. -/
@[expose] def evalPowers {k : ℕ} (p : Polynomial (ZMod q)) (powers : Fin (k + 1) → G₂) : G₂ :=
  ∑ j : Fin (k + 1), p.coeff j.val • powers j

/-- On `sdhPowers g₂ k γ`, evaluating a polynomial `p` of degree `≤ k` yields `p.eval γ • g₂`. -/
theorem evalPowers_sdhPowers {k : ℕ} (g₂ : G₂) (γ : ZMod q) (p : Polynomial (ZMod q))
    (hdeg : p.natDegree ≤ k) :
    evalPowers p (sdhPowers g₂ k γ) = p.eval γ • g₂ := by
  have heval : p.eval γ = ∑ j : Fin (k + 1), p.coeff j.val * γ ^ j.val := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
  rw [evalPowers, heval, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sdhPowers, mul_smul]

/-- Blinded linear product `f(X) = β * ∏_{i ∈ S} (X + xs i)` for the `k`-SDH polynomial
embedding ([BonehBoyenShacham2004], §5.1, p. 11). -/
@[expose] noncomputable def bbPoly (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) :
    Polynomial (ZMod q) :=
  Polynomial.C (β : ZMod q) * ∏ i ∈ S, (Polynomial.X + Polynomial.C (xs i))

/-- Degree bound `(bbPoly β S xs).natDegree ≤ S.card`. -/
theorem natDegree_bbPoly_le (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) :
    (bbPoly β S xs).natDegree ≤ S.card := by
  nat_degree [bbPoly]

/-- Degree bound `(X * bbPoly β S xs).natDegree ≤ S.card + 1`. -/
theorem natDegree_X_mul_bbPoly_le (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) :
    (Polynomial.X * bbPoly β S xs).natDegree ≤ S.card + 1 := by
  have hbb := natDegree_bbPoly_le β S xs
  nat_degree

/-- Evaluation of `bbPoly β S xs` at `γ`. -/
theorem eval_bbPoly (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) (γ : ZMod q) :
    (bbPoly β S xs).eval γ = (β : ZMod q) * ∏ i ∈ S, (γ + xs i) := by
  simp [bbPoly, Polynomial.eval_prod]

/-- Output of the `k`-SDH polynomial setup ([BonehBoyenShacham2004], §5.1, p. 11): re-randomized
generators `(g₁', g₂', w')` and member keys `keys` (valid SDH pairs for every `i ∈ S`). -/
structure BBSetupData (G₁ G₂ : Type) (q n : ℕ) where
  /-- Re-randomized base generator `g₁' = f(γ) • g₁`. -/
  g₁' : G₁
  /-- Re-randomized base generator `g₂' = f(γ) • g₂`. -/
  g₂' : G₂
  /-- Issuer public key `w' = γ • g₂'`. -/
  w' : G₂
  /-- Member SDH keys (valid for every `i ∈ S`). -/
  keys : Fin n → MemberSecretKey G₁ q

/-- Construct `(g₁', g₂', w')` and SDH pairs `{(Aᵢ, xs i)}_{i ∈ S}` from a `k`-SDH power table
`powers` using `bbPoly` ([BonehBoyenShacham2004], §5.1, p. 11). -/
@[expose] noncomputable def bbSetup {k : ℕ} (ψ : G₂ →ₗ[ZMod q] G₁)
    (powers : Fin (k + 1) → G₂) (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q) :
    BBSetupData G₁ G₂ q n :=
  let f := bbPoly β S xs
  let g₂' := evalPowers f powers
  { g₁' := ψ g₂'
    g₂' := g₂'
    w' := evalPowers (Polynomial.X * f) powers
    keys := fun i => ⟨ψ (evalPowers (bbPoly β (S.erase i) xs) powers), xs i⟩ }

/-- Correctness of `bbSetup` on `sdhPowers g₂ k γ`: when `S.card + 1 ≤ k` and `∀ i ∈ S,
γ + xs i ≠ 0`, setting `α := (bbPoly β S xs).eval γ ≠ 0`, we obtain `g₁' = α • g₁`, `g₂' = α • g₂`,
`w' = γ • g₂'`, and `keys i = mkMemberKey g₁' γ (xs i)` for every `i ∈ S`. -/
theorem bbSetup_sdhPowers [Fact q.Prime] {k : ℕ} (g₁ : G₁) (g₂ : G₂) (ψ : G₂ →ₗ[ZMod q] G₁)
    (hψ : ψ g₂ = g₁) (γ : ZMod q) (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q)
    (hk : S.card + 1 ≤ k) (hγ : ∀ i ∈ S, γ + xs i ≠ 0) :
    let data := bbSetup ψ (sdhPowers g₂ k γ) β S xs
    let α : ZMod q := (bbPoly β S xs).eval γ
    α ≠ 0 ∧ data.g₁' = α • g₁ ∧ data.g₂' = α • g₂ ∧ data.w' = γ • data.g₂' ∧
      ∀ i ∈ S, data.keys i = mkMemberKey data.g₁' γ (xs i) := by
  intro data α
  have hα : α ≠ 0 := by
    change (bbPoly β S xs).eval γ ≠ 0
    rw [eval_bbPoly]
    exact mul_ne_zero β.ne_zero (Finset.prod_ne_zero_iff.mpr hγ)
  have hg₂ : data.g₂' = α • g₂ :=
    evalPowers_sdhPowers g₂ γ (bbPoly β S xs) ((natDegree_bbPoly_le β S xs).trans (by omega))
  have hg₁ : data.g₁' = α • g₁ := by
    change ψ data.g₂' = α • g₁
    rw [hg₂, map_smul, hψ]
  have hw : data.w' = γ • data.g₂' := by
    change evalPowers (Polynomial.X * bbPoly β S xs) (sdhPowers g₂ k γ) = γ • data.g₂'
    rw [evalPowers_sdhPowers g₂ γ _ ((natDegree_X_mul_bbPoly_le β S xs).trans hk),
      Polynomial.eval_mul, Polynomial.eval_X, mul_smul, hg₂]
  refine ⟨hα, hg₁, hg₂, hw, fun i hi => ?_⟩
  ext
  · change ψ (evalPowers (bbPoly β (S.erase i) xs) (sdhPowers g₂ k γ)) =
      (γ + xs i)⁻¹ • data.g₁'
    have hdeg_i : (bbPoly β (S.erase i) xs).natDegree ≤ k :=
      (natDegree_bbPoly_le β (S.erase i) xs).trans
        ((Finset.card_erase_le).trans (by omega))
    rw [evalPowers_sdhPowers g₂ γ _ hdeg_i, map_smul, hψ, hg₁, smul_smul]
    congr 1
    have hmul : (γ + xs i) * (bbPoly β (S.erase i) xs).eval γ = α := by
      rw [eval_bbPoly]
      change (γ + xs i) * ((β : ZMod q) * ∏ j ∈ S.erase i, (γ + xs j)) = (bbPoly β S xs).eval γ
      rw [eval_bbPoly, ← mul_left_comm, Finset.mul_prod_erase S (fun j => γ + xs j) hi]
    rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (hγ i hi), one_mul]
  · rfl

/-- `k`-SDH polynomial extraction: given a fresh SDH pair `sk = (A, x)` for the embedded key
`bbSetup`, divide `bbPoly β S xs` by `X + C x` to obtain `((γ + x)⁻¹ • g₁, x)`
([BonehBoyenShacham2004], §5.1, pp. 11–12). -/
@[expose] noncomputable def bbExtractSDH {k : ℕ} (ψ : G₂ →ₗ[ZMod q] G₁)
    (powers : Fin (k + 1) → G₂) (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q)
    (sk : MemberSecretKey G₁ q) : MemberSecretKey G₁ q :=
  let f := bbPoly β S xs
  let qPoly := f /ₘ (Polynomial.X + Polynomial.C sk.x)
  let r := f.eval (-sk.x)
  ⟨r⁻¹ • (sk.A - ψ (evalPowers qPoly powers)), sk.x⟩

/-- Soundness of `bbExtractSDH` ([BonehBoyenShacham2004], §5.1, pp. 11–12): if `S.card + 1 ≤ k`,
`∀ i ∈ S, γ + xs i ≠ 0`, `pair` is left non-degenerate at `g₂`, `g₁ ≠ 0`, and `sk` is an SDH pair
for the embedded `gpk` with `∀ i ∈ S, sk.x ≠ xs i`, then `bbExtractSDH` outputs a valid `k`-SDH
solution `(γ + sk.x)⁻¹ • g₁` with `γ + sk.x ≠ 0`. -/
theorem bbExtractSDH_sound [Fact q.Prime] {k : ℕ} (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (ψ : G₂ →ₗ[ZMod q] G₁) (hψ : ψ g₂ = g₁)
    (hg₁ : g₁ ≠ 0) (hnd : ∀ a : G₁, pair a g₂ = 0 → a = 0)
    (γ : ZMod q) (β : (ZMod q)ˣ) (S : Finset (Fin n)) (xs : Fin n → ZMod q)
    (hk : S.card + 1 ≤ k) (hγ : ∀ i ∈ S, γ + xs i ≠ 0)
    (h u v : G₁) (sk : MemberSecretKey G₁ q)
    (hsdh : IsSDHPair ⟨(bbSetup ψ (sdhPowers g₂ k γ) β S xs).g₁',
      (bbSetup ψ (sdhPowers g₂ k γ) β S xs).g₂', h, u, v,
      (bbSetup ψ (sdhPowers g₂ k γ) β S xs).w', pair⟩ sk)
    (hfresh : ∀ i ∈ S, sk.x ≠ xs i) :
    let sol := bbExtractSDH ψ (sdhPowers g₂ k γ) β S xs sk
    γ + sol.x ≠ 0 ∧ sol.A = (γ + sol.x)⁻¹ • g₁ := by
  obtain ⟨hα, hg₁', hg₂', hw', -⟩ :=
    bbSetup_sdhPowers g₁ g₂ ψ hψ γ β S xs hk hγ
  let data := bbSetup ψ (sdhPowers g₂ k γ) β S xs
  let gpk : GroupPublicKey G₁ G₂ GT q := ⟨data.g₁', data.g₂', h, u, v, data.w', pair⟩
  have hnd' : ∀ a : G₁, gpk.pair a gpk.g₂ = 0 → a = 0 := by
    intro a ha
    have hsmul : (bbPoly β S xs).eval γ • pair a g₂ = 0 := by
      change pair a data.g₂' = 0 at ha
      rw [hg₂', map_smul] at ha
      exact ha
    exact hnd a ((smul_eq_zero.mp hsmul).resolve_left hα)
  have hpair_ne : gpk.pair gpk.g₁ gpk.g₂ ≠ 0 := fun h0 =>
    hg₁ ((smul_eq_zero.mp (hg₁' ▸ hnd' gpk.g₁ h0)).resolve_left hα)
  have hγx : γ + sk.x ≠ 0 := fun h0 =>
    not_isSDHPair_of_add_eq_zero gpk γ hw' hpair_ne sk h0 hsdh
  have hskA : sk.A = ((γ + sk.x)⁻¹ * (bbPoly β S xs).eval γ) • g₁ := by
    have heq := congrArg MemberSecretKey.A
      (eq_mkMemberKey_of_isSDHPair gpk γ hw' hnd' sk hγx hsdh)
    change sk.A = (γ + sk.x)⁻¹ • data.g₁' at heq
    rw [hg₁', smul_smul] at heq
    exact heq
  let f := bbPoly β S xs
  have hmonic : (Polynomial.X + Polynomial.C sk.x).Monic := Polynomial.monic_X_add_C sk.x
  have hdiv := Polynomial.modByMonic_add_div f (Polynomial.X + Polynomial.C sk.x)
  have hmod : f %ₘ (Polynomial.X + Polynomial.C sk.x) = Polynomial.C (f.eval (-sk.x)) := by
    have hx : Polynomial.X + Polynomial.C sk.x = Polynomial.X - Polynomial.C (-sk.x) := by
      rw [map_neg, sub_neg_eq_add]
    rw [hx, Polynomial.modByMonic_X_sub_C_eq_C_eval]
  have hr_ne : f.eval (-sk.x) ≠ 0 := by
    rw [eval_bbPoly]
    refine mul_ne_zero β.ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi h0 => ?_)
    exact hfresh i hi (neg_add_eq_zero.mp h0)
  have hqdeg : (f /ₘ (Polynomial.X + Polynomial.C sk.x)).natDegree ≤ k := by
    rw [Polynomial.natDegree_divByMonic f hmonic]
    exact (Nat.sub_le _ _).trans ((natDegree_bbPoly_le β S xs).trans (by omega))
  have hfeval : f.eval γ = f.eval (-sk.x) + (γ + sk.x) *
      (f /ₘ (Polynomial.X + Polynomial.C sk.x)).eval γ := by
    have h := congrArg (Polynomial.eval γ) hdiv
    rw [hmod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C] at h
    exact h.symm
  refine ⟨hγx, ?_⟩
  change (f.eval (-sk.x))⁻¹ •
      (sk.A - ψ (evalPowers (f /ₘ (Polynomial.X + Polynomial.C sk.x)) (sdhPowers g₂ k γ))) =
    (γ + sk.x)⁻¹ • g₁
  rw [evalPowers_sdhPowers g₂ γ _ hqdeg, map_smul, hψ, hskA, ← sub_smul, smul_smul]
  congr 1
  rw [hfeval]
  field_simp [hγx, hr_ne]
  ring

end QSDHAlgebra

/-! ### 2. Concrete Algebraic Non-Vacuity Witness (`q = 7, n = 2`) -/

/-- Concrete `q = 7, n = 2` non-vacuity witness exercising `k`-SDH polynomial embedding and
extraction (`bbSetup_sdhPowers` and `bbExtractSDH_sound`) on a `3`-SDH instance over `ZMod 7` with
`γ = 2, β = 3, xs = ![1, 4]` and a fresh SDH pair at `x = 3`, recovering the exact `3`-SDH solution
`(2 + 3)⁻¹ • 1 = 3` in `ZMod 7`. -/
private example :
    Nat.Prime 7 ∧
    (∀ [Fact (Nat.Prime 7)],
      let ψ : ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.id
      let β : (ZMod 7)ˣ := Units.mk 3 5 rfl rfl
      let xs : Fin 2 → ZMod 7 := ![1, 4]
      let data := bbSetup (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs
      let skFresh : MemberSecretKey (ZMod 7) 7 := mkMemberKey data.g₁' 2 3
      let sol := bbExtractSDH (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs
        skFresh
      sol = ⟨3, 3⟩) := by
  refine ⟨by decide, ?_⟩
  have h21 : (2 : ZMod 7) + 1 ≠ 0 := by decide
  have h24 : (2 : ZMod 7) + 4 ≠ 0 := by decide
  have h23 : (2 : ZMod 7) + 3 ≠ 0 := by decide
  have h31 : (3 : ZMod 7) ≠ 1 := by decide
  have h34 : (3 : ZMod 7) ≠ 4 := by decide
  have h10 : (1 : ZMod 7) ≠ 0 := by decide
  intro h7
  dsimp only
  let pair : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.mul (ZMod 7) (ZMod 7)
  let ψ : ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.id
  let β : (ZMod 7)ˣ := Units.mk 3 5 rfl rfl
  let xs : Fin 2 → ZMod 7 := ![1, 4]
  let data := bbSetup (q := 7) ψ (sdhPowers (1 : ZMod 7) 3 (2 : ZMod 7)) β Finset.univ xs
  have hγ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (2 : ZMod 7) + xs i ≠ 0 := by
    intro i _
    fin_cases i
    · exact h21
    · exact h24
  have hcard : (Finset.univ : Finset (Fin 2)).card + 1 ≤ 3 := by decide
  obtain ⟨-, -, -, hw', -⟩ := bbSetup_sdhPowers (q := 7) (k := 3) (1 : ZMod 7) (1 : ZMod 7) ψ rfl
    2 β Finset.univ xs hcard hγ
  have hsdh : IsSDHPair
      (⟨data.g₁', data.g₂', 1, 1, 1, data.w', pair⟩ :
        GroupPublicKey (ZMod 7) (ZMod 7) (ZMod 7) 7)
      (mkMemberKey data.g₁' 2 3) :=
    isSDHPair_mkMemberKey _ 2 3 hw' h23
  have hfresh : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      (mkMemberKey data.g₁' 2 3).x ≠ xs i := by
    intro i _
    fin_cases i
    · exact h31
    · exact h34
  have hnd : ∀ a : ZMod 7, pair a 1 = 0 → a = 0 := fun a ha => by simpa [pair] using ha
  have hsol := bbExtractSDH_sound (q := 7) (k := 3) (1 : ZMod 7) (1 : ZMod 7) pair ψ rfl
    h10 hnd 2 β Finset.univ xs hcard hγ 1 1 1 _ hsdh hfresh
  ext
  · rw [hsol.2]
    simp only [bbExtractSDH, mkMemberKey, smul_eq_mul, mul_one]
    exact inv_eq_of_mul_eq_one_right rfl
  · rfl

end Cslib.Crypto.Protocols.BBS04GroupSig
