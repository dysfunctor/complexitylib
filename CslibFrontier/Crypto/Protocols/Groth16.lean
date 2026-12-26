/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing

/-!
# R1CS-to-QAP Compilation and Groth16 Pairing Verification

This module formalizes the R1CS-to-QAP algebraic core, completeness, rerandomization, and exact
finite-`PMF` perfect zero-knowledge simulation of Groth16 (Groth, EUROCRYPT 2016) over additive
`ZMod q`-modules `G₁`, `G₂`, `GT` equipped with a bilinear pairing
`pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`.

## Overview

1. **Rank-1 Constraint Systems (`R1CS`) and Quadratic Arithmetic Programs (`QAP`):**
   - `R1CS q m ℓ n` records `m` multiplicative constraints over the constant-`1` wire (`a₀ = 1`),
     `ℓ` public instance wires, and `n` private witness wires (`Fin (ℓ + 1 + n)` indexed via
     `Fin.append (Fin.cons 1 pub) priv`), with decidable satisfaction predicate `R1CS.Satisfies`.
   - `QAP q ℓ n` holds wire polynomials `u, v, w : Fin (ℓ + 1 + n) → Polynomial (ZMod q)` and a
     target polynomial `target : Polynomial (ZMod q)`, with `QAP.evalLin`, `QAP.residual`, and
     divisibility predicate `QAP.Satisfies`.
   - Given `m` distinct roots `roots : Fin m → ZMod q` (`Function.Injective roots`) over a prime
     field `ZMod q`, `R1CS.toQAP` sets the target polynomial to Mathlib's nodal vanishing
     polynomial `Lagrange.nodal Finset.univ roots = ∏ j, (X - C (roots j))` and builds the
     Lagrange-interpolated wire polynomials via Mathlib's `Lagrange.interpolate`.
   - `R1CS.toQAP_satisfies_iff` proves `(inst.toQAP roots).Satisfies pub priv ↔
     inst.Satisfies pub priv` via `Lagrange.nodal_dvd_iff_eval_eq_zero`, and
     `R1CS.toQAP_quotient_coeff_eq_zero` establishes the quotient degree bound
     `∀ k, m ≤ k → h.coeff k = 0`.

2. **Groth16 SRS, Prover, Verifier, Non-Degeneracy, and Completeness:**
   - Named structures `Trapdoor`, `ProvingKey`, `VerifyingKey`, and `Proof` (with handwritten
     `DecidableEq` on `Proof`), trapdoor validity predicates `Trapdoor.ValidScalars`
     (`α, β, γ, δ ≠ 0 ∧ γ ≠ δ`) and `Trapdoor.Valid` (`td.ValidScalars ∧ qap.target.eval τ ≠ 0`,
     characterized on `R1CS.toQAP` by `Trapdoor.valid_toQAP_iff`), setup functions `setupPK` /
     `setupVK`, computable prover `prove` (taking quotient coefficients `hCoeff : Fin d → ZMod q`
     and blinding scalars `r, s : ZMod q`, without access to `Trapdoor`), and decidable pairing
     verifier `verify` (enforcing non-degenerate `vk.alphaBetaGT ≠ 0`, `vk.gammaG2 ≠ 0`,
     `vk.deltaG2 ≠ 0`, `vk.gammaG2 ≠ vk.deltaG2` together with the constant-`1` wire pairing check
     `vk.icG1 0 + ∑ i, pub i • vk.icG1 i.succ`).
   - `setup_nondegenerate_iff` characterizes SRS non-degeneracy (`vk` non-degenerate and
     `pk.hG1 0 ≠ 0`) as `pair g₁ g₂ ≠ 0 ∧ td.Valid qap`, and `verify_prove_iff` gives the exact
     verification criterion for `prove` on `(setupPK, setupVK)`.
   - `verify_prove` proves exact completeness for every non-degenerate pairing (`pair g₁ g₂ ≠ 0`),
     every valid trapdoor scalar tuple (`td.ValidScalars`), every satisfied QAP instance/witness
     with quotient degree `< d`, and all blinding scalars `r, s`.
   - `exists_proof_of_r1cs_satisfies` combines R1CS-to-QAP compilation, the quotient degree bound
     `d = m`, and `verify_prove` end to end.

3. **Proof Rerandomization and Exact `PMF` Perfect Zero-Knowledge Simulation:**
   - `rerand` rerandomizes any `Proof` using `r₁ : (ZMod q)ˣ` and `r₂ : ZMod q` given only `vk`,
     preserving verification (`verify_rerand`, valid over any modulus `q`).
   - `simProof` constructs a proof from `(td, pub, aRand, bRand)` without any private witness or
     quotient polynomial, and always passes `verify` (`verify_simProof`).
   - `proveDist_eq_simDist` proves exact `PMF` equality between `proveDist` (uniform blinding
     `(r, s)`) and `simDist` (uniform `(aRand, bRand)`) whenever `td.delta ≠ 0`, yielding
     `proveDist_witnessIndistinguishable` as an immediate corollary.

## Main definitions

* `Cslib.Crypto.Protocols.Groth16.R1CS`, `Cslib.Crypto.Protocols.Groth16.R1CS.Satisfies`: rank-1
  constraint system and decidable satisfaction predicate.
* `Cslib.Crypto.Protocols.Groth16.QAP`, `Cslib.Crypto.Protocols.Groth16.QAP.evalLin`,
  `Cslib.Crypto.Protocols.Groth16.QAP.residual`, `Cslib.Crypto.Protocols.Groth16.QAP.Satisfies`:
  quadratic arithmetic program, linear wire combination, residual polynomial, and divisibility
  satisfaction.
* `Cslib.Crypto.Protocols.Groth16.R1CS.toQAP`: Lagrange-interpolated R1CS-to-QAP compilation.
* `Cslib.Crypto.Protocols.Groth16.Trapdoor`,
  `Cslib.Crypto.Protocols.Groth16.Trapdoor.ValidScalars`,
  `Cslib.Crypto.Protocols.Groth16.Trapdoor.Valid`,
  `Cslib.Crypto.Protocols.Groth16.ProvingKey`, `Cslib.Crypto.Protocols.Groth16.VerifyingKey`,
  `Cslib.Crypto.Protocols.Groth16.Proof`: Groth16 trapdoor, trapdoor validity predicates,
  structured reference string, and proof.
* `Cslib.Crypto.Protocols.Groth16.wireCombo`, `Cslib.Crypto.Protocols.Groth16.setupPK`,
  `Cslib.Crypto.Protocols.Groth16.setupVK`, `Cslib.Crypto.Protocols.Groth16.prove`,
  `Cslib.Crypto.Protocols.Groth16.verify`, `Cslib.Crypto.Protocols.Groth16.rerand`,
  `Cslib.Crypto.Protocols.Groth16.simProof`, `Cslib.Crypto.Protocols.Groth16.proveDist`,
  `Cslib.Crypto.Protocols.Groth16.simDist`: setup, prover, verifier, rerandomizer, trapdoor
  simulator, and their induced `PMF`s.

## Main results

* `Cslib.Crypto.Protocols.Groth16.R1CS.toQAP_satisfies_iff`,
  `Cslib.Crypto.Protocols.Groth16.R1CS.toQAP_quotient_coeff_eq_zero`: R1CS ↔ QAP equivalence and
  quotient degree bound `d = m`.
* `Cslib.Crypto.Protocols.Groth16.Trapdoor.valid_toQAP_iff`,
  `Cslib.Crypto.Protocols.Groth16.setup_nondegenerate_iff`,
  `Cslib.Crypto.Protocols.Groth16.verify_prove_iff`: trapdoor root-avoidance characterization,
  exact SRS non-degeneracy equivalence, and exact verification criterion for `prove`.
* `Cslib.Crypto.Protocols.Groth16.verify_simProof`,
  `Cslib.Crypto.Protocols.Groth16.prove_setupPK_eq_simProof`,
  `Cslib.Crypto.Protocols.Groth16.verify_prove`,
  `Cslib.Crypto.Protocols.Groth16.exists_proof_of_r1cs_satisfies`: simulator validity, exact
  prover-to-simulator scalar correspondence, Groth16 completeness, and end-to-end R1CS completeness.
* `Cslib.Crypto.Protocols.Groth16.verify_rerand`: proof rerandomization preserves verification.
* `Cslib.Crypto.Protocols.Groth16.proveDist_eq_simDist`,
  `Cslib.Crypto.Protocols.Groth16.proveDist_witnessIndistinguishable`: exact `PMF` perfect
  zero-knowledge simulation and witness indistinguishability.

## Scope

This module is a standalone algebraic and exact-`PMF` core covering the R1CS-to-QAP reduction,
Groth16 setup/prover/verifier equations, completeness, rerandomization, and exact finite-`PMF`
perfect zero-knowledge simulation. Generic group model (GGM) and algebraic group model (AGM)
knowledge soundness, trusted-setup multiparty ceremonies, elliptic-curve encodings, and
polynomial-time complexity bounds are out of scope. No primary-source section/theorem locators
or `CslibFrontierResults/` registration entries are claimed.

Perfect zero knowledge (`proveDist_eq_simDist`) needs only `td.delta ≠ 0`: it imposes no condition
on `γ`, on the pairing, or on the group order, because every real proof equals a simulated proof
at affinely shifted scalars (`prove_setupPK_eq_simProof`).

## References

* J. Groth, *On the Size of Pairing-Based Non-interactive Arguments*, EUROCRYPT 2016.
-/

public section

namespace Cslib.Crypto.Protocols.Groth16

open Cslib.Probability Polynomial

/-! ### R1CS and QAP definitions -/

/-- A Rank-1 Constraint System (`R1CS`) over `ZMod q` with `m` constraints, a leading constant-`1`
wire, `ℓ` public wires, and `n` private witness wires (total `ℓ + 1 + n` wires ordered as
`Fin.append (Fin.cons 1 pub) priv`). -/
structure R1CS (q m ℓ n : ℕ) where
  /-- Left input wire coefficient matrix `A`. -/
  matA : Fin m → Fin (ℓ + 1 + n) → ZMod q
  /-- Right input wire coefficient matrix `B`. -/
  matB : Fin m → Fin (ℓ + 1 + n) → ZMod q
  /-- Output wire coefficient matrix `C`. -/
  matC : Fin m → Fin (ℓ + 1 + n) → ZMod q

/-- Satisfaction of an `R1CS` by public input `pub` and private witness `priv`: every constraint
row satisfies `⟨a, A_j⟩ * ⟨a, B_j⟩ = ⟨a, C_j⟩` for `a = Fin.append (Fin.cons 1 pub) priv`. -/
@[expose] def R1CS.Satisfies {q m ℓ n : ℕ} (inst : R1CS q m ℓ n)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) : Prop :=
  ∀ j : Fin m,
    (∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * inst.matA j i) *
      (∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * inst.matB j i) =
    ∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * inst.matC j i

/-- Decidability of `R1CS.Satisfies`. -/
instance instDecidableR1CSSatisfies {q m ℓ n : ℕ} (inst : R1CS q m ℓ n)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) :
    Decidable (inst.Satisfies pub priv) :=
  inferInstanceAs (Decidable (∀ j : Fin m,
    (∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * inst.matA j i) *
      (∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * inst.matB j i) =
    ∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * inst.matC j i))

/-- A Quadratic Arithmetic Program (`QAP`) over `ZMod q` with a leading constant-`1` wire, `ℓ`
public wires, and `n` private wires. -/
structure QAP (q ℓ n : ℕ) where
  /-- Left wire polynomials `u_i(X)`. -/
  u : Fin (ℓ + 1 + n) → Polynomial (ZMod q)
  /-- Right wire polynomials `v_i(X)`. -/
  v : Fin (ℓ + 1 + n) → Polynomial (ZMod q)
  /-- Output wire polynomials `w_i(X)`. -/
  w : Fin (ℓ + 1 + n) → Polynomial (ZMod q)
  /-- Target vanishing polynomial `t(X)`. -/
  target : Polynomial (ZMod q)

/-- Linear combination `∑ i, C (assignment i) * polys i` of wire polynomials. -/
@[expose] noncomputable def QAP.evalLin {q k : ℕ} (polys : Fin k → Polynomial (ZMod q))
    (assignment : Fin k → ZMod q) : Polynomial (ZMod q) :=
  ∑ i : Fin k, C (assignment i) * polys i

/-- Residual polynomial `(∑ a_i u_i) * (∑ a_i v_i) - ∑ a_i w_i` for
`a = Fin.append (Fin.cons 1 pub) priv`. -/
@[expose] noncomputable def QAP.residual {q ℓ n : ℕ} (qap : QAP q ℓ n)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) : Polynomial (ZMod q) :=
  QAP.evalLin qap.u (Fin.append (Fin.cons 1 pub) priv) *
    QAP.evalLin qap.v (Fin.append (Fin.cons 1 pub) priv) -
    QAP.evalLin qap.w (Fin.append (Fin.cons 1 pub) priv)

/-- Satisfaction of a `QAP`: the target polynomial divides `qap.residual pub priv`. -/
@[expose] def QAP.Satisfies {q ℓ n : ℕ} (qap : QAP q ℓ n)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) : Prop :=
  qap.target ∣ qap.residual pub priv

/-- Evaluation of `QAP.evalLin` at a point `x : ZMod q`. -/
private theorem eval_evalLin {q k : ℕ} (polys : Fin k → Polynomial (ZMod q))
    (assignment : Fin k → ZMod q) (x : ZMod q) :
    (QAP.evalLin polys assignment).eval x = ∑ i : Fin k, assignment i * (polys i).eval x := by
  rw [QAP.evalLin, ← coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [coe_evalRingHom, eval_mul, eval_C]

/-! ### R1CS-to-QAP compilation -/

section R1CSToQAP

variable {q m ℓ n : ℕ}

/-- Lagrange-interpolated `QAP` compiled from an `R1CS` on `m` constraint roots `roots`. -/
@[expose] noncomputable def R1CS.toQAP [Fact q.Prime] (inst : R1CS q m ℓ n)
    (roots : Fin m → ZMod q) : QAP q ℓ n where
  u i := Lagrange.interpolate Finset.univ roots (fun j => inst.matA j i)
  v i := Lagrange.interpolate Finset.univ roots (fun j => inst.matB j i)
  w i := Lagrange.interpolate Finset.univ roots (fun j => inst.matC j i)
  target := Lagrange.nodal Finset.univ roots

/-- Evaluation of a Lagrange-interpolated linear combination at node `roots j`. -/
private theorem eval_evalLin_interpolate [Fact q.Prime] {k : ℕ} {roots : Fin m → ZMod q}
    (hinj : Function.Injective roots) (mat : Fin m → Fin k → ZMod q)
    (assignment : Fin k → ZMod q) (j : Fin m) :
    (QAP.evalLin (fun i => Lagrange.interpolate Finset.univ roots (fun r => mat r i))
      assignment).eval (roots j) = ∑ i : Fin k, assignment i * mat j i := by
  rw [eval_evalLin]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Lagrange.eval_interpolate_at_node _ hinj.injOn (Finset.mem_univ j)]

/-- **R1CS ↔ QAP equivalence**: for any `m` distinct roots over prime `ZMod q`, `(inst.toQAP roots)`
is satisfied by `(pub, priv)` if and only if `inst` is satisfied by `(pub, priv)`. -/
theorem R1CS.toQAP_satisfies_iff [Fact q.Prime] (inst : R1CS q m ℓ n)
    {roots : Fin m → ZMod q} (hinj : Function.Injective roots)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) :
    (inst.toQAP roots).Satisfies pub priv ↔ inst.Satisfies pub priv := by
  have hvs : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      fun i j => IsUnit (roots i - roots j) :=
    fun _ _ _ _ hij => (sub_ne_zero.mpr (hinj.ne hij)).isUnit
  rw [QAP.Satisfies, R1CS.toQAP, Lagrange.nodal_dvd_iff_eval_eq_zero hvs, R1CS.Satisfies]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun j => ?_
  simp only [QAP.residual, eval_sub, eval_mul, eval_evalLin_interpolate hinj, sub_eq_zero]

/-- `natDegree` bound `< m' + 1` for a linear combination of `(m' + 1)`-node Lagrange
interpolants. -/
private theorem natDegree_evalLin_interpolate_lt [Fact q.Prime] {m' k : ℕ}
    {roots : Fin (m' + 1) → ZMod q} (hinj : Function.Injective roots)
    (mat : Fin (m' + 1) → Fin k → ZMod q) (assignment : Fin k → ZMod q) :
    (QAP.evalLin (fun i => Lagrange.interpolate Finset.univ roots (fun r => mat r i))
      assignment).natDegree < m' + 1 := by
  have _ (i : Fin k) :=
    Lagrange.degree_interpolate_lt (fun r => mat r i) (s := Finset.univ) (v := roots) hinj.injOn
  nat_degree [QAP.evalLin]

/-- **Quotient degree bound**: for any quotient `h` witnessing
`(inst.toQAP roots).residual pub priv = Lagrange.nodal Finset.univ roots * h` on distinct roots
`roots`, every coefficient of `h` at index `k ≥ m` is `0` (so an SRS of size `d = m` suffices for
every `m`, including `m = 0`). -/
theorem R1CS.toQAP_quotient_coeff_eq_zero [Fact q.Prime] (inst : R1CS q m ℓ n)
    {roots : Fin m → ZMod q} (hinj : Function.Injective roots)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) {h : Polynomial (ZMod q)}
    (hres : (inst.toQAP roots).residual pub priv = Lagrange.nodal Finset.univ roots * h) :
    ∀ k : ℕ, m ≤ k → h.coeff k = 0 := by
  intro k hk
  by_cases hh : h = 0
  · rw [hh, coeff_zero]
  · cases m with
    | zero =>
      have hz : (inst.toQAP roots).residual pub priv = 0 := by
        simp only [QAP.residual, QAP.evalLin, R1CS.toQAP, Lagrange.interpolate_apply,
          Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_self]
      have h1 : Lagrange.nodal Finset.univ roots = 1 := by
        simp only [Finset.univ_eq_empty, Lagrange.nodal_empty]
      rw [hz, h1, one_mul] at hres
      exact (hh hres.symm).elim
    | succ m' =>
      have hu : (QAP.evalLin (inst.toQAP roots).u (Fin.append (Fin.cons 1 pub) priv)).natDegree <
          m' + 1 :=
        natDegree_evalLin_interpolate_lt hinj _ _
      have hv : (QAP.evalLin (inst.toQAP roots).v (Fin.append (Fin.cons 1 pub) priv)).natDegree <
          m' + 1 :=
        natDegree_evalLin_interpolate_lt hinj _ _
      have hw : (QAP.evalLin (inst.toQAP roots).w (Fin.append (Fin.cons 1 pub) priv)).natDegree <
          m' + 1 :=
        natDegree_evalLin_interpolate_lt hinj _ _
      have hresDeg : ((inst.toQAP roots).residual pub priv).natDegree < 2 * (m' + 1) := by
        nat_degree [QAP.residual]
      have hprodDeg :
          (Lagrange.nodal Finset.univ roots * h).natDegree = m' + 1 + h.natDegree := by
        rw [Lagrange.nodal_monic.natDegree_mul' hh, Lagrange.natDegree_nodal,
          Finset.card_univ, Fintype.card_fin]
      rw [hres, hprodDeg] at hresDeg
      exact coeff_eq_zero_of_natDegree_lt (by omega)

end R1CSToQAP

/-! ### Groth16 structures, setup, prover, verifier, rerandomization, and simulator -/

/-- Toxic-waste trapdoor `(α, β, γ, δ, τ)` sampled during Groth16 trusted setup. -/
structure Trapdoor (q : ℕ) where
  /-- Pairing shift scalar `α`. -/
  alpha : ZMod q
  /-- Pairing shift scalar `β`. -/
  beta : ZMod q
  /-- Public-input separation scalar `γ`. -/
  gamma : ZMod q
  /-- Witness/blinding separation scalar `δ`. -/
  delta : ZMod q
  /-- Secret evaluation point `τ`. -/
  tau : ZMod q

/-- A Groth16 trapdoor has valid verifying-key scalars when `α, β, γ, δ` are all nonzero and the
public-input and witness separation scalars are distinct (`γ ≠ δ`). -/
@[expose] def Trapdoor.ValidScalars {q : ℕ} (td : Trapdoor q) : Prop :=
  td.alpha ≠ 0 ∧ td.beta ≠ 0 ∧ td.gamma ≠ 0 ∧ td.delta ≠ 0 ∧ td.gamma ≠ td.delta

/-- A Groth16 trapdoor is valid for a `QAP` when its scalars are valid (`α, β, γ, δ ≠ 0` and
`γ ≠ δ`) and the secret evaluation point `τ` is not a root of `qap.target`
(`qap.target.eval τ ≠ 0`). -/
@[expose] def Trapdoor.Valid {q ℓ n : ℕ} (td : Trapdoor q) (qap : QAP q ℓ n) : Prop :=
  td.ValidScalars ∧ qap.target.eval td.tau ≠ 0

/-- Groth16 proving key (structured reference string) for a leading constant-`1` wire, `ℓ` public
wires, `n` private wires, and quotient polynomials of coefficient length `d`. -/
structure ProvingKey (ℓ n d : ℕ) (G₁ G₂ : Type*) where
  /-- Element `α • g₁`. -/
  alphaG1 : G₁
  /-- Element `β • g₁`. -/
  betaG1 : G₁
  /-- Element `β • g₂`. -/
  betaG2 : G₂
  /-- Element `δ • g₁`. -/
  deltaG1 : G₁
  /-- Element `δ • g₂`. -/
  deltaG2 : G₂
  /-- Wire evaluations `u_i(τ) • g₁`. -/
  uG1 : Fin (ℓ + 1 + n) → G₁
  /-- Wire evaluations `v_i(τ) • g₁`. -/
  vG1 : Fin (ℓ + 1 + n) → G₁
  /-- Wire evaluations `v_i(τ) • g₂`. -/
  vG2 : Fin (ℓ + 1 + n) → G₂
  /-- Private-wire combinations `((β u_{ℓ+1+j}(τ) + α v_{ℓ+1+j}(τ) + w_{ℓ+1+j}(τ)) * δ⁻¹) • g₁`. -/
  lG1 : Fin n → G₁
  /-- Quotient powers `(τ ^ k * t(τ) * δ⁻¹) • g₁` for `k < d`. -/
  hG1 : Fin d → G₁

/-- Groth16 verifying key for a leading constant-`1` wire and `ℓ` public wires. -/
structure VerifyingKey (ℓ : ℕ) (G₁ G₂ GT : Type*) where
  /-- Precomputed target-group element `pair (α • g₁) (β • g₂)`. -/
  alphaBetaGT : GT
  /-- Element `γ • g₂`. -/
  gammaG2 : G₂
  /-- Element `δ • g₂`. -/
  deltaG2 : G₂
  /-- Instance-wire combinations `((β u_i(τ) + α v_i(τ) + w_i(τ)) * γ⁻¹) • g₁` for `i ≤ ℓ`
  (`i = 0` is the constant-`1` wire). -/
  icG1 : Fin (ℓ + 1) → G₁

/-- A Groth16 proof `(A, B, C) ∈ G₁ × G₂ × G₁`. -/
@[ext]
structure Proof (G₁ G₂ : Type*) where
  /-- First proof element `A ∈ G₁`. -/
  elemA : G₁
  /-- Second proof element `B ∈ G₂`. -/
  elemB : G₂
  /-- Third proof element `C ∈ G₁`. -/
  elemC : G₁

/-- Handwritten decidable equality for `Proof` so client modules can evaluate with `decide`. -/
instance instDecidableEqProof {G₁ G₂ : Type*} [DecidableEq G₁] [DecidableEq G₂] :
    DecidableEq (Proof G₁ G₂)
  | ⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩ =>
    if ha : a₁ = a₂ then
      if hb : b₁ = b₂ then
        if hc : c₁ = c₂ then
          isTrue (by subst ha hb hc; rfl)
        else isFalse (fun h => hc (by cases h; rfl))
      else isFalse (fun h => hb (by cases h; rfl))
    else isFalse (fun h => ha (by cases h; rfl))

section CoreOps

variable {q ℓ n d : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Scalar wire combination `β * u_i(τ) + α * v_i(τ) + w_i(τ)` shared by setup and simulation. -/
@[expose] noncomputable def wireCombo (qap : QAP q ℓ n) (td : Trapdoor q) (i : Fin (ℓ + 1 + n)) :
    ZMod q :=
  td.beta * (qap.u i).eval td.tau + td.alpha * (qap.v i).eval td.tau + (qap.w i).eval td.tau

/-- Construct the Groth16 proving key from a `QAP`, quotient length `d`, generators `(g₁, g₂)`,
and trapdoor `td`. -/
@[expose] noncomputable def setupPK (qap : QAP q ℓ n) (d : ℕ) (g₁ : G₁) (g₂ : G₂)
    (td : Trapdoor q) : ProvingKey ℓ n d G₁ G₂ where
  alphaG1 := td.alpha • g₁
  betaG1 := td.beta • g₁
  betaG2 := td.beta • g₂
  deltaG1 := td.delta • g₁
  deltaG2 := td.delta • g₂
  uG1 i := (qap.u i).eval td.tau • g₁
  vG1 i := (qap.v i).eval td.tau • g₁
  vG2 i := (qap.v i).eval td.tau • g₂
  lG1 j := (wireCombo qap td (Fin.natAdd (ℓ + 1) j) * td.delta⁻¹) • g₁
  hG1 k := (td.tau ^ k.val * qap.target.eval td.tau * td.delta⁻¹) • g₁

/-- Construct the Groth16 verifying key from a `QAP`, pairing `pair`, generators `(g₁, g₂)`, and
trapdoor `td`. -/
@[expose] noncomputable def setupVK (qap : QAP q ℓ n) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (td : Trapdoor q) : VerifyingKey ℓ G₁ G₂ GT where
  alphaBetaGT := pair (td.alpha • g₁) (td.beta • g₂)
  gammaG2 := td.gamma • g₂
  deltaG2 := td.delta • g₂
  icG1 i := (wireCombo qap td (Fin.castAdd n i) * td.gamma⁻¹) • g₁

/-- Computable Groth16 prover taking only the proving key `pk`, public input `pub`, private witness
`priv`, quotient coefficients `hCoeff : Fin d → ZMod q`, and blinding scalars `r, s : ZMod q`. -/
@[expose] def prove (pk : ProvingKey ℓ n d G₁ G₂) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q)
    (hCoeff : Fin d → ZMod q) (r s : ZMod q) : Proof G₁ G₂ where
  elemA :=
    pk.alphaG1 +
      (∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i • pk.uG1 i) +
      r • pk.deltaG1
  elemB :=
    pk.betaG2 +
      (∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i • pk.vG2 i) +
      s • pk.deltaG2
  elemC :=
    (∑ j : Fin n, priv j • pk.lG1 j) +
    (∑ k : Fin d, hCoeff k • pk.hG1 k) +
    s • (pk.alphaG1 +
      (∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i • pk.uG1 i) +
      r • pk.deltaG1) +
    r • (pk.betaG1 + ∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i • pk.vG1 i)

/-- Groth16 pairing verification predicate: requires a non-degenerate verifying key
(`αβ ≠ 0`, `γ₂ ≠ 0`, `δ₂ ≠ 0`, `γ₂ ≠ δ₂`) and the pairing equation
`pair A B = αβ + pair (IC_0 + ∑ i, pub i • IC_{i+1}) γ₂ + pair C δ₂`. -/
@[expose] def verify (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (vk : VerifyingKey ℓ G₁ G₂ GT)
    (pub : Fin ℓ → ZMod q) (prf : Proof G₁ G₂) : Prop :=
  vk.alphaBetaGT ≠ 0 ∧ vk.gammaG2 ≠ 0 ∧ vk.deltaG2 ≠ 0 ∧ vk.gammaG2 ≠ vk.deltaG2 ∧
  pair prf.elemA prf.elemB =
    vk.alphaBetaGT +
      pair (vk.icG1 0 + ∑ i : Fin ℓ, pub i • vk.icG1 i.succ) vk.gammaG2 +
      pair prf.elemC vk.deltaG2

/-- Decidability of `verify`. -/
instance instDecidableVerify [DecidableEq G₂] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (vk : VerifyingKey ℓ G₁ G₂ GT) (pub : Fin ℓ → ZMod q) (prf : Proof G₁ G₂) :
    Decidable (verify pair vk pub prf) :=
  inferInstanceAs (Decidable (
    vk.alphaBetaGT ≠ 0 ∧ vk.gammaG2 ≠ 0 ∧ vk.deltaG2 ≠ 0 ∧ vk.gammaG2 ≠ vk.deltaG2 ∧
    pair prf.elemA prf.elemB =
      vk.alphaBetaGT +
        pair (vk.icG1 0 + ∑ i : Fin ℓ, pub i • vk.icG1 i.succ) vk.gammaG2 +
        pair prf.elemC vk.deltaG2))

/-- Publicly computable Groth16 proof rerandomization using `r₁ : (ZMod q)ˣ` and `r₂ : ZMod q`. -/
@[expose] def rerand (vk : VerifyingKey ℓ G₁ G₂ GT) (prf : Proof G₁ G₂)
    (r₁ : (ZMod q)ˣ) (r₂ : ZMod q) : Proof G₁ G₂ where
  elemA := (r₁ : ZMod q) • prf.elemA
  elemB := ((r₁⁻¹ : (ZMod q)ˣ) : ZMod q) • prf.elemB + r₂ • vk.deltaG2
  elemC := prf.elemC + (r₂ * (r₁ : ZMod q)) • prf.elemA

/-- **Rerandomization preserves verification** (valid over every modulus `q`, using only `vk`). -/
theorem verify_rerand (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (vk : VerifyingKey ℓ G₁ G₂ GT)
    (pub : Fin ℓ → ZMod q) (prf : Proof G₁ G₂) (r₁ : (ZMod q)ˣ) (r₂ : ZMod q)
    (hver : verify pair vk pub prf) :
    verify pair vk pub (rerand vk prf r₁ r₂) := by
  rw [verify] at hver
  rcases hver with ⟨hαβ, hγ, hδ, hγδ, heq⟩
  refine ⟨hαβ, hγ, hδ, hγδ, ?_⟩
  rw [rerand]
  have hunit : ((r₁⁻¹ : (ZMod q)ˣ) : ZMod q) * (r₁ : ZMod q) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [map_add, map_smul, LinearMap.smul_apply, LinearMap.add_apply, smul_smul, hunit,
    one_smul]
  rw [heq, map_add, LinearMap.add_apply, add_assoc]

/-- Zero-knowledge trapdoor simulator constructing a valid proof from `(td, pub, aRand, bRand)`
without access to any private witness or quotient polynomial. -/
@[expose] noncomputable def simProof (qap : QAP q ℓ n) (g₁ : G₁) (g₂ : G₂) (td : Trapdoor q)
    (pub : Fin ℓ → ZMod q) (aRand bRand : ZMod q) : Proof G₁ G₂ where
  elemA := aRand • g₁
  elemB := bRand • g₂
  elemC :=
    ((aRand * bRand - td.alpha * td.beta -
      (wireCombo qap td (Fin.castAdd n 0) +
        ∑ i : Fin ℓ, pub i * wireCombo qap td (Fin.castAdd n i.succ))) * td.delta⁻¹) • g₁

end CoreOps

/-! ### Completeness and exact `PMF` perfect zero-knowledge simulation -/

section PrimeSecurity

variable {q m ℓ n d : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Evaluating a polynomial `h` whose coefficients vanish at indices `k ≥ d` as a `Fin d` sum. -/
private theorem eval_eq_sum_fin {h : Polynomial (ZMod q)} {d : ℕ}
    (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0) (x : ZMod q) :
    h.eval x = ∑ k : Fin d, h.coeff k.val * x ^ k.val := by
  by_cases hh : h = 0
  · simp only [hh, eval_zero, coeff_zero, zero_mul, Finset.sum_const_zero]
  · have hlt : h.natDegree < d := by
      by_contra hge
      exact leadingCoeff_ne_zero.mpr hh (hdeg h.natDegree (Nat.le_of_not_lt hge))
    rw [eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]

/-- The quotient part of `elemC`: evaluating the `hG1` powers against the coefficients of a QAP
quotient `h` gives `(U * V - W) * δ⁻¹` for the wire evaluations `U, V, W` at `τ`. -/
private theorem sum_coeff_hG1_eq {qap : QAP q ℓ n} {pub : Fin ℓ → ZMod q} {priv : Fin n → ZMod q}
    {h : Polynomial (ZMod q)} (hres : qap.residual pub priv = qap.target * h)
    (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0) (td : Trapdoor q) :
    (∑ k : Fin d, h.coeff k.val * (td.tau ^ k.val * qap.target.eval td.tau * td.delta⁻¹)) =
      ((∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * (qap.u i).eval td.tau) *
        (∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * (qap.v i).eval td.tau) -
        (∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * (qap.w i).eval td.tau)) *
        td.delta⁻¹ := by
  have hev := congrArg (eval td.tau) hres
  simp only [QAP.residual, eval_sub, eval_mul, eval_evalLin] at hev
  rw [hev, eval_eq_sum_fin hdeg td.tau]
  sum_ring

/-- Expanding the private-wire `wireCombo` sum as the full `u, v, w` combination minus the
constant-`1` and public-input terms. -/
private theorem sum_priv_wireCombo (qap : QAP q ℓ n) (td : Trapdoor q)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) :
    ∑ j : Fin n, priv j * wireCombo qap td (Fin.natAdd (ℓ + 1) j) =
      (td.beta * (∑ i : Fin (ℓ + 1 + n),
          Fin.append (Fin.cons 1 pub) priv i * (qap.u i).eval td.tau) +
        td.alpha * (∑ i : Fin (ℓ + 1 + n),
          Fin.append (Fin.cons 1 pub) priv i * (qap.v i).eval td.tau) +
        ∑ i : Fin (ℓ + 1 + n),
          Fin.append (Fin.cons 1 pub) priv i * (qap.w i).eval td.tau) -
      (wireCombo qap td (Fin.castAdd n 0) +
        ∑ i : Fin ℓ, pub i * wireCombo qap td (Fin.castAdd n i.succ)) := by
  have hsplit : ∑ i : Fin (ℓ + 1 + n),
      Fin.append (Fin.cons 1 pub) priv i * wireCombo qap td i =
      (wireCombo qap td (Fin.castAdd n 0) +
        ∑ i : Fin ℓ, pub i * wireCombo qap td (Fin.castAdd n i.succ)) +
        ∑ j : Fin n, priv j * wireCombo qap td (Fin.natAdd (ℓ + 1) j) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, one_mul]
  have hfull : ∑ i : Fin (ℓ + 1 + n),
      Fin.append (Fin.cons 1 pub) priv i * wireCombo qap td i =
      td.beta * (∑ i : Fin (ℓ + 1 + n),
        Fin.append (Fin.cons 1 pub) priv i * (qap.u i).eval td.tau) +
      td.alpha * (∑ i : Fin (ℓ + 1 + n),
        Fin.append (Fin.cons 1 pub) priv i * (qap.v i).eval td.tau) +
      ∑ i : Fin (ℓ + 1 + n),
        Fin.append (Fin.cons 1 pub) priv i * (qap.w i).eval td.tau := by
    sum_ring [wireCombo]
  exact eq_sub_of_add_eq' (hsplit.symm.trans hfull)

/-- Verifying-key non-degeneracy is equivalent to `pair g₁ g₂ ≠ 0 ∧ td.ValidScalars`. -/
private theorem setupVK_nondegenerate_iff (qap : QAP q ℓ n)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (td : Trapdoor q) :
    let vk := setupVK qap pair g₁ g₂ td
    (vk.alphaBetaGT ≠ 0 ∧ vk.gammaG2 ≠ 0 ∧ vk.deltaG2 ≠ 0 ∧ vk.gammaG2 ≠ vk.deltaG2) ↔
      pair g₁ g₂ ≠ 0 ∧ td.ValidScalars := by
  dsimp only [setupVK, Trapdoor.ValidScalars]
  have hαβ : pair (td.alpha • g₁) (td.beta • g₂) = (td.alpha * td.beta) • pair g₁ g₂ := by
    simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [hαβ]
  constructor
  · rintro ⟨h1, hγ, hδ, hγδ⟩
    have hmul : td.alpha * td.beta ≠ 0 := left_ne_zero_of_smul h1
    exact ⟨right_ne_zero_of_smul h1, left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul,
      left_ne_zero_of_smul hγ, left_ne_zero_of_smul hδ, fun h => hγδ (by rw [h])⟩
  · rintro ⟨hpair, hα, hβ, hγ, hδ, hγδ⟩
    have hg₂ : g₂ ≠ 0 := fun h => hpair (by rw [h, map_zero])
    refine ⟨smul_ne_zero (mul_ne_zero hα hβ) hpair, smul_ne_zero hγ hg₂, smul_ne_zero hδ hg₂,
      fun h => hγδ ?_⟩
    have hsub : (td.gamma - td.delta) • g₂ = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg₂)

/-- A trapdoor is valid for `inst.toQAP roots` iff its scalars are valid and `τ` avoids every
constraint root `roots j`. -/
theorem Trapdoor.valid_toQAP_iff (inst : R1CS q m ℓ n) (roots : Fin m → ZMod q)
    (td : Trapdoor q) :
    td.Valid (inst.toQAP roots) ↔ td.ValidScalars ∧ ∀ j : Fin m, td.tau ≠ roots j := by
  simp only [Trapdoor.Valid, R1CS.toQAP, ne_eq, Lagrange.eval_nodal_eq_zero_iff, Finset.mem_univ,
    true_and, not_exists]
  exact and_congr_right fun _ => forall_congr' fun _ => ne_comm

/-- **SRS non-degeneracy**: for `0 < d`, `(setupPK qap d g₁ g₂ td, setupVK qap pair g₁ g₂ td)` has
non-degenerate verifying-key elements and nonzero `hG1 0` if and only if `pair g₁ g₂ ≠ 0` and
`td.Valid qap`. -/
theorem setup_nondegenerate_iff (qap : QAP q ℓ n)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    (td : Trapdoor q) (hd : 0 < d) :
    let pk := setupPK qap d g₁ g₂ td
    let vk := setupVK qap pair g₁ g₂ td
    (vk.alphaBetaGT ≠ 0 ∧ vk.gammaG2 ≠ 0 ∧ vk.deltaG2 ≠ 0 ∧
      vk.gammaG2 ≠ vk.deltaG2 ∧ pk.hG1 ⟨0, hd⟩ ≠ 0) ↔
      pair g₁ g₂ ≠ 0 ∧ td.Valid qap := by
  dsimp only [Trapdoor.Valid]
  have hvk := setupVK_nondegenerate_iff qap pair g₁ g₂ td
  dsimp only at hvk
  constructor
  · rintro ⟨h1, h2, h3, h4, hh⟩
    obtain ⟨hpair, hsc⟩ := hvk.mp ⟨h1, h2, h3, h4⟩
    simp only [setupPK, pow_zero, one_mul] at hh
    exact ⟨hpair, hsc, left_ne_zero_of_mul (left_ne_zero_of_smul hh)⟩
  · rintro ⟨hpair, hsc, htau⟩
    obtain ⟨h1, h2, h3, h4⟩ := hvk.mpr ⟨hpair, hsc⟩
    obtain ⟨_, _, _, hδ, _⟩ := hsc
    have hg₁ : g₁ ≠ 0 := fun h => hpair (by rw [h, map_zero, LinearMap.zero_apply])
    refine ⟨h1, h2, h3, h4, ?_⟩
    simp only [setupPK, pow_zero, one_mul]
    exact smul_ne_zero (mul_ne_zero htau (inv_ne_zero hδ)) hg₁

/-- Canceling `γ` against `γ⁻¹` across the constant-`1` and public-input `wireCombo` terms. -/
private theorem gamma_mul_icSum (qap : QAP q ℓ n) {td : Trapdoor q} (hγ : td.gamma ≠ 0)
    (pub : Fin ℓ → ZMod q) :
    td.gamma * (wireCombo qap td (Fin.castAdd n 0) * td.gamma⁻¹ +
        ∑ i : Fin ℓ, pub i * (wireCombo qap td (Fin.castAdd n i.succ) * td.gamma⁻¹)) =
      wireCombo qap td (Fin.castAdd n 0) +
        ∑ i : Fin ℓ, pub i * wireCombo qap td (Fin.castAdd n i.succ) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · field_simp [hγ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hγ]

/-- **Exact verification criterion for `prove`**: over prime `ZMod q`, `prove` on
`(setupPK, setupVK)` passes `verify` iff `pair g₁ g₂ ≠ 0`, `td.ValidScalars`, and the QAP residual
evaluated at `τ` equals `(∑ k, hCoeff k * τ ^ k) * qap.target.eval τ`. -/
theorem verify_prove_iff (qap : QAP q ℓ n) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (td : Trapdoor q) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q)
    (hCoeff : Fin d → ZMod q) (r s : ZMod q) :
    verify pair (setupVK qap pair g₁ g₂ td) pub
      (prove (setupPK qap d g₁ g₂ td) pub priv hCoeff r s) ↔
      pair g₁ g₂ ≠ 0 ∧ td.ValidScalars ∧
      (qap.residual pub priv).eval td.tau =
        (∑ k : Fin d, hCoeff k * td.tau ^ k.val) * qap.target.eval td.tau := by
  have hvk := setupVK_nondegenerate_iff qap pair g₁ g₂ td
  dsimp only at hvk
  rw [verify]
  have hcheck : pair g₁ g₂ ≠ 0 → td.ValidScalars →
      (pair (prove (setupPK qap d g₁ g₂ td) pub priv hCoeff r s).elemA
          (prove (setupPK qap d g₁ g₂ td) pub priv hCoeff r s).elemB =
        (setupVK qap pair g₁ g₂ td).alphaBetaGT +
          pair ((setupVK qap pair g₁ g₂ td).icG1 0 +
            ∑ i : Fin ℓ, pub i • (setupVK qap pair g₁ g₂ td).icG1 i.succ)
            (setupVK qap pair g₁ g₂ td).gammaG2 +
          pair (prove (setupPK qap d g₁ g₂ td) pub priv hCoeff r s).elemC
            (setupVK qap pair g₁ g₂ td).deltaG2 ↔
        (qap.residual pub priv).eval td.tau =
          (∑ k : Fin d, hCoeff k * td.tau ^ k.val) * qap.target.eval td.tau) := by
    intro hpair ⟨_, _, hγ, hδ, _⟩
    simp only [prove, setupPK, setupVK, map_smul, LinearMap.smul_apply, smul_smul,
      ← Finset.sum_smul, ← add_smul, QAP.residual, eval_sub, eval_mul, eval_evalLin]
    rw [smul_left_inj hpair]
    have hpriv : (∑ j : Fin n, priv j * (wireCombo qap td (Fin.natAdd (ℓ + 1) j) * td.delta⁻¹)) =
        (∑ j : Fin n, priv j * wireCombo qap td (Fin.natAdd (ℓ + 1) j)) * td.delta⁻¹ := by
      sum_ring
    have hquot :
        (∑ k : Fin d, hCoeff k * (td.tau ^ k.val * qap.target.eval td.tau * td.delta⁻¹)) =
        (∑ k : Fin d, hCoeff k * td.tau ^ k.val) * qap.target.eval td.tau * td.delta⁻¹ := by
      sum_ring
    rw [gamma_mul_icSum qap hγ pub, hpriv, hquot, sum_priv_wireCombo qap td pub priv]
    set U := ∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * (qap.u i).eval td.tau
    set V := ∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * (qap.v i).eval td.tau
    set W := ∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * (qap.w i).eval td.tau
    set P := wireCombo qap td (Fin.castAdd n 0) +
      ∑ i : Fin ℓ, pub i * wireCombo qap td (Fin.castAdd n i.succ)
    set H := (∑ k : Fin d, hCoeff k * td.tau ^ k.val) * qap.target.eval td.tau
    have hdiff :
        (td.beta + V + s * td.delta) * (td.alpha + U + r * td.delta) -
        (td.beta * td.alpha + P +
          td.delta * (((td.beta * U + td.alpha * V + W - P) * td.delta⁻¹ +
            H * td.delta⁻¹ + s * (td.alpha + U + r * td.delta) + r * (td.beta + V)))) =
        U * V - W - H := by
      field_simp [hδ]
      ring
    rw [← sub_eq_zero, hdiff, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4, heq⟩
    obtain ⟨hpair, hsc⟩ := hvk.mp ⟨h1, h2, h3, h4⟩
    exact ⟨hpair, hsc, (hcheck hpair hsc).mp heq⟩
  · rintro ⟨hpair, hsc, heval⟩
    obtain ⟨h1, h2, h3, h4⟩ := hvk.mpr ⟨hpair, hsc⟩
    exact ⟨h1, h2, h3, h4, (hcheck hpair hsc).mpr heval⟩

/-- **Simulator validity**: for every non-degenerate pairing (`pair g₁ g₂ ≠ 0`), valid trapdoor
scalars (`td.ValidScalars`), public input `pub`, and scalars `aRand, bRand : ZMod q`, `simProof`
passes `verify`. -/
theorem verify_simProof (qap : QAP q ℓ n) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hpair : pair g₁ g₂ ≠ 0) {td : Trapdoor q} (htd : td.ValidScalars)
    (pub : Fin ℓ → ZMod q) (aRand bRand : ZMod q) :
    verify pair (setupVK qap pair g₁ g₂ td) pub (simProof qap g₁ g₂ td pub aRand bRand) := by
  have hvk := (setupVK_nondegenerate_iff qap pair g₁ g₂ td).mpr ⟨hpair, htd⟩
  rcases hvk with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, h4, ?_⟩
  rcases htd with ⟨_, _, hγ, hδ, _⟩
  rw [setupVK, simProof]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  rw [gamma_mul_icSum qap hγ pub]
  field_simp [hδ]
  ring

/-- **Exact prover-to-simulator correspondence**: for any satisfied QAP witness `(priv, h)` with
`∀ k, d ≤ k → h.coeff k = 0` and `td.delta ≠ 0`, `prove` with blinding `(r, s)` equals `simProof`
at the affinely shifted scalars `(α + ∑ a_i u_i(τ) + r * δ, β + ∑ a_i v_i(τ) + s * δ)`. -/
theorem prove_setupPK_eq_simProof (qap : QAP q ℓ n) (g₁ : G₁) (g₂ : G₂) {td : Trapdoor q}
    (hδ : td.delta ≠ 0) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) {h : Polynomial (ZMod q)}
    (hres : qap.residual pub priv = qap.target * h) (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0)
    (r s : ZMod q) :
    prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s =
      simProof qap g₁ g₂ td pub
        (td.alpha + (∑ i : Fin (ℓ + 1 + n),
          Fin.append (Fin.cons 1 pub) priv i * (qap.u i).eval td.tau) + r * td.delta)
        (td.beta + (∑ i : Fin (ℓ + 1 + n),
          Fin.append (Fin.cons 1 pub) priv i * (qap.v i).eval td.tau) + s * td.delta) := by
  have hA : (prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s).elemA =
      (td.alpha + (∑ i : Fin (ℓ + 1 + n),
        Fin.append (Fin.cons 1 pub) priv i * (qap.u i).eval td.tau) + r * td.delta) • g₁ := by
    simp only [prove, setupPK, smul_smul, ← Finset.sum_smul, ← add_smul]
  have hB : (prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s).elemB =
      (td.beta + (∑ i : Fin (ℓ + 1 + n),
        Fin.append (Fin.cons 1 pub) priv i * (qap.v i).eval td.tau) + s * td.delta) • g₂ := by
    simp only [prove, setupPK, smul_smul, ← Finset.sum_smul, ← add_smul]
  have hC : (prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s).elemC =
      (simProof qap g₁ g₂ td pub
        (td.alpha + (∑ i : Fin (ℓ + 1 + n),
          Fin.append (Fin.cons 1 pub) priv i * (qap.u i).eval td.tau) + r * td.delta)
        (td.beta + (∑ i : Fin (ℓ + 1 + n),
          Fin.append (Fin.cons 1 pub) priv i * (qap.v i).eval td.tau) + s * td.delta)).elemC := by
    simp only [prove, setupPK, simProof, smul_smul, ← Finset.sum_smul, ← add_smul]
    congr 1
    have hpriv : (∑ j : Fin n, priv j * (wireCombo qap td (Fin.natAdd (ℓ + 1) j) * td.delta⁻¹)) =
        (∑ j : Fin n, priv j * wireCombo qap td (Fin.natAdd (ℓ + 1) j)) * td.delta⁻¹ := by
      sum_ring
    rw [hpriv, sum_priv_wireCombo qap td pub priv, sum_coeff_hG1_eq hres hdeg td]
    field_simp [hδ]
    ring
  exact Proof.ext hA hB hC

/-- **Groth16 completeness**: for every non-degenerate pairing (`pair g₁ g₂ ≠ 0`), valid trapdoor
scalars (`td.ValidScalars`), satisfied QAP witness `(priv, h)` with
`∀ k, d ≤ k → h.coeff k = 0`, and all blinding scalars `r, s : ZMod q`, `prove` passes `verify`. -/
theorem verify_prove (qap : QAP q ℓ n) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hpair : pair g₁ g₂ ≠ 0) {td : Trapdoor q} (htd : td.ValidScalars)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) {h : Polynomial (ZMod q)}
    (hres : qap.residual pub priv = qap.target * h) (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0)
    (r s : ZMod q) :
    verify pair (setupVK qap pair g₁ g₂ td) pub
      (prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s) := by
  have ⟨_, _, _, hδ, _⟩ := htd
  rw [prove_setupPK_eq_simProof qap g₁ g₂ hδ pub priv hres hdeg r s]
  exact verify_simProof qap pair g₁ g₂ hpair htd pub _ _

/-- **End-to-end R1CS completeness**: every satisfied `m`-constraint R1CS compiles via `toQAP` on
any `m` distinct roots to a Groth16 proof with SRS size `d = m` that passes `verify` for all
blinding scalars `r, s : ZMod q`. -/
theorem exists_proof_of_r1cs_satisfies (inst : R1CS q m ℓ n) {roots : Fin m → ZMod q}
    (hinj : Function.Injective roots) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hpair : pair g₁ g₂ ≠ 0) {td : Trapdoor q} (htd : td.ValidScalars)
    (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) (hsat : inst.Satisfies pub priv) :
    ∃ h : Polynomial (ZMod q),
      (∀ k : ℕ, m ≤ k → h.coeff k = 0) ∧
      ∀ r s : ZMod q,
        verify pair (setupVK (inst.toQAP roots) pair g₁ g₂ td) pub
          (prove (setupPK (inst.toQAP roots) m g₁ g₂ td) pub priv (fun k => h.coeff k.val)
            r s) := by
  obtain ⟨h, hres⟩ := (inst.toQAP_satisfies_iff hinj pub priv).mpr hsat
  have hdeg := inst.toQAP_quotient_coeff_eq_zero hinj pub priv hres
  exact ⟨h, hdeg, fun r s =>
    verify_prove (inst.toQAP roots) pair g₁ g₂ hpair htd pub priv hres hdeg r s⟩

/-- Real Groth16 proof distribution over independent uniform blinding scalars `(r, s) : ZMod q`. -/
@[expose] noncomputable def proveDist (qap : QAP q ℓ n) (d : ℕ) (g₁ : G₁) (g₂ : G₂)
    (td : Trapdoor q) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q)
    (h : Polynomial (ZMod q)) : PMF (Proof G₁ G₂) :=
  (PMF.uniformOfFintype (ZMod q)).bind fun r =>
    (PMF.uniformOfFintype (ZMod q)).map fun s =>
      prove (setupPK qap d g₁ g₂ td) pub priv (fun k => h.coeff k.val) r s

/-- Simulated Groth16 proof distribution over independent uniform `(aRand, bRand) : ZMod q`. -/
@[expose] noncomputable def simDist (qap : QAP q ℓ n) (g₁ : G₁) (g₂ : G₂) (td : Trapdoor q)
    (pub : Fin ℓ → ZMod q) : PMF (Proof G₁ G₂) :=
  (PMF.uniformOfFintype (ZMod q)).bind fun aRand =>
    (PMF.uniformOfFintype (ZMod q)).map fun bRand =>
      simProof qap g₁ g₂ td pub aRand bRand

/-- **Perfect zero-knowledge simulation (`PMF` equality)**: whenever `td.delta ≠ 0`, `proveDist`
for any valid witness `(priv, h)` with `∀ k, d ≤ k → h.coeff k = 0` is identically distributed to
`simDist`, which depends only on `(qap, g₁, g₂, td, pub)`. -/
theorem proveDist_eq_simDist (qap : QAP q ℓ n) (d : ℕ) (g₁ : G₁) (g₂ : G₂) {td : Trapdoor q}
    (hδ : td.delta ≠ 0) (pub : Fin ℓ → ZMod q) (priv : Fin n → ZMod q) {h : Polynomial (ZMod q)}
    (hres : qap.residual pub priv = qap.target * h) (hdeg : ∀ k : ℕ, d ≤ k → h.coeff k = 0) :
    proveDist qap d g₁ g₂ td pub priv h = simDist qap g₁ g₂ td pub := by
  let eA : ZMod q ≃ ZMod q :=
    (Equiv.mulRight₀ td.delta hδ).trans
      (Equiv.addLeft (td.alpha +
        ∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * (qap.u i).eval td.tau))
  let eB : ZMod q ≃ ZMod q :=
    (Equiv.mulRight₀ td.delta hδ).trans
      (Equiv.addLeft (td.beta +
        ∑ i : Fin (ℓ + 1 + n), Fin.append (Fin.cons 1 pub) priv i * (qap.v i).eval td.tau))
  rw [proveDist, simDist, PMF.uniformOfFintype_bind_map, PMF.uniformOfFintype_bind_map]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (eA.prodCongr eB), PMF.map_comp]
  exact congrArg (fun f => (PMF.uniformOfFintype (ZMod q × ZMod q)).map f)
    (_root_.funext fun p =>
      prove_setupPK_eq_simProof qap g₁ g₂ hδ pub priv hres hdeg p.fst p.snd)

/-- **Perfect witness indistinguishability**: for any two valid witnesses `(priv₁, h₁)` and
`(priv₂, h₂)` of the same public instance `pub` (with `td.delta ≠ 0`), `proveDist` produces the
exact same distribution. -/
theorem proveDist_witnessIndistinguishable (qap : QAP q ℓ n) (d : ℕ) (g₁ : G₁) (g₂ : G₂)
    {td : Trapdoor q} (hδ : td.delta ≠ 0) (pub : Fin ℓ → ZMod q)
    (priv₁ priv₂ : Fin n → ZMod q) {h₁ h₂ : Polynomial (ZMod q)}
    (hres₁ : qap.residual pub priv₁ = qap.target * h₁) (hdeg₁ : ∀ k : ℕ, d ≤ k → h₁.coeff k = 0)
    (hres₂ : qap.residual pub priv₂ = qap.target * h₂) (hdeg₂ : ∀ k : ℕ, d ≤ k → h₂.coeff k = 0) :
    proveDist qap d g₁ g₂ td pub priv₁ h₁ = proveDist qap d g₁ g₂ td pub priv₂ h₂ := by
  rw [proveDist_eq_simDist qap d g₁ g₂ hδ pub priv₁ hres₁ hdeg₁,
    proveDist_eq_simDist qap d g₁ g₂ hδ pub priv₂ hres₂ hdeg₂]

end PrimeSecurity

end Cslib.Crypto.Protocols.Groth16
