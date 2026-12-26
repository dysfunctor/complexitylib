/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev -- shake: keep
import CslibFrontier.Crypto.Computational.RLWE.CKKS.Concrete
import CslibFrontier.Crypto.Computational.RLWE.CKKS.InverseApprox -- shake: keep
import CslibFrontier.Crypto.Computational.RLWE.CKKS.SigmoidApprox
import CslibFrontier.Crypto.Computational.RLWE.CKKS.Softmax
import CslibFrontier.Crypto.Computational.RLWE.CKKS.SqrtApprox
import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.LiMicciancio
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

set_option linter.privateModule false

/-!
# Concrete Non-Vacuity Witnesses for CKKS Approximate Arithmetic FHE

Exercises the CKKS API on concrete parameters:
1. Centered lift wrap-around check (`centerLiftPoly` modulo `17`).
2. `d = 2` (`m = 1`, 1 complex slot): `decode_encode_error_le` at `Δ = 100` (`≤ 1 / 100`).
3. `d = 4` (`m = 2`, 2 complex slots): verifies cyclic slot swap under `τ_5`, encode-decode bound
   `≤ 1 / 500` at `Δ = 1000`, and end-to-end `(z₀ + z₁) * z₂` add + mul + relin + rescale
   decryption error `≤ 1 / 20` with ternary secret and non-zero fresh/KSK noise.
4. `IND-CPA^D` & Li-Micciancio witnesses (`section INDCPADAndLiMicciancio`): exercises the stateful
   `indCPADOracle` `m₀ = m₁` gate and `Eval` tracking, precision-preserving noise-flooding
   simulation and approximate-correctness bounds alongside a `B_sm > M_max` precision-loss witness,
   splitting-prime `d = 2 ^ 1, q = 17` non-unit fraction and attack witnesses, a strict-PPT `d = 1`
   ternary-secret/error 1D Module-LWE distinguisher refutation, unconditional `d = 2, q = 17`
   algebraic key recovery, and a 2-Enc/0-Dec passive break on zero-noise symmetric unit-mask CKKS.
5. Shared dyadic `m = 2` leveled approximate arithmetic witnesses
   (`section LeveledApproxWitnesses`): exercises `ckksInv`, `ckksDiv`, `ckksChebBSGS` +
   `bootstrap_modReduce_of_chebyshev`, and `ckksSoftmax` (including `r = 0` / `r_inv = 0`
   boundaries) on a single shared fixture.
6. Shared unit-slot `m = 1` approximate activation and root witnesses
   (`section UnitSlotApproxWitnesses`): exercises `ckksSqrt`, `ckksInvSqrt`, `ckksSigmoid`,
   `ckksTanh`, and `ckksSilu` (including `r = 0` / `r_inv = 0` boundaries) on a single
   parameterized fixture (`unitParams q0 Δs`).
-/

namespace CslibFrontierTests.Crypto.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS

/-- Executable sanity check on `centerLiftPoly` centered wrap-around modulo `17`. -/
example : (centerLiftPoly (q := 17) (Negacyclic.ofCoeffs ![0, 1, 16, 8])).coeffs =
    ![0, 1, -1, 8] := by decide

/-- Concrete `d = 4` (`m = 2`, 2 complex slots) leveled CKKS parameters with constant scale
`Δ = 1000`, modulus chain `q ℓ = 10 ^ 7 * 1000 ^ ℓ`, base `2 ^ 6 = 64`, `ksLen ℓ = 4 + 2 * ℓ`,
`secretBound = 1`, `kskBound = 1`, and fresh noise bound `freshBound = 4`. -/
private noncomputable def witnessParams : LeveledParams 2 where
  q ℓ := 10 ^ 7 * 1000 ^ ℓ
  q_pos _ := by positivity
  Δ _ := 1000
  Δ_pos _ := by norm_num
  scale_step ℓ := by
    have hpos : (0 : ℝ) < (10 ^ 7 : ℝ) * (1000 : ℝ) ^ ℓ := by positivity
    push_cast [pow_succ]
    field_simp [hpos.ne']
  b := 6
  ksLen ℓ := 4 + 2 * ℓ
  q_le_gadget ℓ := by
    calc 10 ^ 7 * 1000 ^ ℓ ≤ 2 ^ 24 * (2 ^ 12) ^ ℓ :=
          Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) ℓ)
      _ = 2 ^ ((4 + 2 * ℓ) * 6) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  kskBound := 1
  secretBound := 1
  freshBound := 4

private def witnessS : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]
private def witnessE : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]

private noncomputable def witnessA (ℓ : ℕ) :
    Negacyclic (ZMod (witnessParams.q ℓ)) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![3, 5, 7, 11]

private noncomputable def witnessZ₀ : Fin (2 ^ 2 / 2) → ℂ := ![1, Complex.I]
private noncomputable def witnessZ₁ : Fin (2 ^ 2 / 2) → ℂ := ![(1 / 2 : ℂ), -(1 / 2 : ℂ)]
private noncomputable def witnessZ₂ : Fin (2 ^ 2 / 2) → ℂ := ![1, -1]

private noncomputable def witnessInputs (idx : ℕ) : Fin (2 ^ 2 / 2) → ℂ :=
  match idx with | 0 => witnessZ₀ | 1 => witnessZ₁ | _ => witnessZ₂

private noncomputable def witnessInCt :
    (ℓ : ℕ) → ℕ → Ciphertext (2 ^ 2) (witnessParams.q ℓ) := fun ℓ idx =>
  encrypt (castPoly (q := witnessParams.q ℓ) witnessS) (witnessA ℓ)
    (encode (m := 2) (by decide) (witnessParams.Δ ℓ) (witnessInputs idx)) witnessE

private noncomputable def witnessRlk :
    (ℓ : ℕ) → KeySwitchKey (2 ^ 2) (witnessParams.q ℓ) (witnessParams.ksLen ℓ) := fun ℓ =>
  ⟨fun j =>
    let s' := castPoly (q := witnessParams.q ℓ) witnessS
    ⟨witnessA ℓ, witnessA ℓ * s' +
      (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.q ℓ)) • s' ^ 2 +
      castPoly (q := witnessParams.q ℓ) witnessE⟩⟩

private noncomputable def witnessRotk :
    (ℓ : ℕ) → KeySwitchKey (2 ^ 2) (witnessParams.q ℓ) (witnessParams.ksLen ℓ) := fun ℓ =>
  ⟨fun j =>
    let s' := castPoly (q := witnessParams.q ℓ) witnessS
    ⟨witnessA ℓ, witnessA ℓ * s' +
      (2 ^ (j.val * witnessParams.b) : ZMod (witnessParams.q ℓ)) •
        galoisAutomorph 5 odd_five s' +
      castPoly (q := witnessParams.q ℓ) witnessE⟩⟩

/-- Concrete non-vacuity witness at `d = 4` (`2` complex slots):
1. `canonicalEmbed_automorph_five` swaps slots `j = 0 ↔ j = 1`;
2. `decode_encode_error_le` bounds encode-decode error at `Δ = 1000` by `1 / 500`;
3. `approx_eval_error_le` evaluates `(z₀ + z₁) * z₂` (add + mul + relin + rescale) with explicit
   ternary secret, non-zero fresh/KSK noise, and final slotwise decryption error `≤ 1 / 20`. -/
theorem witness_d4 :
    let hd := pow_ne_zero 2 two_ne_zero
    let p : Negacyclic ℂ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, -1, 3]
    let c : Circuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    (canonicalEmbed (2 ^ 2) hd (galoisAutomorph 5 odd_five p) ⟨0, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨1, by decide⟩ ∧
      canonicalEmbed (2 ^ 2) hd (galoisAutomorph 5 odd_five p) ⟨1, by decide⟩ =
        canonicalEmbed (2 ^ 2) hd p ⟨0, by decide⟩) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖decode hd 1000 (encode (m := 2) (by decide) 1000 witnessZ₀) j - witnessZ₀ j‖ ≤ 1 / 500) ∧
    (∀ j : Fin (2 ^ 2 / 2),
      ‖decrypt hd (witnessParams.Δ 0) (castPoly (q := witnessParams.q 0) witnessS)
          (c.evalCt witnessParams witnessRlk witnessRotk witnessInCt) j -
        (witnessZ₀ j + witnessZ₁ j) * witnessZ₂ j‖ ≤ 1 / 20) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) (by decide)
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨0, by decide⟩
  · simpa using canonicalEmbed_automorph_five (m := 2) (by decide)
      (Negacyclic.ofCoeffs ![1, 2, -1, 3]) ⟨1, by decide⟩
  · exact (decode_encode_error_le (m := 2) (by decide) (by norm_num : (0 : ℝ) < 1000)
      witnessZ₀ j).trans (by norm_num)
  · have hs_bd : ∀ i : Fin (2 ^ 2), |witnessS.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have he_bd : ∀ i : Fin (2 ^ 2), |witnessE.coeffs i| ≤ (1 : ℕ) := fun i => by
      fin_cases i <;> decide
    have hkeys : witnessParams.ValidKeys witnessS witnessRlk witnessRotk :=
      ⟨⟨hs_bd, fun _ => ⟨fun _ => witnessE,
          fun _ => by simp only [witnessRlk, Ciphertext.phase]; ring, fun _ i => he_bd i⟩⟩,
        fun _ => ⟨fun _ => witnessE,
          fun _ => by simp only [witnessRotk, Ciphertext.phase]; ring, fun _ i => he_bd i⟩⟩
    have hinCt : witnessParams.ValidInputs (m := 2) (by decide) witnessS
        (fun _ => witnessInputs) witnessInCt := fun ℓ idx =>
      ⟨witnessE, phase_encrypt _ _ _ _, fun j' => by
        have h := norm_embedInt_le (pow_ne_zero 2 two_ne_zero) witnessE (B := 1)
          (fun i => by exact_mod_cast he_bd i) j'
        norm_num at h ⊢
        exact h⟩
    have hinMag : ∀ (_ℓ : ℕ) idx (j' : Fin (2 ^ 2 / 2)), ‖witnessInputs idx j'‖ ≤ (1 : ℝ) :=
      fun _ idx j' => match idx with
        | 0 => by fin_cases j' <;> simp [witnessInputs, witnessZ₀]
        | 1 => by fin_cases j' <;> (simp [witnessInputs, witnessZ₁]; norm_num)
        | _ + 2 => by fin_cases j' <;> simp [witnessInputs, witnessZ₂]
    let c : Circuit 2 0 := .mulRescale (.add (.input 1 0) (.input 1 1)) (.input 1 2)
    have hnowrap : witnessParams.Δ 0 * c.plainBound (fun _ _ => 1) +
        c.errorBound witnessParams (fun _ _ => 1) < (witnessParams.q 0 : ℝ) / 2 := by
      simp only [c, witnessParams, Circuit.plainBound, Circuit.errorBound, mulRescaleErr,
        rescaleNoise]
      norm_num
    have herr_le : c.errorBound witnessParams (fun _ _ => 1) / witnessParams.Δ 0 ≤ 1 / 20 := by
      simp only [c, witnessParams, Circuit.plainBound, Circuit.errorBound, mulRescaleErr,
        rescaleNoise]
      norm_num
    exact (approx_eval_error_le (m := 2) (by decide) witnessParams witnessS witnessRlk
      witnessRotk (fun _ => witnessInputs) (fun _ _ => 1) witnessInCt hkeys hinCt
      hinMag c hnowrap j).trans herr_le

/-- Concrete `d = 2` (`m = 1`, 1 complex slot) witness exercising `decode_encode_error_le` at
`Δ = 100` (`≤ 1 / 100`). -/
example (z : Fin (2 ^ 1 / 2) → ℂ) (j : Fin (2 ^ 1 / 2)) :
    ‖decode (pow_ne_zero 1 two_ne_zero) 100 (encode (m := 1) le_rfl 100 z) j - z j‖ ≤
      1 / 100 :=
  (decode_encode_error_le (m := 1) le_rfl (by norm_num : (0 : ℝ) < 100) z j).trans (by norm_num)

section ConcreteRegimesAndSharpness

open scoped NNReal

/-- Concrete `< 1` fresh CKKS decryption check at `m = 1`, `Δ = 100`, `q = 1009`, zero noise, and
zero secret via `encrypt_decrypt_approx_error_lt`. -/
example :
    ‖decrypt (pow_ne_zero 1 two_ne_zero) 100 (0 : Negacyclic (ZMod 1009) (2 ^ 1))
        (encrypt 0 0 (encode (m := 1) le_rfl 100 (fun _ => 1)) 0) ⟨0, by decide⟩ - 1‖ < 1 := by
  have henc : encode (m := 1) le_rfl 100 (fun _ => (1 : ℂ)) = 100 := by
    have hreal : (canonicalEmbedRealEquiv (m := 1) le_rfl).symm
        (fun _ : Fin (2 ^ 1 / 2) => (1 : ℂ)) =
        algebraMap ℝ (Negacyclic ℝ (2 ^ 1)) 1 := by
      apply (canonicalEmbedRealEquiv (m := 1) le_rfl).injective
      rw [LinearEquiv.apply_symm_apply]
      ext j; fin_cases j
      rw [canonicalEmbedRealEquiv_apply, canonicalEmbed_apply]
      simp
    ext k
    rw [coeffs_encode, hreal, Negacyclic.coeffs_algebraMap, Negacyclic.coeffs_ofNat]
    split_ifs <;> norm_num
  have hbd : ∀ i : Fin (2 ^ 1),
      |((encode (m := 1) le_rfl 100 (fun _ => (1 : ℂ)) + 0).coeffs i : ℝ)| <
        ((1009 : ℕ) : ℝ) / 2 := fun i => by
    rw [henc, add_zero]
    fin_cases i <;> (simp only [Negacyclic.coeffs_ofNat]; norm_num)
  exact encrypt_decrypt_approx_error_lt (m := 1) (q := 1009) le_rfl
    (by norm_num) 0 0 (fun _ => 1) 0 hbd (errBound := 0) (fun _ => by norm_num)
    (by norm_num) ⟨0, by decide⟩

/-- Concrete rational real-input scalar `EvalMod` regime check at `q = 20`, `ε = 1 / 10`, `r = 2`,
`δ₀ = 1 / 1000`, `ε_c2s = 1 / 100`, and `ε_eval = 1 / 100` (`evalModRealScalarUpperApprox < 1`),
paired with an explicit `evalMod_realScalar_error_lt` instantiation. -/
example : evalModRealScalarUpperApprox 20 (1 / 10) 2 (1 / 1000) (1 / 100) (1 / 100) < 1 := by
  unfold evalModRealScalarUpperApprox
  norm_num

/-- Concrete positive witness exercising `evalMod_realScalar_error_lt` in the `q = 20` regime. -/
example :
    let x : ℝ := 1 / 10 + (1 : ℤ) * 20
    let x_c2s : ℝ := x + 1 / 100
    let y₀ : ℝ := Real.cos ((2 * Real.pi * x_c2s / 20 - Real.pi / 2) / 2 ^ 2) + 1 / 1000
    let out_eval : ℂ := ((20 / (2 * Real.pi) * doubleAngleStep^[2] y₀ : ℝ) : ℂ) +
      ((1 / 100 : ℝ) : ℂ) * Complex.I
    ‖out_eval - ((1 / 10 : ℝ) : ℂ)‖ < 1 := by
  intro x x_c2s y₀ out_eval
  refine evalMod_realScalar_error_lt (q := 20) (m := 1 / 10) (ε := 1 / 10) (x := x)
    (x_c2s := x_c2s) (ε_c2s := 1 / 100) (y₀ := y₀) (δ₀ := 1 / 1000) (ε_eval := 1 / 100) (τ := 1)
    (k := 1) (r := 2) (out_eval := out_eval) (by norm_num) rfl (by norm_num)
    (by simp only [x_c2s, add_sub_cancel_left]; norm_num)
    (by simp only [y₀, add_sub_cancel_left]; norm_num) (fun _ => by norm_num) ?_
    (by unfold evalModRealScalarUpperApprox; norm_num)
  simp only [out_eval, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]
  norm_num

/-- Concrete `evalMod2` parity-at-one attack on `d = 2`, `q = 6` achieves exact two-message
advantage `1 / 2` and refutes any `< 1 / 4` finite-control bound at zero noise. -/
example :
    ∃ B : Probability.ControlTime.ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ κ, WithinDistinguisherControl κ B ModuleLWE.parityAtOneDistinguisher) ∧
      ¬ Game.IndistinguishableWithin
        (fun W κ => distinguishingGame
          (encodedEnsemble (fun _ => 2) (fun _ => 6) (fun _ => PMF.pure 0)
            (fun _ => PMF.pure 0) (fun _ => 0) κ) (W κ))
        (fun W κ => distinguishingGame
          (encodedEnsemble (fun _ => 2) (fun _ => 6) (fun _ => PMF.pure 0)
            (fun _ => PMF.pure 0) (fun _ => 1) κ) (W κ))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  rcases ModuleLWE.exists_withinControlProfile_parityAtOne with ⟨B, hpoly, hB⟩
  refine ⟨B, hpoly, hB, ?_⟩
  exact not_ckksOneTime_controlWithin_of_evenMod_zeroNoise (fun _ => 2) (fun _ => 6)
    (fun _ => PMF.pure 0) (fun _ => 0) (fun _ => 1) 0 (by decide) (by decide)
    (by simp [ModuleLWE.evalMod2]) (by rw [map_one]; decide)
    B (hB 0) (by norm_num)

/-- Concrete client check: the parity-at-one attacker hits `1 / 4` against rank-1 `ModuleLWE` at
`d = 2, q = 6` and `coeffZeroEqZeroDistinguisher` breaks odd modulus `q = 5` at zero secret and
zero noise. -/
example :
    (ModuleLWE.advantage (PMF.pure (0 : Fin 1 → Fin 2 → ZMod 6)) (PMF.pure 0)
      (parityAtOneModuleLWEDistinguisher (fun _ => 2) (fun _ => 6) 0) = 1 / 4) ∧
    ¬ ComputationallyIndistinguishable
      (encodedEnsemble (fun _ => 2) (fun _ => 5) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure 0) (fun _ => 0))
      (encodedEnsemble (fun _ => 2) (fun _ => 5) (fun _ => PMF.pure 0)
        (fun _ => PMF.pure 0) (fun _ => 1)) :=
  ⟨moduleLWE_advantage_parityAtOne_eq_quarter (fun _ => 2) (fun _ => 6)
     (fun _ => PMF.pure 0) 0 (by decide) (by decide),
   not_ckksOneTime_indistinguishable_of_zeroSecret_zeroNoise
     (fun _ => 2) (fun _ => 5) (fun _ => by decide) (fun _ => by decide)⟩

end ConcreteRegimesAndSharpness

section INDCPADAndLiMicciancio

open Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-- Concrete `IND-CPA^D` oracle boundary check at `d = 2, q = 17`: `Dec` blocks queries with
`m₀ ≠ m₁` (`none`), reveals `m + e` when `m₀ = m₁`, and `Eval` updates plaintexts and ciphertexts
consistently so `Dec` on the evaluated sum reveals `(m + m) + (e + e)`. -/
example :
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let m₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let m₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, 0]
    let scheme := standardCKKSScheme (d := 2) (q := 17) (PMF.pure 0) (PMF.pure e)
    let prog : ProbOracleComp
        (indCPADSpec (Negacyclic ℤ 2) (Ciphertext 2 17) Unit (Negacyclic ℤ 2))
        (Option (Negacyclic ℤ 2) × Option (Negacyclic ℤ 2) × Option (Negacyclic ℤ 2)) := do
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
      let dMismatch ← ProbOracleComp.query (INDCPADQuery.dec 0)
      let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₀)
      let dMatch ← ProbOracleComp.query (INDCPADQuery.dec 1)
      let _ ← ProbOracleComp.query (INDCPADQuery.eval () [1, 1])
      let dEval ← ProbOracleComp.query (INDCPADQuery.dec 2)
      return (dMismatch, dMatch, dEval)
    (ProbOracleComp.runWith (indCPADOracle scheme () 0 false) prog ⟨[]⟩).map Prod.fst =
      PMF.pure (none, some (m₀ + e), some ((m₀ + m₀) + (e + e))) := by
  intro e m₀ m₁ scheme prog
  have hne : m₀ ≠ m₁ := fun h => absurd (congrArg (fun p : Negacyclic ℤ 2 => p.coeffs 0) h)
    (by decide)
  have hnw1 : ∀ i : Fin 2, |((m₀ + e).coeffs i : ℝ)| < (17 : ℝ) / 2 := fun i => by
    fin_cases i <;>
      (simp only [m₀, e, Negacyclic.coeffs_add, Pi.add_apply]
       norm_num)
  have hnw2 : ∀ i : Fin 2, |(((m₀ + m₀) + (e + e)).coeffs i : ℝ)| < (17 : ℝ) / 2 := fun i => by
    fin_cases i <;>
      (simp only [m₀, e, Negacyclic.coeffs_add, Pi.add_apply]
       norm_num)
  simp only [prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, indCPADOracle,
    scheme, standardCKKSScheme, runWith_norm, pmf_norm, List.nil_append, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hne,
    Bool.false_eq_true, ↓reduceIte, List.mapM_cons, List.mapM_nil, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil, zero_add]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ => ?_
  have hph1 : centerLiftPoly ((CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e).phase 0) =
      m₀ + e := by
    rw [CKKS.phase_encrypt]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real hnw1
  have hph2 : centerLiftPoly
      (((0 : Ciphertext 2 17) + CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e +
        CKKS.encrypt (0 : Negacyclic (ZMod 17) 2) a₁ m₀ e).phase 0) = (m₀ + m₀) + (e + e) := by
    rw [Ciphertext.phase_add, Ciphertext.phase_add, Ciphertext.phase_zero, zero_add,
      CKKS.phase_encrypt]
    have hsum : castPoly (q := 17) (m₀ + e) + castPoly (q := 17) (m₀ + e) =
        castPoly (q := 17) ((m₀ + m₀) + (e + e)) := by
      simp only [map_add]
      ring
    rw [hsum]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real hnw2
  rw [hph1, hph2]

/-- Concrete 1-decryption-query adversary used in the CKKS noise-flooding positive witness. -/
private def floodedProbeAdversary (m₀ m₁ : BoundedPoly 2 4000) :
    INDCPADAdversary (BoundedPoly 2 4000) (Ciphertext 2 10007) Unit Empty (Negacyclic ℤ 2) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₀)
    let yOpt ← ProbOracleComp.query (INDCPADQuery.dec 0)
    let _ ← ProbOracleComp.query (INDCPADQuery.enc m₀ m₁)
    return match yOpt with
      | some y => decide (0 ≤ y.coeffs 0)
      | none => false

private noncomputable def ternaryErr (d : ℕ) : PMF (Negacyclic ℤ d) :=
  (PMF.uniformOfFintype (Fin 3)).map fun k =>
    Negacyclic.ofCoeffs fun _ => if k = 0 then (-1 : ℤ) else if k = 1 then 0 else 1

private theorem abs_le_one_of_mem_ternaryErr {d : ℕ} {e : Negacyclic ℤ d}
    (he : e ∈ (ternaryErr d).support) (i : Fin d) : |e.coeffs i| ≤ (1 : ℤ) := by
  simp only [ternaryErr, PMF.support_map, Set.mem_image] at he
  obtain ⟨k, _, rfl⟩ := he
  fin_cases k <;> simp

/-- Paired positive CKKS noise-flooding witness in a precision-preserving regime (`d = 2,
q = 10007, M_max = 4000, B_e = 1, B_sm = 10, q_D = 1, Δ = 1000`, concrete `ternaryErr 2` noise and
concrete 1-Dec adversary `A`): bounds `IND-CPA^D` advantage by `indCPADSimAdvantage + 4 / 21`
(`4 / 21 < 1`) while guaranteeing coefficient error `≤ 11 ≪ 4000` and decoded-slot error
`≤ 22 / 1000` on fresh encryptions. -/
example :
    let m₀ : BoundedPoly 2 4000 := ⟨Negacyclic.ofCoeffs ![2000, -1000], fun i => by
      fin_cases i <;> decide⟩
    let m₁ : BoundedPoly 2 4000 := ⟨Negacyclic.ofCoeffs ![-2000, 1000], fun i => by
      fin_cases i <;> decide⟩
    let secretLaw := PMF.uniformOfFintype (Negacyclic (ZMod 10007) 2)
    let scheme := ckksFloodedFreshScheme (M_max := 4000) 10 secretLaw (ternaryErr 2)
    let A := floodedProbeAdversary m₀ m₁
    DecQueryBounded A 1 ∧
    (indCPADAdvantage scheme A ≤
      indCPADSimAdvantage scheme (fun _ m => ProbComp.eval (ckksIdealDecComp 10 m)) A +
        (4 / 21 : ℝ≥0) ∧ (4 / 21 : ℝ≥0) < 1) ∧
    (∀ s ct, ct ∈ (scheme.enc () s m₀).support → ∀ y, y ∈ (scheme.dec s ct).support →
      (∀ i : Fin 2, |(y - m₀.poly).coeffs i| ≤ 11) ∧
      (∀ j : Fin (2 / 2),
        ‖CKKS.decode (by decide) 1000 y j - CKKS.decode (by decide) 1000 m₀.poly j‖ ≤
          22 / 1000)) := by
  intro m₀ m₁ secretLaw scheme A
  have hA : DecQueryBounded A 1 := fun _ => by
    have h1 := ProbOracleComp.isCostBounded_query decQueryCost
      (spec := indCPADSpec (BoundedPoly 2 4000) (Ciphertext 2 10007) Empty (Negacyclic ℤ 2))
      (INDCPADQuery.enc m₀ m₀)
    have h2 := ProbOracleComp.isCostBounded_query decQueryCost
      (spec := indCPADSpec (BoundedPoly 2 4000) (Ciphertext 2 10007) Empty (Negacyclic ℤ 2))
      (INDCPADQuery.dec 0)
    have h3 := ProbOracleComp.isCostBounded_query decQueryCost
      (spec := indCPADSpec (BoundedPoly 2 4000) (Ciphertext 2 10007) Empty (Negacyclic ℤ 2))
      (INDCPADQuery.enc m₀ m₁)
    simpa [A, floodedProbeAdversary] using h1.bind fun _ => h2.bind fun yOpt => h3.bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  have hbase := indCPADAdvantage_ckksFloodedFreshScheme_le (d := 2) (q := 10007) (M_max := 4000)
    (B_e := 1) (B_sm := 10) secretLaw (ternaryErr 2) (fun _ => abs_le_one_of_mem_ternaryErr)
    (by decide) A hA
  have hval : (2 : ℝ≥0) * ((1 : ℕ) : ℝ≥0) *
      (((2 : ℕ) * (1 : ℕ) : ℝ≥0) / (2 * (10 : ℕ) + 1 : ℝ≥0)) = (4 / 21 : ℝ≥0) := by norm_num
  refine ⟨hA, ⟨by simpa only [hval] using hbase, by norm_num⟩, fun s ct hct y hy => ?_⟩
  obtain ⟨hcoeff, hdec⟩ := ckksFloodedFreshScheme_dec_error_le (d := 2) (q := 10007) (M_max := 4000)
    (B_e := 1) (B_sm := 10) secretLaw (ternaryErr 2) (fun _ => abs_le_one_of_mem_ternaryErr)
    (by decide) s m₀ hct hy
  exact ⟨fun i => by simpa using hcoeff i,
    fun j => (hdec (by decide) (by norm_num : (0 : ℝ) < 1000) j).trans (by norm_num)⟩

/-- Negative CKKS noise-flooding precision-loss witness when `B_sm > M_max` (`d = 2, q = 101,
M_max = 4, B_sm = 10`): even at zero encryption noise, flooded decryption of `m = ![4, 0]` admits
an output `y = ![-6, 0]` with error `10 > 2 * M_max` (flipping the sign), and `0` lies in the
flooded decryption support of both `![4, 0]` and `![-4, 0]`. -/
example :
    let mPlus : BoundedPoly 2 4 := ⟨Negacyclic.ofCoeffs ![4, 0], fun i => by fin_cases i <;> decide⟩
    let mMinus : BoundedPoly 2 4 := ⟨Negacyclic.ofCoeffs ![-4, 0], fun i => by
      fin_cases i <;> decide⟩
    let ctPlus := CKKS.encrypt (0 : Negacyclic (ZMod 101) 2) 0 mPlus.poly 0
    let ctMinus := CKKS.encrypt (0 : Negacyclic (ZMod 101) 2) 0 mMinus.poly 0
    (∃ y ∈ (ProbComp.eval (ckksFloodedDecComp 10 0 ctPlus)).support,
      (2 * 4 : ℤ) < |(y - mPlus.poly).coeffs 0|) ∧
    0 ∈ (ProbComp.eval (ckksFloodedDecComp 10 0 ctPlus)).support ∧
    0 ∈ (ProbComp.eval (ckksFloodedDecComp 10 0 ctMinus)).support := by
  intro mPlus mMinus ctPlus ctMinus
  have hlift (m : BoundedPoly 2 4) :
      centerLiftPoly ((CKKS.encrypt (0 : Negacyclic (ZMod 101) 2) 0 m.poly 0).phase 0) =
        m.poly := by
    rw [CKKS.phase_encrypt, add_zero]
    exact CKKS.centerLiftPoly_castPoly_eq_of_real fun i => by
      have hm : |(m.poly.coeffs i : ℝ)| ≤ 4 := by exact_mod_cast m.bound i
      linarith
  have hmem (m : BoundedPoly 2 4) (v : Fin 2 → ℤ) (hv : ∀ i, |v i| ≤ (10 : ℤ)) :
      m.poly + Negacyclic.ofCoeffs v ∈
        (ProbComp.eval (ckksFloodedDecComp 10 (0 : Negacyclic (ZMod 101) 2)
          (CKKS.encrypt 0 0 m.poly 0))).support := by
    rw [ckksFloodedDecComp]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff, hlift m]
    exact ⟨v, mem_support_eval_sampleBox_iff.mpr hv, rfl⟩
  refine ⟨⟨mPlus.poly + Negacyclic.ofCoeffs ![-10, 0], hmem mPlus ![-10, 0] (fun i => by
      fin_cases i <;> decide), by decide⟩, ?_, ?_⟩
  · have h0 : mPlus.poly + Negacyclic.ofCoeffs ![-4, 0] = 0 := by
      ext i; fin_cases i <;> decide
    rw [← h0]
    exact hmem mPlus ![-4, 0] (fun i => by fin_cases i <;> decide)
  · have h0 : mMinus.poly + Negacyclic.ofCoeffs ![4, 0] = 0 := by
      ext i; fin_cases i <;> decide
    rw [← h0]
    exact hmem mMinus ![4, 0] (fun i => by fin_cases i <;> decide)

/-- Concrete unit `1 + 2X ∈ Negacyclic (ZMod 17) 2` with inverse `7 + 3X`. -/
private def unitMask2_17 : (Negacyclic (ZMod 17) 2)ˣ where
  val := Negacyclic.ofCoeffs ![1, 2]
  inv := Negacyclic.ofCoeffs ![7, 3]
  val_inv := by
    ext i
    fin_cases i <;> decide
  inv_val := by
    ext i
    fin_cases i <;> decide

/-- Concrete unconditional Li-Micciancio secret-key recovery at `d = 2, q = 17` for both
centered-lift and complex-slot `CKKS.decrypt` (`Δ = 100`) observations. -/
example :
    let s : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![3, 5]
    let m : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ct := CKKS.encrypt s unitMask2_17.val m e
    recoverSecret unitMask2_17 ct (centerLiftPoly (ct.phase s)) = s ∧
    recoverSecret unitMask2_17 ct
      (CKKS.encode (m := 1) le_rfl 100
        (CKKS.decrypt (pow_ne_zero 1 two_ne_zero) 100 s ct)) = s :=
  ⟨recoverSecret_encrypt_eq _ unitMask2_17 _ _,
    recoverSecret_of_decrypt_eq (m := 1) le_rfl (by norm_num : (100 : ℝ) ≠ 0) _ unitMask2_17 _ _⟩

private theorem nowrap17_of_mem_ternaryErr {d : ℕ} {m e : Negacyclic ℤ d}
    (hm : ∀ i : Fin d, |m.coeffs i| ≤ (3 : ℤ))
    (he : e ∈ (ternaryErr d).support) (i : Fin d) :
    |((m + e).coeffs i : ℝ)| < (17 : ℝ) / 2 := by
  have hm' : |(m.coeffs i : ℝ)| ≤ 3 := by exact_mod_cast hm i
  have he' : |(e.coeffs i : ℝ)| ≤ 1 := by exact_mod_cast abs_le_one_of_mem_ternaryErr he i
  rw [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (m.coeffs i : ℝ) (e.coeffs i : ℝ)]

/-- Positive splitting-prime `d = 2 ^ 1` (`m = 1, q = 17`, `4 ∣ 16`) witness:
`nonUnitFraction = 33 / 289 ≤ 2 / 17`, `CloseTo unitMaskLaw uniform (2 / 17)`, and
`indCPADAdvantage = 256 / 289` on unmodified `standardCKKSScheme`. -/
example (secretLaw : PMF (Negacyclic (ZMod 17) (2 ^ 1))) :
    let m₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 0]
    let m₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![3, 0]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    nonUnitFraction (Negacyclic (ZMod 17) (2 ^ 1)) = 33 / 289 ∧
    nonUnitFraction (Negacyclic (ZMod 17) (2 ^ 1)) ≤ ((2 ^ 1 : ℕ) : ℝ≥0) / (17 : ℝ≥0) ∧
    CloseTo (unitMaskLaw (2 ^ 1) 17) (PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 1)))
      ((((2 ^ 1 : ℕ) : ℝ≥0) / (17 : ℝ≥0) : ℝ≥0)) ∧
    indCPADAdvantage (standardCKKSScheme secretLaw (ternaryErr (2 ^ 1)))
      (liMicciancioAdversary 1 m₀ m₁) = 256 / 289 := by
  intro m₀ m₁
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hdvd : 2 * 2 ^ 1 ∣ 17 - 1 := by decide
  have hm₀ : ∀ i : Fin (2 ^ 1), |m₀.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  have hm₁ : ∀ i : Fin (2 ^ 1), |m₁.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  have h16 : (1 : ℝ≥0) - ((17 : ℕ) : ℝ≥0)⁻¹ = 16 / 17 := by
    apply NNReal.coe_injective
    have hle : (((17 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    rw [NNReal.coe_sub hle]; norm_num
  have hnon : nonUnitFraction (Negacyclic (ZMod 17) (2 ^ 1)) = 33 / 289 := by
    rw [nonUnitFraction_negacyclic_two_pow_prime_eq 1 17 hdvd, h16]
    apply NNReal.coe_injective
    have hle : ((16 / 17 : ℝ≥0) ^ (2 ^ 1)) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
    rw [NNReal.coe_sub hle]; norm_num
  have hstd := indCPADAdvantage_standardCKKSScheme_two_pow_prime_eq hdvd 1 secretLaw
    (ternaryErr (2 ^ 1)) m₀ m₁ (fun _ => abs_le_one_of_mem_ternaryErr)
    (fun _ => nowrap17_of_mem_ternaryErr hm₀) (fun _ => nowrap17_of_mem_ternaryErr hm₁)
    ⟨0, by decide⟩
  have h256 : ((16 / 17 : ℝ≥0) ^ (2 ^ 1)) = 256 / 289 := by
    apply NNReal.coe_injective; norm_num
  exact ⟨hnon, nonUnitFraction_negacyclic_two_pow_prime_le 1 17 hdvd,
    closeTo_unitMaskLaw_uniform_two_pow_prime 1 17 hdvd, by rwa [h16, h256] at hstd⟩

private def isNearMod (q x y : ℕ) : Bool :=
  decide (x % q = y % q) || decide (x % q = (y + 1) % q) || decide ((x + 1) % q = y % q)

private def ternary1DDistinguisher (q : ℕ → ℕ) :
    ModuleLWE.Distinguisher (fun _ => 1) (fun _ => 1) (fun _ => 1) q :=
  fun κ A b =>
    let a0 := (A 0 0 0).val
    let b0 := (b 0 0).val
    pure (isNearMod (q κ) b0 0 || isNearMod (q κ) b0 a0 || isNearMod (q κ) (b0 + a0) 0)

private noncomputable def ternary1DVec (q : ℕ) : PMF (Fin 1 → Fin 1 → ZMod q) :=
  (ternaryErr 1).map fun p _ i => (castPoly (q := q) p).coeffs i

private theorem isNearMod_iff {q : ℕ} (m n : ℕ) :
    isNearMod q m n = true ↔
      (m : ZMod q) = n ∨ (m : ZMod q) = n + 1 ∨ (m : ZMod q) + 1 = n := by
  simp only [isNearMod, Bool.or_eq_true, decide_eq_true_eq, ← ZMod.natCast_eq_natCast_iff',
    Nat.cast_add, Nat.cast_one, or_assoc]

private theorem ternary1DCheck_iff {q : ℕ} [NeZero q] (a b : ZMod q) :
    (isNearMod q b.val 0 || isNearMod q b.val a.val || isNearMod q (b.val + a.val) 0) = true ↔
      b ∈ ({0, 1, -1, a, a + 1, a - 1, -a, -a + 1, -a - 1} : Finset (ZMod q)) := by
  simp only [Bool.or_eq_true, isNearMod_iff, Nat.cast_add, ZMod.natCast_zmod_val,
    Nat.cast_zero, zero_add, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (((h | h | h) | (h | h | h)) | (h | h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_sub_of_add_eq h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_neg_of_add_eq_zero_left h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        linear_combination h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        linear_combination h))))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> grind

private theorem isPPT_ternary1DDistinguisher (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat) :
    (ternary1DDistinguisher q).IsPPT := by
  open Turing.MultiTapeTM in
  let encIn := ModuleLWE.encInput (fun _ => 1) (fun _ => 1) (fun _ => 1) q
  have hκ : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => x.secParam)
      encIn encUnary :=
    ModuleLWE.Input.computableInPolyTime_secParam ComputableInPolyTime.id'
  have _hq' : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => q x.secParam)
      encIn encNat := hq.comp hκ
  have _hmat := ModuleLWE.Input.computableInPolyTime_matrixResidues
    (ComputableInPolyTime.id' (encIn := encIn))
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
  have _htgt := ModuleLWE.Input.computableInPolyTime_targetResidues
    (ComputableInPolyTime.id' (encIn := encIn))
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
  have _ha : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => (x.matrix 0 0 0).val)
      encIn encNat := by
    refine (by realize_ppt : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q =>
        (((List.ofFn fun i => polyVecResidues (x.matrix i)).headD []).headD []).headD 0)
      encIn encNat).of_enc_eq fun x => ?_
    simp [polyVecResidues, polyResidues]
  have _hb : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q => (x.target 0 0).val)
      encIn encNat := by
    refine (by realize_ppt : ComputableInPolyTime
      (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q =>
        ((polyVecResidues x.target).headD []).headD 0)
      encIn encNat).of_enc_eq fun x => ?_
    simp [polyVecResidues, polyResidues]
  change Probability.IsPPTOn encIn encBool fun x =>
    pure (isNearMod (q x.secParam) (x.target 0 0).val 0 ||
      isNearMod (q x.secParam) (x.target 0 0).val (x.matrix 0 0 0).val ||
      isNearMod (q x.secParam) ((x.target 0 0).val + (x.matrix 0 0 0).val) 0)
  exact (by realize_ppt [isNearMod] : ComputableInPolyTime
    (fun x : ModuleLWE.Input (fun _ => 1) (fun _ => 1) (fun _ => 1) q =>
      isNearMod (q x.secParam) (x.target 0 0).val 0 ||
      isNearMod (q x.secParam) (x.target 0 0).val (x.matrix 0 0 0).val ||
      isNearMod (q x.secParam) ((x.target 0 0).val + (x.matrix 0 0 0).val) 0)
    encIn encBool).isPPTOn

private theorem realGame_ternary1D_eq_pure_true (q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    ModuleLWE.realGame (ternary1DVec (q κ)) (ternary1DVec (q κ))
      (ternary1DDistinguisher q κ) = PMF.pure true := by
  simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ternary1DDistinguisher, pmf_norm,
    ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s hs =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun e he =>
    Probability.PMF.bind_eq_pure_of_forall_mem_support fun A _ => ?_
  have hmem {v : Fin 1 → Fin 1 → ZMod (q κ)} (hv : v ∈ (ternary1DVec (q κ)).support) :
      v 0 0 = -1 ∨ v 0 0 = 0 ∨ v 0 0 = 1 := by
    simp only [ternary1DVec, ternaryErr, PMF.support_map, Set.mem_image] at hv
    obtain ⟨_, ⟨k, _, rfl⟩, rfl⟩ := hv
    fin_cases k <;> simp [Negacyclic.castPoly]
  have hsam : ModuleLWE.sample A s e 0 0 = A 0 0 0 * s 0 0 + e 0 0 := by
    have hof := congrFun (congrArg Negacyclic.coeffs
      (congrFun (ModuleLWE.ofCoeffs_comp_sample A s e) 0)) 0
    simpa [Matrix.mulVec, dotProduct, Negacyclic.coeffs_mul, negacyclicMul, rotMatrix] using hof
  refine congrArg PMF.pure ((ternary1DCheck_iff (A 0 0 0) (ModuleLWE.sample A s e 0 0)).mpr ?_)
  rw [hsam]
  rcases hmem hs with hs' | hs' | hs' <;> rcases hmem he with he' | he' | he' <;>
    simp [hs', he', sub_eq_add_neg]

private theorem randomGame_ternary1D_succ_le (q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    Game.succProbability (ModuleLWE.randomGame (ternary1DDistinguisher q κ)) ≤
      9 * (q κ : ℝ≥0)⁻¹ := by
  have hinner (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (q κ))) :
      ((PMF.uniformOfFintype (Fin 1 → Fin 1 → ZMod (q κ))).bind fun b =>
        PMF.pure (isNearMod (q κ) (b 0 0).val 0 || isNearMod (q κ) (b 0 0).val (A 0 0 0).val ||
          isNearMod (q κ) ((b 0 0).val + (A 0 0 0).val) 0)) true ≤
      ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) := by
    let e1 : (Fin 1 → Fin 1 → ZMod (q κ)) ≃ ZMod (q κ) :=
      { toFun := fun b => b 0 0
        invFun := fun z _ _ => z
        left_inv := fun b => funext fun i => funext fun j => by
          rw [Fin.eq_zero i, Fin.eq_zero j]
        right_inv := fun _ => rfl }
    have hcard : (Finset.univ.filter fun b : Fin 1 → Fin 1 → ZMod (q κ) =>
        (isNearMod (q κ) (b 0 0).val 0 || isNearMod (q κ) (b 0 0).val (A 0 0 0).val ||
          isNearMod (q κ) ((b 0 0).val + (A 0 0 0).val) 0) = true).card ≤ 9 := by
      let S : Finset (ZMod (q κ)) :=
        {0, 1, -1, A 0 0 0, A 0 0 0 + 1, A 0 0 0 - 1, -A 0 0 0, -A 0 0 0 + 1, -A 0 0 0 - 1}
      have hsub : (Finset.univ.filter fun b : Fin 1 → Fin 1 → ZMod (q κ) =>
          (isNearMod (q κ) (b 0 0).val 0 || isNearMod (q κ) (b 0 0).val (A 0 0 0).val ||
            isNearMod (q κ) ((b 0 0).val + (A 0 0 0).val) 0) = true).card ≤ S.card :=
        Finset.card_le_card_of_injOn e1
          (fun b hb => (ternary1DCheck_iff (A 0 0 0) (b 0 0)).mp (Finset.mem_filter.mp hb).2)
          (fun _ _ _ _ h => e1.injective h)
      exact hsub.trans (by
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact (Finset.card_insert_le _ _).trans (by simp))
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_congr e1, ZMod.card,
      mul_ite, mul_one, mul_zero, eq_comm (a := true), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_ofNat,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (NeZero.ne (q κ))), ENNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hprob : ModuleLWE.randomGame (ternary1DDistinguisher q κ) true ≤
      ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) := by
    simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, ternary1DDistinguisher,
      ProbComp.eval_pure, PMF.bind_apply]
    calc ∑' A, PMF.uniformOfFintype _ A * _
        ≤ ∑' A, PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod (q κ))) A *
            ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) :=
          tsum_le_tsum fun A => mul_le_mul_of_nonneg_left (hinner A) (by positivity)
      _ = ((9 : ℝ≥0) * (q κ : ℝ≥0)⁻¹ : ℝ≥0) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.succProbability]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hprob).trans_eq (ENNReal.toNNReal_coe _)

/-- Negative `d = 1` witness: for any poly-time computable modulus family `q` with negligible `q⁻¹`
(matching the premises of the retired degree-`1` prime theorem), rank-1 degree-`1`
`DecisionModuleLWEWith` fails for ternary secrets and ternary errors via the strict-PPT
distinguisher `ternary1DDistinguisher`. -/
private theorem not_decisionModuleLWEWith_degOne_ternary (q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat)
    (hq_neg : Negligible fun κ => (q κ : ℝ≥0)⁻¹) :
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun _ => 1) q
        (fun κ => ternary1DVec (q κ)) (fun κ => ternary1DVec (q κ)) := by
  intro hlwe
  have hneg := hlwe (ternary1DDistinguisher q) (isPPT_ternary1DDistinguisher q hq)
  have hsum : Negligible fun κ =>
      Game.advantage (ModuleLWE.realGame (ternary1DVec (q κ)) (ternary1DVec (q κ))
        (ternary1DDistinguisher q κ))
        (ModuleLWE.randomGame (ternary1DDistinguisher q κ)) +
      9 * (q κ : ℝ≥0)⁻¹ :=
    hneg.add (hq_neg.const_mul 9)
  refine Cslib.Crypto.not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero
    (negligible_of_le hsum fun κ => ?_)
  have hreal : Game.succProbability (ModuleLWE.realGame (ternary1DVec (q κ)) (ternary1DVec (q κ))
      (ternary1DDistinguisher q κ)) = 1 := by
    rw [realGame_ternary1D_eq_pure_true q κ, Game.succProbability]
    simp
  have hrand := randomGame_ternary1D_succ_le q κ
  rw [Game.advantage, hreal, NNReal.nnDist_eq]
  exact le_trans (tsub_le_iff_right.mp le_rfl) (add_le_add (le_max_left _ _) hrand)

/-- Concrete parameter-free negative `d = 1` witness at `q κ = 2 ^ κ + 1`: refutes
`DecisionModuleLWEWith` at degree `d = 1` for ternary secrets and errors with zero free
parameters. -/
example :
    let q : ℕ → ℕ := fun κ => 2 ^ κ + 1
    have : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    ¬ DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun _ => 1) q
        (fun κ => ternary1DVec (q κ)) (fun κ => ternary1DVec (q κ)) := by
  intro q
  have : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
  have hq : Turing.MultiTapeTM.ComputableInPolyTime q
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat := by
    have hpow := Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow
    realize_ppt [q]
  have hneg : Negligible fun κ => (q κ : ℝ≥0)⁻¹ :=
    negligible_of_le Cslib.Crypto.negligible_inv_two_pow fun κ => by
      refine inv_anti₀ (by positivity) ?_
      have hle : (2 : ℕ) ^ κ ≤ q κ := Nat.le_succ _
      exact_mod_cast hle
  exact not_decisionModuleLWEWith_degOne_ternary q hq hneg

open Classical in
/-- Explicit 2-Enc, 0-Dec passive `INDCPAAdversary` breaking zero-noise symmetric unit-mask CKKS. -/
private noncomputable def twoEncZeroNoisePassiveBreak {d q : ℕ} (m₀ m₁ : Negacyclic ℤ d) :
    INDCPAAdversary (Negacyclic ℤ d) (Ciphertext d q) Unit Unit :=
  fun _ => do
    let ct₀ ← ProbOracleComp.query (INDCPAQuery.enc 0 0)
    let ct₁ ← ProbOracleComp.query (INDCPAQuery.enc m₀ m₁)
    if h : IsUnit ct₀.mask then
      return decide (ct₁.phase (h.unit⁻¹.val * ct₀.body) = castPoly m₁)
    else
      return false

/-- Negative 2-Enc / 0-Dec passive-break witness on zero-noise symmetric unit-mask CKKS at
`d = 2, q = 17`: single-ciphertext passive advantage is identically `0`
(`unitMaskCiphertextLaw_uniformSecret_eq`), yet `twoEncZeroNoisePassiveBreak` achieves
`indCPAAdvantage = 1` (and `indCPADAdvantage = 1` via `liftPassiveAdversary`) with `0` decryption
queries, confirming that 1-Enc security does not isolate `Dec` or imply 2-Enc passive `IND-CPA`. -/
example :
    let secretLaw := PMF.uniformOfFintype (Negacyclic (ZMod 17) 2)
    let scheme := unitMaskCKKSScheme (d := 2) (q := 17) secretLaw (PMF.pure 0)
    let B := twoEncZeroNoisePassiveBreak (d := 2) (q := 17) 0 1
    unitMaskCiphertextLaw secretLaw (PMF.pure 0) 0 =
      unitMaskCiphertextLaw secretLaw (PMF.pure 0) 1 ∧
    DecQueryBounded (Out := Negacyclic ℤ 2) (liftPassiveAdversary B) 0 ∧
    indCPAAdvantage scheme B = 1 ∧
    indCPADAdvantage scheme (liftPassiveAdversary B) = 1 := by
  intro secretLaw scheme B
  have hgame (b : Bool) : indCPAGame scheme b B = PMF.pure b := by
    unfold indCPAGame
    simp only [scheme, unitMaskCKKSScheme, B, twoEncZeroNoisePassiveBreak, unitMaskLaw,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, indCPAOracle, runWith_norm,
      pmf_norm, ite_self]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun u₀ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun u₁ _ => ?_
    have hmask : (CKKS.encrypt s u₀.val 0 0).mask = u₀.val := by rw [CKKS.encrypt_eq]
    have hu : IsUnit (CKKS.encrypt s u₀.val 0 0).mask := by rw [hmask]; exact u₀.isUnit
    have hrec : hu.unit⁻¹.val * (CKKS.encrypt s u₀.val 0 0).body = s := by
      have hval : hu.unit.val = u₀.val := hu.unit_spec.trans hmask
      have hbody : (CKKS.encrypt s u₀.val 0 0).body = hu.unit.val * s := by
        rw [hval, CKKS.encrypt_eq]; simp
      rw [hbody, ← mul_assoc, Units.inv_mul, one_mul]
    rw [dite_eq_left hu]
    simp only [runWith_norm, pmf_norm, hrec, CKKS.phase_encrypt, add_zero]
    cases b
    · have hne : (0 : Negacyclic (ZMod 17) 2) ≠ 1 := fun h => by
        have h0 := congrArg (fun p : Negacyclic (ZMod 17) 2 => p.coeffs 0) h
        exact absurd h0 (by decide)
      simp [hne]
    · simp
  have hadv : indCPAAdvantage scheme B = 1 := by
    rw [indCPAAdvantage, hgame false, hgame true, Game.advantage_pure_false_left]
    simp [Game.succProbability]
  exact ⟨unitMaskCiphertextLaw_uniformSecret_eq (PMF.pure 0) 0 1,
    decQueryBounded_liftPassiveAdversary B, hadv,
    (indCPADAdvantage_liftPassiveAdversary scheme B).trans hadv⟩

/-- Degree-`1` prime `q = 17` sanity check exercising `closeTo_unitMaskLaw_uniform_prime`,
`liMicciancioAdversary` (`DecQueryBounded _ 1`), and exact `= 1` / `= 16 / 17` query-level attack
advantages (see the negative `d = 1` witness above for why short-secret 1D Module-LWE fails). -/
example (secretLaw : PMF (Negacyclic (ZMod 17) 1)) :
    let m₀ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![0]
    let m₁ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![3]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    CloseTo (unitMaskLaw 1 17) (PMF.uniformOfFintype (Negacyclic (ZMod 17) 1))
      ((((17 : ℝ≥0)⁻¹ : ℝ≥0)) : ℝ≥0∞) ∧
    DecQueryBounded (liMicciancioAdversary (q := 17) 1 m₀ m₁) 1 ∧
    indCPADAdvantage (unitMaskCKKSScheme secretLaw (ternaryErr 1))
      (liMicciancioAdversary 1 m₀ m₁) = 1 ∧
    indCPADAdvantage (standardCKKSScheme secretLaw (ternaryErr 1))
      (liMicciancioAdversary 1 m₀ m₁) = 16 / 17 := by
  intro m₀ m₁
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hm₀ : ∀ i : Fin 1, |m₀.coeffs i| ≤ (3 : ℤ) := fun i => by
    rw [Fin.eq_zero i]
    decide
  have hm₁ : ∀ i : Fin 1, |m₁.coeffs i| ≤ (3 : ℤ) := fun i => by
    rw [Fin.eq_zero i]
    decide
  have hsep : ∃ i : Fin 1, 2 * (1 : ℤ) < |m₁.coeffs i - m₀.coeffs i| := ⟨0, by decide⟩
  have hstd := indCPADAdvantage_standardCKKSScheme_prime_eq 1 secretLaw (ternaryErr 1) m₀ m₁
    (fun _ => abs_le_one_of_mem_ternaryErr) (fun _ => nowrap17_of_mem_ternaryErr hm₀)
    (fun _ => nowrap17_of_mem_ternaryErr hm₁) hsep
  have h16 : (1 : ℝ≥0) - (17 : ℝ≥0)⁻¹ = 16 / 17 := by
    apply NNReal.coe_injective
    have hle : ((17 : ℝ≥0)⁻¹ : ℝ≥0) ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      norm_num
    rw [NNReal.coe_sub hle]
    norm_num
  refine ⟨closeTo_unitMaskLaw_uniform_prime 17,
    decQueryBounded_liMicciancioAdversary 1 m₀ m₁,
    indCPADAdvantage_unitMaskCKKSScheme_eq_one 1 secretLaw (ternaryErr 1) m₀ m₁
      (fun _ => abs_le_one_of_mem_ternaryErr) (fun _ => nowrap17_of_mem_ternaryErr hm₀)
      (fun _ => nowrap17_of_mem_ternaryErr hm₁) hsep,
    hstd.trans h16⟩

/-- Exact `IND-CPA^D` advantage `= 1` break witness against the complex-slot `CKKS.decrypt` oracle
at `d = 2` (`m = 1`), `q = 17`, `Δ = 100`, `B_e = 1`. -/
example (secretLaw : PMF (Negacyclic (ZMod 17) (2 ^ 1))) :
    let m₀ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, 0]
    let m₁ : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![3, 0]
    DecQueryBounded (liMicciancioDecodedAdversary (q := 17) (m := 1) le_rfl 100 1 m₀ m₁) 1 ∧
    indCPADAdvantage (unitMaskCKKSDecodedScheme (m := 1) 100 secretLaw (ternaryErr (2 ^ 1)))
      (liMicciancioDecodedAdversary (m := 1) le_rfl 100 1 m₀ m₁) = 1 := by
  intro m₀ m₁
  have hm₀ : ∀ i : Fin 2, |m₀.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  have hm₁ : ∀ i : Fin 2, |m₁.coeffs i| ≤ (3 : ℤ) := fun i => by fin_cases i <;> decide
  exact ⟨decQueryBounded_liMicciancioDecodedAdversary (m := 1) le_rfl 100 1 m₀ m₁,
    indCPADAdvantage_unitMaskCKKSDecodedScheme_eq_one (m := 1) le_rfl (by norm_num) 1
      secretLaw (ternaryErr (2 ^ 1)) m₀ m₁ (fun _ => abs_le_one_of_mem_ternaryErr)
      (fun _ => nowrap17_of_mem_ternaryErr hm₀) (fun _ => nowrap17_of_mem_ternaryErr hm₁)
      ⟨0, by decide⟩⟩

end INDCPADAndLiMicciancio

section LeveledApproxWitnesses

open Cslib.ForMathlib Polynomial.Chebyshev

private noncomputable def dyadicParams : LeveledParams 2 where
  q k := 2 ^ (40 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    have hpow : (2 : ℝ) ^ (40 + 30 * (k + 1)) = (2 : ℝ) ^ (40 + 30 * k) * (2 : ℝ) ^ 30 := by
      rw [← pow_add]
      congr 1
    push_cast
    rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div]
    ring
  b := 10
  ksLen k := 4 + 3 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 1
  secretBound := 1
  freshBound := 4

private theorem dyadicEncode_err_le (ℓ : ℕ) (u : Fin (2 ^ 2 / 2) → ℂ)
    (e : Negacyclic ℤ (2 ^ 2)) (he : ∀ i : Fin (2 ^ 2), |e.coeffs i| ≤ (1 : ℕ))
    (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (m := 2) (by decide) (dyadicParams.Δ ℓ) u + e) j -
      (dyadicParams.Δ ℓ : ℂ) * u j‖ ≤ 6 :=
  (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 2) (by decide) (dyadicParams.Δ ℓ) u e
    (B := 1) (fun i => by exact_mod_cast he i) j).trans (by norm_num)

private noncomputable def dyadicKey : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 1]

private noncomputable def dyadicErr : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, 0, -1, 0]

private noncomputable def dyadicMask (k : ℕ) : Negacyclic (ZMod (dyadicParams.q k)) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![3, 5, 7, 11]

private theorem abs_dyadicKey_le : ∀ i : Fin (2 ^ 2), |dyadicKey.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private theorem abs_dyadicErr_le : ∀ i : Fin (2 ^ 2), |dyadicErr.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private noncomputable def dyadicRlk (k : ℕ) :
    KeySwitchKey (2 ^ 2) (dyadicParams.q k) (dyadicParams.ksLen k) :=
  kskEncrypt dyadicParams.b (castPoly dyadicKey) (castPoly dyadicKey ^ 2) (fun _ => dyadicMask k)
    (fun _ => dyadicErr)

private theorem dyadicRlk_valid : dyadicParams.ValidRelinKeys dyadicKey dyadicRlk :=
  ⟨abs_dyadicKey_le, fun _ => ⟨fun _ => dyadicErr, isKSK_kskEncrypt _ _ _ _ _,
    fun _ => abs_dyadicErr_le⟩⟩

private noncomputable def dyadicRotKeys :
    Fin (2 - 1) → KeySwitchKey (2 ^ 2) (dyadicParams.q 3) (dyadicParams.ksLen 3) := fun r =>
  let s' := castPoly (q := dyadicParams.q 3) dyadicKey
  let target := galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 2))
    (odd_powMod_five 2 (2 ^ r.val)) s'
  kskEncrypt dyadicParams.b s' target (fun _ => dyadicMask 3) (fun _ => dyadicErr)

private theorem dyadicSoftmaxErr_lt :
    ckksSoftmaxErr dyadicParams 2 2 0 1 (1 / 3) 6 < 2 ^ 23 := by
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, ckksInvLoopErr, dropLevelsErr, dropErr,
    ckksTotalSumsErr, ckksExpErr, repeatSquareErr, expBaseErr, linCombErr, mulRescaleErr,
    rescaleNoise, Fin.sum_univ_one, Fin.prod_univ_two, dyadicParams]
  norm_num
  linarith

-- Homomorphic reciprocal `ckksInv` (`r = 2`): non-constant slots `(1/2, 3/2)`, ternary secret,
-- nonzero KSK and fresh noise (`E_in = 6`), both slots strictly `< 1 / 5`.
private example :
    let z : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else (3 / 2 : ℂ)
    let ct_x := encrypt (castPoly (q := dyadicParams.q 2) dyadicKey) (dyadicMask 2)
      (encode (m := 2) (by decide) (dyadicParams.Δ 2) z) dyadicErr
    z ⟨0, by decide⟩ ≠ z ⟨1, by decide⟩ ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksInv dyadicParams dyadicRlk 2 0 ct_x) j - (z j)⁻¹‖ < 1 / 5 := by
  intro z ct_x
  have hM_y j : ‖1 - z j‖ ≤ (1 / 2 : ℝ) := by fin_cases j <;> norm_num [z]
  have hE_le : ckksInvErr dyadicParams (1 / 2) 2 0 6 < 2 ^ 15 := by
    simp only [ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise, dyadicParams]
    norm_num
  have hnowrap : dyadicParams.Δ 0 * (∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) +
      ckksInvErr dyadicParams (1 / 2) 2 0 6 < (dyadicParams.q 0 : ℝ) / 2 := by
    rw [Fin.prod_univ_two]
    simp only [dyadicParams] at hE_le ⊢
    norm_num
    linarith
  refine ⟨by norm_num [z], fun j => ?_⟩
  have hz : z j ≠ 0 := by fin_cases j <;> norm_num [z]
  have hdec := decrypt_ckksInv_error_le dyadicParams (fun _ => dyadicRlk_valid) ct_x _ z
    (fun _ => hM_y) (fun _ => phase_encrypt _ _ _ _)
    (fun _ => dyadicEncode_err_le 2 z dyadicErr abs_dyadicErr_le) hnowrap j hz
  refine hdec.trans_lt ?_
  have hana : ‖1 - z j‖ ^ (2 ^ 2) / ‖z j‖ ≤ 1 / 8 := by fin_cases j <;> norm_num [z]
  simp only [dyadicParams] at hE_le ⊢
  linarith

-- Homomorphic division `ckksDiv` (`r = 2`): non-constant slots with distinct quotients
-- `a / b = (2, 4 / 3)`, both slots strictly `< 1 / 5`.
private example :
    let a : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 : ℂ) else (2 : ℂ)
    let b : Fin (2 ^ 2 / 2) → ℂ := fun j => if j.val = 0 then (1 / 2 : ℂ) else (3 / 2 : ℂ)
    let ct_a := encrypt (castPoly (q := dyadicParams.q 1) dyadicKey) (dyadicMask 1)
      (encode (m := 2) (by decide) (dyadicParams.Δ 1) a) dyadicErr
    let ct_b := encrypt (castPoly (q := dyadicParams.q 3) dyadicKey) (dyadicMask 3)
      (encode (m := 2) (by decide) (dyadicParams.Δ 3) b) dyadicErr
    a ⟨0, by decide⟩ / b ⟨0, by decide⟩ ≠ a ⟨1, by decide⟩ / b ⟨1, by decide⟩ ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksDiv dyadicParams dyadicRlk 2 0 ct_a ct_b) j - a j / b j‖ < 1 / 5 := by
  intro a b ct_a ct_b
  have hM_a j : ‖a j‖ ≤ (2 : ℝ) := by fin_cases j <;> norm_num [a]
  have hM_y j : ‖1 - b j‖ ≤ (1 / 2 : ℝ) := by fin_cases j <;> norm_num [b]
  have hE_le : ckksDivErr dyadicParams 2 (1 / 2) 2 0 6 6 < 2 ^ 15 := by
    simp only [ckksDivErr, ckksInvErr, ckksInvLoopErr, mulRescaleErr, rescaleNoise,
      Fin.prod_univ_two, dyadicParams]
    norm_num
  have hnowrap : dyadicParams.Δ 0 * (2 * ∏ i : Fin 2, (1 + (1 / 2 : ℝ) ^ (2 ^ i.val))) +
      ckksDivErr dyadicParams 2 (1 / 2) 2 0 6 6 < (dyadicParams.q 0 : ℝ) / 2 := by
    rw [Fin.prod_univ_two]
    simp only [dyadicParams] at hE_le ⊢
    norm_num
    linarith
  refine ⟨by norm_num [a, b], fun j => ?_⟩
  have hb : b j ≠ 0 := by fin_cases j <;> norm_num [b]
  have hdec := decrypt_ckksDiv_error_le dyadicParams dyadicRlk_valid ct_a ct_b _ _ a b hM_a
    (fun _ => hM_y) (phase_encrypt _ _ _ _) (fun _ => phase_encrypt _ _ _ _)
    (dyadicEncode_err_le 1 a dyadicErr abs_dyadicErr_le)
    (fun _ => dyadicEncode_err_le 3 b dyadicErr abs_dyadicErr_le) hnowrap j hb
  refine hdec.trans_lt ?_
  have hana : ‖a j‖ * (‖1 - b j‖ ^ (2 ^ 2) / ‖b j‖) ≤ 1 / 8 := by fin_cases j <;> norm_num [a, b]
  simp only [dyadicParams] at hE_le ⊢
  linarith

-- `ckksInv` `r = 0` boundary: universally quantified over all `rlk`, `s_key`, and `ct_x`,
-- requiring no key-validity, domain-radius, or input-phase hypotheses.
private example (rlk : (k : ℕ) → KeySwitchKey (2 ^ 2) (dyadicParams.q k) (dyadicParams.ksLen k))
    (s_key : Negacyclic ℤ (2 ^ 2)) (ct_x : Ciphertext (2 ^ 2) (dyadicParams.q 0))
    (j : Fin (2 ^ 2 / 2)) :
    (∃ v' : Negacyclic ℤ (2 ^ 2),
      (ckksInv dyadicParams rlk 0 0 ct_x).phase (castPoly (q := dyadicParams.q 0) s_key) =
        castPoly (q := dyadicParams.q 0) v' ∧
      ∀ j', ‖embedInt (pow_ne_zero 2 two_ne_zero) v' j' - (dyadicParams.Δ 0 : ℂ) * 1‖ ≤ 1 / 2) ∧
    ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
        (castPoly (q := dyadicParams.q 0) s_key)
        (ckksInv dyadicParams rlk 0 0 ct_x) j - (1 : ℂ)⁻¹‖ ≤ (1 / 2) / dyadicParams.Δ 0 := by
  refine ⟨ckksInv_phase_and_error_le dyadicParams (M_y := 0) (E_in := 0)
    (fun h => absurd rfl h) ct_x 0 (fun _ => 1) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h), ?_⟩
  have hdec := decrypt_ckksInv_error_le dyadicParams (s := s_key) (rlk := rlk)
    (fun h => absurd rfl h) ct_x 0 (fun _ => 1) (M_y := 0) (E_in := 0)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (by
      simp [ckksInvErr, dyadicParams]
      norm_num) j one_ne_zero
  simpa only [ckksInvErr, sub_self, norm_zero, pow_zero, zero_pow (by decide : (1 : ℕ) ≠ 0),
    zero_div, add_zero] using hdec

-- BSGS Chebyshev + bootstrap joint-satisfiability witness (`m = 2`, `b = 1`, `s = 2`, `ℓ = 0`,
-- `N = 8`, distinct real slots `u = (1 / 2, -1 / 2)`, degree-7 `c`, `< 1`).
private example :
    let u : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let ct_x := encrypt (castPoly (q := dyadicParams.q 4) dyadicKey) (dyadicMask 4)
      (encode (m := 2) (by decide) (dyadicParams.Δ 4) (fun j => (u j : ℂ))) dyadicErr
    let c : Fin (2 ^ (1 + 2)) → ℝ := fun i =>
      if i.val = 0 ∨ i.val = 7 then (1 / 200 : ℝ) else 0
    let E := ckksChebBSGSErr dyadicParams 1 2 0 6 c
    let y₀ := (decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
      (castPoly (q := dyadicParams.q 0) dyadicKey)
      (ckksChebBSGS dyadicParams dyadicRlk 1 2 0 c ct_x) ⟨0, by decide⟩).re
    let out_eval : ℂ := ((4 / (2 * Real.pi)) * doubleAngleStep^[1] y₀ : ℝ)
    dyadicParams.ValidRelinKeys dyadicKey dyadicRlk ∧ E < 2 ^ 15 ∧
      (∀ j : Fin (2 ^ 2 / 2), ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksChebBSGS dyadicParams dyadicRlk 1 2 0 c ct_x) j -
        ((chebSum c (u j) : ℝ) : ℂ)‖ ≤ E / dyadicParams.Δ 0) ∧
      ‖out_eval - ((-1 : ℝ) : ℂ)‖ < 1 := by
  intro u ct_x c E y₀ out_eval
  have herr : E < 2 ^ 15 := by
    simp only [E, ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr,
      mulRescaleErr, rescaleNoise, chebQuot, chebRem, dyadicParams, c,
      Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
    norm_num
  have hc : ∑ i : Fin (2 ^ (1 + 2)), |c i| = 1 / 100 := by
    simp only [c, Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reducePow, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  have hnowrap : dyadicParams.Δ 0 * (∑ i : Fin (2 ^ (1 + 2)), |c i|) + E <
      (dyadicParams.q 0 : ℝ) / 2 := by
    rw [hc]
    simp only [dyadicParams, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hu : ∀ j : Fin (2 ^ 2 / 2), |u j| ≤ 1 := fun j => by
    simp only [u]
    split_ifs <;> norm_num
  have happrox : |chebSum c (u ⟨0, by decide⟩) -
      Real.cos ((2 * Real.pi * 3 / 4 - Real.pi / 2) / 2 ^ 1)| ≤ 1 / 100 := by
    rw [show (2 * Real.pi * 3 / 4 - Real.pi / 2) / 2 ^ 1 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, sub_zero]
    have hsum : chebSum c (1 / 2 : ℝ) =
        (1 / 200) * (1 + (Polynomial.Chebyshev.T ℝ (7 : ℤ)).eval (1 / 2 : ℝ)) := by
      simp only [chebSum, c, Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reducePow,
        Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
        Polynomial.Chebyshev.T_zero, Polynomial.eval_one]
      norm_num
      ring
    have hT7 : (Polynomial.Chebyshev.T ℝ (7 : ℤ)).eval (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) from Real.cos_pi_div_three.symm,
        Polynomial.Chebyshev.T_real_cos]
      rw [show ((7 : ℤ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + 2 * Real.pi by
            simp only [Int.cast_ofNat]
            ring,
        Real.cos_add_two_pi, Real.cos_pi_div_three]
    change |chebSum c (1 / 2 : ℝ)| ≤ 1 / 100
    rw [hsum, hT7]
    norm_num
  have hδ : (1 : ℕ) ≠ 0 → 5 ^ (1 - 1) * ((1 / 100 : ℝ) + E / dyadicParams.Δ 0) ≤ 1 / 2 :=
    fun _ => by
      simp only [dyadicParams]
      linarith
  have hE_in := dyadicEncode_err_le 4 (fun i => (u i : ℂ)) dyadicErr abs_dyadicErr_le
  have hboot := bootstrap_modReduce_of_chebyshev dyadicParams dyadicKey dyadicRlk dyadicRlk_valid
    c ct_x _ u (phase_encrypt _ _ _ _) hu hE_in hnowrap ⟨0, by decide⟩ (q_boot := 4) (msg := -1)
    (ε := 1) (x := 3) (x_c2s := 3) (ε_c2s := 0) (ε_approx := 1 / 100) (ε_eval := 0) (k := 1)
    (r := 1) (out_eval := out_eval) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    happrox hδ (by simp [out_eval, y₀])
  refine ⟨dyadicRlk_valid, herr, decrypt_ckksChebBSGS_error_le dyadicParams dyadicKey dyadicRlk
    dyadicRlk_valid c ct_x _ u (phase_encrypt _ _ _ _) hu hE_in hnowrap, hboot.trans_lt ?_⟩
  have hfrac : (4 : ℝ) / (2 * Real.pi) < 2 / 3 :=
    (div_lt_iff₀ (by linarith [Real.pi_gt_three])).mpr (by linarith [Real.pi_gt_three])
  have hdiv : ckksChebBSGSErr dyadicParams 1 2 0 6 c / dyadicParams.Δ 0 < 1 / 100 := by
    have : E / dyadicParams.Δ 0 < 1 / 100 := by
      simp only [dyadicParams]
      linarith
    exact this
  nlinarith [Real.pi_gt_three, Real.pi_lt_four, show 0 < (4 : ℝ) / (2 * Real.pi) by positivity]

-- Shifted leveled homomorphic softmax (`r_exp = 2, r_inv = 2, c = 1`): non-constant input
-- `x = (0, 1)` with distinct softmax outputs, ternary secret, nonzero KSK/rot/fresh noise,
-- and both slots decrypted strictly within `< 1 / 10` of `softmax x j`.
private example :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun j => if j.val = 0 then 0 else 1
    let ct_x := encrypt (castPoly (q := dyadicParams.q 6) dyadicKey) (dyadicMask 6)
      (encode (m := 2) (by decide) (dyadicParams.Δ 6) (fun j => (x j : ℂ))) dyadicErr
    softmax x ⟨0, by decide⟩ ≠ softmax x ⟨1, by decide⟩ ∧
      ∀ j : Fin (2 ^ 2 / 2),
        ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
          (castPoly (q := dyadicParams.q 0) dyadicKey)
          (ckksSoftmax dyadicParams dyadicRlk 2 2 0 dyadicRotKeys 1 ct_x) j - (softmax x j : ℂ)‖ <
          1 / 10 := by
  intro x ct_x
  have hrot (r : Fin (2 - 1)) :
      IsKSK dyadicParams.b (castPoly (q := dyadicParams.q 3) dyadicKey)
        (galoisAutomorph (Nat.powMod 5 (2 ^ r.val) (2 * 2 ^ 2))
          (odd_powMod_five 2 (2 ^ r.val)) (castPoly (q := dyadicParams.q 3) dyadicKey))
        (dyadicRotKeys r) (fun _ => dyadicErr) :=
    isKSK_kskEncrypt _ _ _ _ _
  have hx i : |x i - 1| ≤ 1 := by fin_cases i <;> norm_num [x]
  have hlow i : -(2 ^ 2 : ℝ) ≤ x i - 1 := by fin_cases i <;> norm_num [x]
  have hSa : ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1) = 337 / 256 := by
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceDiv, expApprox, x]
    norm_num
  have hMy : |1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1)| ≤ 1 / 3 := by
    rw [hSa]
    norm_num
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hE_soft : ckksSoftmaxErr dyadicParams 2 2 0 1 (1 / 3) 6 < 2 ^ 23 := dyadicSoftmaxErr_lt
  have hnowrap : dyadicParams.Δ 0 * (Real.exp 1 * ∏ i : Fin 2, (1 + (1 / 3 : ℝ) ^ (2 ^ i.val))) +
      ckksSoftmaxErr dyadicParams 2 2 0 1 (1 / 3) 6 < (dyadicParams.q 0 : ℝ) / 2 := by
    rw [Fin.prod_univ_two]
    simp only [dyadicParams] at hE_soft ⊢
    norm_num at he1 ⊢
    linarith
  have hdistinct : softmax x ⟨0, by decide⟩ ≠ softmax x ⟨1, by decide⟩ := by
    intro heq
    have hpos : 0 < ∑ i : Fin (2 ^ 2 / 2), Real.exp (x i) :=
      Finset.sum_pos (fun i _ => Real.exp_pos (x i)) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    have h01 : Real.exp (x ⟨0, by decide⟩) = Real.exp (x ⟨1, by decide⟩) :=
      (div_left_inj₀ hpos.ne').mp heq
    have hval := Real.exp_injective h01
    norm_num [x] at hval
  refine ⟨hdistinct, fun j => ?_⟩
  have hdec := decrypt_ckksSoftmax_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0)
    dyadicParams dyadicRlk_valid dyadicRotKeys (fun _ _ => dyadicErr)
    (fun _ => hrot) (fun _ _ _ => abs_dyadicErr_le) 1 ct_x _ x hx hlow (fun _ => hMy)
    (phase_encrypt _ _ _ _)
    (dyadicEncode_err_le 6 (fun i => (x i : ℂ)) dyadicErr abs_dyadicErr_le) hnowrap j
  refine lt_of_le_of_lt hdec ?_
  have hinv_ana : expApprox 2 (x j - 1) *
      (|1 - ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1)| ^ (2 ^ 2) /
        ∑ i : Fin (2 ^ 2 / 2), expApprox 2 (x i - 1)) < 1 / 130 := by
    rw [hSa]
    fin_cases j <;> norm_num [expApprox, x]
  have hexp_ana :
      (∑ i : Fin (2 ^ 2 / 2), ((x i - 1) ^ 2 / 2 ^ 2) * Real.exp (x i - 1)) /
        ∑ i : Fin (2 ^ 2 / 2), Real.exp (x i - 1) < 1 / 12 := by
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceDiv, Nat.reduceLT, ↓reduceDIte, zero_add]
    have h0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hx0 : x ⟨0, by decide⟩ - 1 = -1 := by norm_num [x]
    have hx1 : x ⟨1, by decide⟩ - 1 = 0 := by norm_num [x]
    simp only [hx0, hx1, Real.exp_zero, zero_pow two_ne_zero, zero_div, zero_mul, add_zero]
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.exp_neg_one_lt_half]
  have hdiv_bound : ckksSoftmaxErr dyadicParams 2 2 0 1 (1 / 3) 6 / dyadicParams.Δ 0 < 1 / 128 := by
    simp only [dyadicParams] at hE_soft ⊢
    norm_num
    linarith
  linarith

-- `ckksSoftmax` `r_exp = 0, r_inv = 0` boundary: universally quantified over all `rotKeys`,
-- proving rotation keys and denominator-radius bounds are unused at `r_inv = 0`.
private example
    (rotKeys : Fin (2 - 1) → KeySwitchKey (2 ^ 2) (dyadicParams.q 1) (dyadicParams.ksLen 1))
    (j : Fin (2 ^ 2 / 2)) :
    let x : Fin (2 ^ 2 / 2) → ℝ := fun _ => 0
    let ct_x := encrypt (castPoly (q := dyadicParams.q 2) dyadicKey) (dyadicMask 2)
      (encode (m := 2) (by decide) (dyadicParams.Δ 2) (fun i => (x i : ℂ))) dyadicErr
    ‖decrypt (pow_ne_zero 2 two_ne_zero) (dyadicParams.Δ 0)
        (castPoly (q := dyadicParams.q 0) dyadicKey)
        (ckksSoftmax dyadicParams dyadicRlk 0 0 0 rotKeys 0 ct_x) j - (softmax x j : ℂ)‖ ≤
      ckksSoftmaxErr dyadicParams 0 0 0 0 0 6 / dyadicParams.Δ 0 + 1 / 2 := by
  intro x ct_x
  have hnowrap : dyadicParams.Δ 0 * (Real.exp 0 * ∏ i : Fin 0, (1 + (0 : ℝ) ^ (2 ^ i.val))) +
      ckksSoftmaxErr dyadicParams 0 0 0 0 0 6 < (dyadicParams.q 0 : ℝ) / 2 := by
    simp only [ckksSoftmaxErr, ckksDivErr, ckksInvErr, dropLevelsErr, ckksExpErr, repeatSquareErr,
      expBaseErr, linCombErr, mulRescaleErr, rescaleNoise, Fin.sum_univ_one, Fin.prod_univ_zero,
      Real.exp_zero, dyadicParams]
    norm_num
  have hdec := decrypt_ckksSoftmax_error_le (r_exp := 0) (r_inv := 0) (ℓ := 0)
    dyadicParams dyadicRlk_valid rotKeys (fun _ _ => 0)
    (fun h => absurd rfl h) (fun h => absurd rfl h) 0 ct_x _ x (B := 0) (M_y := 0) (E_in := 6)
    (fun i => by norm_num [x]) (fun i => by norm_num [x]) (fun h => absurd rfl h)
    (phase_encrypt _ _ _ _)
    (dyadicEncode_err_le 2 (fun i => (x i : ℂ)) dyadicErr abs_dyadicErr_le) hnowrap j
  refine le_trans hdec ?_
  have hSa : ∑ i : Fin (2 ^ 2 / 2), expApprox 0 (x i - 0) = 2 := by
    simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.reducePow, Nat.reduceDiv, expApprox, x]
    norm_num
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [hSa]
  norm_num [expApprox, x]

end LeveledApproxWitnesses

section UnitSlotApproxWitnesses

private noncomputable def unitParams (q0 Δs : ℕ) : LeveledParams 1 where
  q k := 2 ^ (q0 + Δs * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ Δs
  Δ_pos _ := by positivity
  scale_step k := by
    push_cast
    rw [show q0 + Δs * (k + 1) = q0 + Δs * k + Δs by ring, pow_add (2 : ℝ) (q0 + Δs * k),
      div_mul_eq_mul_div, eq_div_iff (by positivity)]
    ring
  b := 10
  ksLen k := (q0 + 9) / 10 + (Δs + 9) / 10 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by
    have h1 : q0 ≤ (q0 + 9) / 10 * 10 := by omega
    have h2 : Δs * k ≤ (Δs + 9) / 10 * k * 10 := by
      rw [mul_assoc, mul_comm k 10, ← mul_assoc]
      exact Nat.mul_le_mul_right k (by omega)
    nlinarith)
  kskBound := 1
  secretBound := 1
  freshBound := 4

private theorem unitParams_ratio (q0 Δs k : ℕ) :
    ((unitParams q0 Δs).q k : ℝ) / ((unitParams q0 Δs).q (k + 1) : ℝ) = 1 / 2 ^ Δs := by
  simp only [unitParams, Nat.cast_pow, Nat.cast_ofNat]
  rw [show q0 + Δs * (k + 1) = q0 + Δs * k + Δs by ring, pow_add (2 : ℝ) (q0 + Δs * k) Δs]
  field_simp

private noncomputable def unitKey : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]

private noncomputable def unitNoise : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 1]

private noncomputable def unitMask (q0 Δs k : ℕ) :
    Negacyclic (ZMod ((unitParams q0 Δs).q k)) (2 ^ 1) :=
  Negacyclic.ofCoeffs ![3, 7]

private theorem abs_unitKey_le : ∀ i, |unitKey.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private theorem abs_unitNoise_le : ∀ i, |unitNoise.coeffs i| ≤ (1 : ℕ) := fun i => by
  fin_cases i <;> decide

private noncomputable def unitRlk (q0 Δs k : ℕ) :
    KeySwitchKey (2 ^ 1) ((unitParams q0 Δs).q k) ((unitParams q0 Δs).ksLen k) :=
  kskEncrypt (unitParams q0 Δs).b (castPoly unitKey) (castPoly unitKey ^ 2)
    (fun _ => unitMask q0 Δs k) (fun _ => unitNoise)

private theorem unitRlk_valid (q0 Δs : ℕ) :
    (unitParams q0 Δs).ValidRelinKeys unitKey (unitRlk q0 Δs) :=
  ⟨abs_unitKey_le, fun _ => ⟨fun _ => unitNoise, isKSK_kskEncrypt _ _ _ _ _,
    fun _ => abs_unitNoise_le⟩⟩

private noncomputable def unitCt (q0 Δs ℓ : ℕ) (x : ℝ) :
    Ciphertext (2 ^ 1) ((unitParams q0 Δs).q ℓ) :=
  encrypt (castPoly unitKey) (unitMask q0 Δs ℓ)
    (encode (m := 1) (by decide) ((unitParams q0 Δs).Δ ℓ) (fun _ => (x : ℂ))) unitNoise

private theorem norm_unitCt_err_le (q0 Δs ℓ : ℕ) (x : ℝ) (j : Fin (2 ^ 1 / 2)) :
    ‖embedInt (pow_ne_zero 1 two_ne_zero)
        (encode (m := 1) (by decide) ((unitParams q0 Δs).Δ ℓ) (fun _ => (x : ℂ)) + unitNoise) j -
      ((unitParams q0 Δs).Δ ℓ : ℂ) * (x : ℂ)‖ ≤ 4 :=
  (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 1) (by decide) ((unitParams q0 Δs).Δ ℓ)
    (fun _ => (x : ℂ)) unitNoise (B := 1)
    (fun i => by exact_mod_cast abs_unitNoise_le i) j).trans (by norm_num)

private theorem unit_sqrt_nowrap {M E : ℝ} (hM : M ≤ 2) (hE : E < 2 ^ 15) :
    (unitParams 40 30).Δ 0 * M + E < ((unitParams 40 30).q 0 : ℝ) / 2 := by
  simp only [unitParams, Nat.cast_pow, Nat.cast_ofNat]
  norm_num
  linarith

private theorem unit_sig_nowrap {M E : ℝ} (hM : M ≤ 4) (hE : E < 2 ^ 10) :
    (unitParams 28 20).Δ 0 * M + E < ((unitParams 28 20).q 0 : ℝ) / 2 := by
  simp only [unitParams, Nat.cast_pow, Nat.cast_ofNat]
  norm_num
  linarith

private theorem dropLevelsErr_sig_le {M : ℝ} (hM : M ≤ 1) :
    ∀ r ℓ : ℕ, ∀ {E B : ℝ}, 0 ≤ B → E ≤ B →
      dropLevelsErr (unitParams 28 20) M r ℓ E ≤ B * 2 ^ r + 4 * 2 ^ r
  | 0, _, _, _, _, hEB => by
    simp only [dropLevelsErr, pow_zero, mul_one]
    linarith
  | r + 1, ℓ, E, B, hB, hEB => by
    have hd : dropErr (unitParams 28 20) (ℓ + r) M E ≤ 2 * B + 4 := by
      simp only [dropErr, unitParams_ratio, rescaleNoise, rescaleNoiseOfBound]
      simp only [unitParams]
      norm_num
      linarith
    have hstep := dropLevelsErr_sig_le hM r ℓ (by linarith) hd
    rw [dropLevelsErr, pow_succ]
    have h2 : (0 : ℝ) < 2 ^ r := by positivity
    linarith

private theorem exp_neg_term_le {u d : ℝ} (hu : 0 ≤ u) (hd : 0 < d) :
    Real.exp (-u) * u ^ 2 / 4 / (d * (1 + Real.exp (-u))) ≤ u ^ 2 / (8 * d) := by
  have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hden : 0 < d * (1 + Real.exp (-u)) := mul_pos hd (by positivity)
  rw [div_le_div_iff₀ hden (by positivity)]
  have hnonneg : 0 ≤ u ^ 2 * d * (1 - Real.exp (-u)) :=
    mul_nonneg (mul_nonneg (sq_nonneg u) hd.le) (sub_nonneg.mpr he)
  linarith

private theorem wit_prod_two : ∏ i : Fin 2, (1 + (1 / 4 : ℝ) ^ (2 ^ i.val)) = 85 / 64 := by
  rw [Fin.prod_univ_two]
  norm_num

private theorem wit_sig_err_bounds {ℓ : ℕ} (hℓ : ℓ ≤ 1) :
    0 ≤ ckksSigmoidErr (unitParams 28 20) 2 2 (1 / 2) (1 / 4) (1 / 4) ℓ 4 ∧
      ckksSigmoidErr (unitParams 28 20) 2 2 (1 / 2) (1 / 4) (1 / 4) ℓ 4 < 2 ^ 10 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hℓ with rfl | rfl <;>
  · simp only [ckksSigmoidErr, ckksScaledSigmoidErr, ckksExpErr, repeatSquareErr, expBaseErr,
      ckksInvErr, ckksInvLoopErr, linCombErr, mulRescaleErr, rescaleNoise, rescaleNoiseOfBound,
      expApprox, unitParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [show ∏ i : Fin (1 + 1), (1 + (1 / 4 : ℝ) ^ (2 ^ i.val)) = 85 / 64 from wit_prod_two]
    norm_num

private theorem wit_silu_err_lt :
    ckksSiluErr (unitParams 28 20) 2 2 (1 / 2) (1 / 4) (1 / 4) 0 4 < 2 ^ 10 := by
  have hdrop : dropLevelsErr (unitParams 28 20) (1 / 4) (2 + 2 + 3) (0 + 1) 4 ≤ 1024 :=
    (dropLevelsErr_sig_le (by norm_num) 7 1 (by norm_num) le_rfl).trans (by norm_num)
  obtain ⟨hsig0, hsig⟩ := wit_sig_err_bounds (ℓ := 1) le_rfl
  unfold ckksSiluErr mulRescaleErr rescaleNoise rescaleNoiseOfBound
  rw [unitParams_ratio 28 20 0, wit_prod_two]
  set d := dropLevelsErr (unitParams 28 20) (1 / 4) (2 + 2 + 3) (0 + 1) 4
  set s := ckksSigmoidErr (unitParams 28 20) 2 2 (1 / 2) (1 / 4) (1 / 4) (0 + 1) 4
  rw [show (unitParams 28 20).Δ (0 + 1) = 2 ^ 20 from rfl,
    show ((unitParams 28 20).ksLen (0 + 1) : ℝ) = 5 by norm_num [unitParams],
    show ((2 ^ (unitParams 28 20).b - 1 : ℕ) : ℝ) = 1023 by norm_num [unitParams],
    show ((unitParams 28 20).kskBound : ℝ) = 1 by norm_num [unitParams],
    show ((unitParams 28 20).secretBound : ℝ) = 1 by norm_num [unitParams]]
  norm_num only
  nlinarith

-- End-to-end `ckksSqrt` and `ckksInvSqrt` (`m = 1`, `r = 2`, depth `4` on `x = 3 / 4`):
-- nonzero ternary secret, mask, noise, and RLK noise, strictly within `1 / 100`.
private example :
    let P := unitParams 40 30
    let ct := unitCt 40 30 4 (3 / 4)
    let j0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
    let ys := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey) (ckksSqrt P (unitRlk 40 30) 2 0 ct) j0
    let yi := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey) (ckksInvSqrt P (unitRlk 40 30) 2 0 ct) j0
    ‖ys - (Real.sqrt (3 / 4) : ℂ)‖ < 1 / 100 ∧ ‖yi - ((Real.sqrt (3 / 4))⁻¹ : ℂ)‖ < 1 / 100 := by
  intro P ct j0 ys yi
  have hEs : ckksSqrtErr P (1 / 4) 2 0 4 < 2 ^ 15 := by
    simp only [P, ckksSqrtErr, ckksWilkesLoopErr, mulRescaleErr, dropErr, linCombErr, rescaleNoise,
      rescaleNoiseOfBound, unitParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num
  have hEi : ckksInvSqrtErr P (1 / 4) 2 0 4 < 2 ^ 15 := by
    simp only [P, ckksInvSqrtErr, ckksWilkesLoopErr, mulRescaleErr, dropErr, linCombErr,
      rescaleNoise, rescaleNoiseOfBound, unitParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    norm_num
  have hs_le : Real.sqrt (3 / 4) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs_inv : (Real.sqrt (3 / 4))⁻¹ ≤ 2 := by
    have hlo : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le
        (Real.sqrt_le_sqrt (by norm_num))
    exact (inv_anti₀ (by norm_num) hlo).trans_eq (by norm_num)
  have hds := decrypt_ckksSqrt_error_le P (fun _ => unitRlk_valid 40 30) ct _
    (fun _ => 3 / 4) (M_b := 1 / 4) (fun _ => by norm_num) (by norm_num)
    (phase_encrypt _ _ _ _) (norm_unitCt_err_le 40 30 4 _) (unit_sqrt_nowrap (by norm_num) hEs) j0
  have hdi := decrypt_ckksInvSqrt_error_le (r := 2) (ℓ := 0) P (fun _ => unitRlk_valid 40 30)
    ct _ (fun _ => 3 / 4) (c_lo := 3 / 4) (M_b := 1 / 4) (fun _ => by norm_num) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num) (fun _ => by norm_num) (fun _ => phase_encrypt _ _ _ _)
    (fun _ => norm_unitCt_err_le 40 30 4 _)
    (by
      simp only [show ¬((2 : ℕ) = 0) by decide, ↓reduceIte]
      exact unit_sqrt_nowrap hs_inv hEi)
    j0 (fun h => absurd h (by decide))
  have hpow : |(3 / 4 : ℝ) - 1| ^ (2 ^ 2) = 1 / 256 := by norm_num
  have hΔ : P.Δ 0 = 2 ^ 30 := rfl
  simp only [hpow, hΔ] at hds hdi
  exact ⟨hds.trans_lt (by linarith), hdi.trans_lt (by linarith)⟩

-- `ckksSqrt` and `ckksInvSqrt` `r = 0` boundary: universally quantified over arbitrary `rlk`
-- (and, for `ckksInvSqrt`, arbitrary `s_key` and `ct_x` with `x = 9 > 2`).
private example (rlk : (k : ℕ) →
      KeySwitchKey (2 ^ 1) ((unitParams 40 30).q k) ((unitParams 40 30).ksLen k))
    (s_key : Negacyclic ℤ (2 ^ 1)) (ct_x : Ciphertext (2 ^ 1) ((unitParams 40 30).q 0))
    (j : Fin (2 ^ 1 / 2)) :
    let P := unitParams 40 30
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
        (castPoly (q := P.q 0) unitKey) (ckksSqrt P rlk 0 0 (unitCt 40 30 0 1)) j -
        (Real.sqrt 1 : ℂ)‖ ≤ 4 / P.Δ 0 ∧
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
        (ckksInvSqrt P rlk 0 0 ct_x) j - ((Real.sqrt 9)⁻¹ : ℂ)‖ ≤
      (1 / 2) / P.Δ 0 + 8 / 3 := by
  intro P
  have hds := decrypt_ckksSqrt_error_le P (s_key := unitKey) (rlk := rlk)
    (fun h => absurd rfl h) (unitCt 40 30 0 1) _ (fun _ => 1) (M_b := 0) (fun _ => by norm_num)
    (by norm_num) (phase_encrypt _ _ _ _) (norm_unitCt_err_le 40 30 0 1)
    (by
      simp only [P, ckksSqrtErr, unitParams]
      norm_num) j
  have hdi := decrypt_ckksInvSqrt_error_le P (s_key := s_key) (rlk := rlk)
    (fun h => absurd rfl h) ct_x 0 (fun _ => 9) (c_lo := 0) (M_b := 0) (E_in := 0)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (by
      simp only [P, ckksInvSqrtErr, unitParams]
      norm_num) j (fun _ => by norm_num)
  have h9 : Real.sqrt 9 = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨by simpa [ckksSqrtErr] using hds, hdi.trans_eq ?_⟩
  simp only [ckksInvSqrtErr, h9]
  norm_num

-- End-to-end `ckksSigmoid`, `ckksTanh`, and `ckksSilu` (`m = 1`, `r_exp = 2`, `r_inv = 2`,
-- `c = 1 / 2`, `x = 1 / 4`), strictly within `1 / 20`.
private example :
    let P := unitParams 28 20
    let j0 : Fin (2 ^ 1 / 2) := ⟨0, by decide⟩
    let ys := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey)
      (ckksSigmoid P (unitRlk 28 20) 2 2 (1 / 2) 0 (unitCt 28 20 7 (1 / 4))) j0
    let yt := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey)
      (ckksTanh P (unitRlk 28 20) 2 2 (1 / 2) 0 (unitCt 28 20 7 (1 / 4))) j0
    let yu := decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
      (castPoly (q := P.q 0) unitKey)
      (ckksSilu P (unitRlk 28 20) 2 2 (1 / 2) 0 (unitCt 28 20 8 (1 / 4))) j0
    ‖ys - (Real.sigmoid (1 / 4) : ℂ)‖ < 1 / 20 ∧ ‖yt - (Real.tanh (1 / 4) : ℂ)‖ < 1 / 20 ∧
      ‖yu - (silu (1 / 4) : ℂ)‖ < 1 / 20 := by
  intro P j0 ys yt yu
  have hEs := (wit_sig_err_bounds (ℓ := 0) (by decide)).2
  have hEt : ckksTanhErr P 2 2 (1 / 2) (1 / 4) (1 / 4) 0 4 < 2 ^ 10 := by
    simp only [P, ckksTanhErr, ckksScaledSigmoidErr, ckksExpErr, repeatSquareErr, expBaseErr,
      ckksInvErr, ckksInvLoopErr, linCombErr, mulRescaleErr, rescaleNoise, rescaleNoiseOfBound,
      expApprox, unitParams, Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [show ∏ i : Fin (1 + 1), (1 + (1 / 4 : ℝ) ^ (2 ^ i.val)) = 85 / 64 from wit_prod_two]
    norm_num
  have hEu := wit_silu_err_lt
  have hM_s : |(1 / 2 : ℝ)| * ∏ i : Fin 2, (1 + (1 / 4 : ℝ) ^ (2 ^ i.val)) ≤ 1 := by
    rw [wit_prod_two]
    norm_num
  have hds := decrypt_ckksSigmoid_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0) P
    (fun _ => unitRlk_valid 28 20) (1 / 2) (unitCt 28 20 7 (1 / 4)) _ (fun _ => 1 / 4)
    (B := 1 / 4) (M_y := 1 / 4) (fun _ => phase_encrypt _ _ _ _) (fun _ _ => by norm_num)
    (fun _ => norm_unitCt_err_le 28 20 7 _) (fun _ _ => by norm_num [expApprox])
    (unit_sig_nowrap (by linarith) hEs) j0 (by norm_num)
  have hdt := decrypt_ckksTanh_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0) P
    (fun _ => unitRlk_valid 28 20) (1 / 2) (unitCt 28 20 7 (1 / 4)) _ (fun _ => 1 / 4)
    (B := 1 / 4) (M_y := 1 / 4) (fun _ => phase_encrypt _ _ _ _) (fun _ _ => by norm_num)
    (fun _ => norm_unitCt_err_le 28 20 7 _) (fun _ _ => by norm_num [expApprox])
    (unit_sig_nowrap (by linarith) hEt) j0 (by norm_num)
  have hdu := decrypt_ckksSilu_error_le (r_exp := 2) (r_inv := 2) (ℓ := 0) P
    (unitRlk_valid 28 20) (1 / 2) (unitCt 28 20 8 (1 / 4)) _ (fun _ => 1 / 4)
    (B := 1 / 4) (M_y := 1 / 4) (phase_encrypt _ _ _ _) (fun _ => by norm_num)
    (norm_unitCt_err_le 28 20 8 _) (fun _ _ => by norm_num [expApprox])
    (unit_sig_nowrap (by linarith) hEu) j0 (by norm_num)
  have ht1 : Real.exp (-(1 / 4)) * (1 / 4) ^ 2 / 4 /
      ((1 + expApprox 2 (-(1 / 4))) * (1 + Real.exp (-(1 / 4)))) < 1 / 100 :=
    (exp_neg_term_le (u := 1 / 4) (d := 1 + expApprox 2 (-(1 / 4))) (by norm_num)
      (by norm_num [expApprox])).trans_lt (by norm_num [expApprox])
  have ht2 : Real.exp (-(2 * (1 / 4))) * (2 * (1 / 4)) ^ 2 / 4 /
      ((1 + expApprox 2 (-(2 * (1 / 4)))) * (1 + Real.exp (-(2 * (1 / 4))))) < 1 / 45 :=
    (exp_neg_term_le (u := 2 * (1 / 4)) (d := 1 + expApprox 2 (-(2 * (1 / 4)))) (by norm_num)
      (by norm_num [expApprox])).trans_lt (by norm_num [expApprox])
  have ha1 : |1 - (1 / 2) * (1 + expApprox 2 (-(1 / 4)))| ^ (2 ^ 2) /
      (1 + expApprox 2 (-(1 / 4))) < 1 / 1000 := by norm_num [expApprox]
  have ha2 : |1 - (1 / 2) * (1 + expApprox 2 (-(2 * (1 / 4))))| ^ (2 ^ 2) /
      (1 + expApprox 2 (-(2 * (1 / 4)))) < 2 / 1000 := by norm_num [expApprox]
  have hΔ : P.Δ 0 = 2 ^ 20 := rfl
  rw [hΔ] at hds hdt hdu
  exact ⟨hds.trans_lt (by linarith), hdt.trans_lt (by linarith),
    hdu.trans_lt (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith)⟩

-- `ckksSigmoid` and `ckksTanh` `r_exp = 0, r_inv = 0` boundary: universally quantified over
-- arbitrary `rlk`, `s_key`, and `ct_x` (at `c = 1 / 2`, `x = 0`).
private example (rlk : (k : ℕ) →
      KeySwitchKey (2 ^ 1) ((unitParams 28 20).q k) ((unitParams 28 20).ksLen k))
    (s_key : Negacyclic ℤ (2 ^ 1)) (ct_x : Ciphertext (2 ^ 1) ((unitParams 28 20).q 3))
    (j : Fin (2 ^ 1 / 2)) :
    let P := unitParams 28 20
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
        (ckksSigmoid P rlk 0 0 (1 / 2) 0 ct_x) j - (Real.sigmoid 0 : ℂ)‖ ≤
      (1 / 2) / P.Δ 0 ∧
    ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
        (ckksTanh P rlk 0 0 (1 / 2) 0 ct_x) j - (Real.tanh 0 : ℂ)‖ ≤
      1 / P.Δ 0 := by
  intro P
  have hds := decrypt_ckksSigmoid_error_le (r_exp := 0) (r_inv := 0) (ℓ := 0) P
    (s_key := s_key) (rlk := rlk) (fun h => absurd rfl h) (1 / 2) ct_x 0 (fun _ => 0)
    (B := 0) (M_y := 0) (E_in := 0) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h)
    (by
      simp only [P, ckksSigmoidErr, ckksScaledSigmoidErr, Finset.univ_eq_empty, Finset.prod_empty,
        unitParams]
      norm_num) j (by norm_num)
  have hdt := decrypt_ckksTanh_error_le (r_exp := 0) (r_inv := 0) (ℓ := 0) P
    (s_key := s_key) (rlk := rlk) (fun h => absurd rfl h) (1 / 2) ct_x 0 (fun _ => 0)
    (B := 0) (M_y := 0) (E_in := 0) (fun h => absurd rfl h) (fun h => absurd rfl h)
    (fun h => absurd rfl h) (fun h => absurd rfl h)
    (by
      simp only [P, ckksTanhErr, ckksScaledSigmoidErr, Finset.univ_eq_empty, Finset.prod_empty,
        unitParams]
      norm_num) j (by norm_num)
  refine ⟨hds.trans_eq ?_, hdt.trans_eq ?_⟩
  · simp only [ckksSigmoidErr, ckksScaledSigmoidErr, expApprox]
    norm_num
  · simp only [ckksTanhErr, ckksScaledSigmoidErr, expApprox]
    norm_num

end UnitSlotApproxWitnesses

end CslibFrontierTests.Crypto.CKKS
