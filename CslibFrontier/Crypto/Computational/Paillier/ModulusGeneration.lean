/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.Encryption.OptKeyGen
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.ModulusGeneration
import CslibFrontier.Crypto.Computational.Paillier.Statistical
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum.Prime

/-!
# Native balanced-modulus generation and IND-CPA Paillier instantiation

Constructs a native uniform strict-PPT fallible balanced-modulus generator `genBalancedModulus` and
Paillier key generator `nativeKeyGen` on top of `Cslib.Crypto.genModulus`, proves exact validity and
Paillier decryption completeness on every emitted key pair together with statistical closeness to
the conditioned balanced-modulus setup `balancedModulusSetup : ℕ → PMF BalancedModulus.Desc`, and
proves a step toward Paillier IND-CPA security (after [KatzLindell2020], Theorem 15.13, locator
not verified; closing the remaining assumption gap is tracked in #5293): `DCR` is assumed relative
to `balancedModulusSetup` (the output law of `genBalancedModulus (max n 3)` conditioned on
`GoodBalancedPair (max n 3)`), whereas [KatzLindell2020] states DCR relative to `GenModulus` itself.

## Modeling choices and source deviations

* **Certified primality and `Option` failure propagation**: whereas [KatzLindell2020], Section 9.2.3
  (`GenModulus`), emits the unverified output of two probabilistic Miller-Rabin prime draws,
  `isBalancedModulusPair` additionally checks deterministic polynomial-time primality (`Nat.Prime`,
  certified via [AKS2004] `Cslib.Complexity.primes_mem_P`) alongside
  `p ≠ q ∧ 2 < p ∧ 2 < q ∧ p.size = q.size`, and `genBalancedModulus` / `nativeKeyGen` propagate
  `none` whenever `genModulus` fails, draws equal or composite factors, or receives `n < 3` (never
  substituting a hardcoded fallback key pair). Consequently, every `some keys` in the support of
  `nativeKeyGen n` comes from a genuine `n`-bit `BalancedModulus.Desc` and satisfies exact Paillier
  decryption completeness (`decrypt_encrypt_of_mem_support_nativeKeyGen`) and additive homomorphism
  (`decrypt_addCiphertexts_of_mem_support_nativeKeyGen`).

## Main definitions

* `Cslib.Crypto.Paillier.isBalancedModulusPair`: decidable runtime check for `BalancedModulus.Valid`
  (`p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧ p.size = q.size`).
* `Cslib.Crypto.Paillier.genBalancedModulus`: strict-PPT fallible balanced-modulus pair generator
  wrapping `Cslib.Crypto.genModulus` with certified primality validation and `none` failure.
* `Cslib.Crypto.Paillier.nativeKeyGen`: strict-PPT fallible Paillier key generator returning
  `some (encNat (p * q), encProd encNat encNat (p * q, (p - 1) * (q - 1)))` on valid factors or
  `none` on failure.
* `Cslib.Crypto.Paillier.GoodBalancedPair`: factor pairs yielding a `BalancedModulus.Desc` whose
  primes each have at least `n` bits.
* `Cslib.Crypto.Paillier.balancedModulusSetup`: `PMF BalancedModulus.Desc` obtained by conditioning
  `genBalancedModulus (max n 3)` on `GoodBalancedPair (max n 3)`.
* `Cslib.Crypto.Paillier.nativeModulusErr`: failure-tail bound `(6 * n ^ 2 + 6 * n + 2) / 2 ^ n`.

## Main results

* `Cslib.Crypto.Paillier.isBalancedModulusPair_eq_true_iff`: exact equivalence between
  `isBalancedModulusPair p q = true` and `BalancedModulus.Valid (p, q)`.
* `Cslib.Crypto.Paillier.isPPTOn_genBalancedModulus`,
  `Cslib.Crypto.Paillier.isPPTOn_nativeKeyGen`: uniform strict-PPT certificates for the fallible
  modulus and key generators.
* `Cslib.Crypto.Paillier.eval_genBalancedModulus_lt_three`: for `n < 3`, the generator
  deterministically returns `none`.
* `Cslib.Crypto.Paillier.goodBalancedPair_of_mem_support_genBalancedModulus`,
  `Cslib.Crypto.Paillier.exists_desc_of_mem_support_nativeKeyGen`,
  `Cslib.Crypto.Paillier.decrypt_encrypt_of_mem_support_nativeKeyGen`,
  `Cslib.Crypto.Paillier.decrypt_addCiphertexts_of_mem_support_nativeKeyGen`: every emitted factor
  pair and key pair is a valid `n`-bit `BalancedModulus.Desc` satisfying exact Paillier decryption
  completeness and plaintext-addition preservation.
* `Cslib.Crypto.Paillier.toOuterMeasure_genBalancedModulus_not_good_le`,
  `Cslib.Crypto.Paillier.toOuterMeasure_nativeKeyGen_not_desc_le`: the modulus and key generators
  fail (`none`) with probability at most `(6 n² + 6 n + 2) / 2 ^ n`.
* `Cslib.Crypto.Paillier.map_val_balancedModulusSetup`: for `3 ≤ n`, pushing
  `balancedModulusSetup n` forward along `some ∘ Subtype.val` recovers `genBalancedModulus n`
  conditioned on `GoodBalancedPair n`.
* `Cslib.Crypto.Paillier.closeTo_genBalancedModulus_balancedModulusSetup`,
  `Cslib.Crypto.Paillier.closeTo_nativeKeyGen_idealKeyGen`,
  `Cslib.Crypto.Paillier.closeTo_orEmptyKeyGen_nativeKeyGen_idealKeyGen`: statistical closeness
  (`CloseTo`) between the native generators and `balancedModulusSetup`.
* `Cslib.Crypto.Paillier.closeTo_decrypt_encrypt_nativeKeyGen_of_lt`,
  `Cslib.Crypto.Paillier.closeTo_decrypt_addCiphertexts_nativeKeyGen_of_lt`,
  `Cslib.Crypto.Paillier.closeTo_addCiphertexts_nativeKeyGen`: statistical correctness and additive
  rerandomization (`10 / 2 ^ n`) under `nativeKeyGen`.
* `Cslib.Crypto.Paillier.validMessages_nil`,
  `Cslib.Crypto.Paillier.advantage_nativeGame_le_dcr`,
  `Cslib.Crypto.Paillier.DCR.indcpaOn_nativePaillier`: empty-key challenge rejection and
  quantitative and asymptotic steps toward Paillier IND-CPA security (`INDCPAOptOn`) for
  `(nativeKeyGen, encrypt)` under `DCR balancedModulusSetup` (after [KatzLindell2020],
  Theorem 15.13, locator not verified).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2.3 (`GenModulus`), Construction 15.11, and Theorem 15.13 (locators not verified).
* [M. Agrawal, N. Kayal, N. Saxena, *PRIMES is in P*][AKS2004]
-/

public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Native balanced-modulus and key generators -/

/-- Decidable check that `(p, q)` is a valid balanced-modulus prime pair
(`p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧ p.size = q.size`). -/
@[expose] def isBalancedModulusPair (p q : ℕ) : Bool :=
  decide (p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧ p.size = q.size)

/-- `isBalancedModulusPair p q` holds if and only if `BalancedModulus.Valid (p, q)`. -/
theorem isBalancedModulusPair_eq_true_iff {p q : ℕ} :
    isBalancedModulusPair p q = true ↔ Valid (p, q) := by
  simp only [isBalancedModulusPair, decide_eq_true_eq]
  exact ⟨fun ⟨hp, hq, hne, hp2, hq2, hsz⟩ => ⟨hp, hq, hne, hp2, hq2, hsz⟩,
    fun ⟨hp, hq, hne, hp2, hq2, hsz⟩ => ⟨hp, hq, hne, hp2, hq2, hsz⟩⟩

/-- Encode the Paillier key pair `(N, ⟨N, φ(N)⟩)` from prime factors `(p, q)`. -/
@[expose] def keyPairOfFactors (pq : ℕ × ℕ) : List Bool × List Bool :=
  let (p, q) := pq
  let N := p * q
  let t := (p - 1) * (q - 1)
  (encNat N, encProd encNat encNat (N, t))

/-- Map an optional output of `genModulus` to a validated balanced prime pair `some (p, q)`,
propagating `none` when `genModulus` fails or `(p, q)` fails `isBalancedModulusPair`. -/
private def pairOfGenModulusOut : Option (ℕ × ℕ × ℕ) → Option (ℕ × ℕ)
  | some (_, p, q) => if isBalancedModulusPair p q then some (p, q) else none
  | none => none

/-- **Native balanced-modulus generator**: runs `genModulus n` and keeps `some (p, q)` when `(p, q)`
passes `isBalancedModulusPair` (including deterministic primality verification), returning `none`
otherwise. -/
noncomputable def genBalancedModulus (n : ℕ) : ProbComp (Option (ℕ × ℕ)) := do
  let out ← genModulus n
  return pairOfGenModulusOut out

/-- **Native Paillier key generator**: samples `pq? ← genBalancedModulus n` and outputs
`some (encNat (p * q), encProd encNat encNat (p * q, (p - 1) * (q - 1)))` on `some (p, q)`, or
`none` when modulus generation fails. -/
@[expose] noncomputable def nativeKeyGen (n : ℕ) :
    ProbComp (Option (List Bool × List Bool)) := do
  let pq? ← genBalancedModulus n
  return pq?.map keyPairOfFactors

/-- Failure-tail bound `(6 * n ^ 2 + 6 * n + 2) / 2 ^ n` for native balanced-modulus generation. -/
noncomputable abbrev nativeModulusErr (n : ℕ) : ℝ≥0 :=
  ((6 * n ^ 2 + 6 * n + 2 : ℕ) : ℝ≥0) / 2 ^ n

private theorem coe_nativeModulusErr (n : ℕ) :
    (nativeModulusErr n : ℝ≥0∞) =
      (6 * (n : ℝ≥0∞) ^ 2 + 6 * (n : ℝ≥0∞) + 2) * (2 ^ n : ℝ≥0∞)⁻¹ := by
  simp only [nativeModulusErr, div_eq_mul_inv]
  push_cast
  ring

private theorem one_le_nativeModulusErr_of_lt_three {n : ℕ} (hn : n < 3) :
    (1 : ℝ≥0∞) ≤ (nativeModulusErr n : ℝ≥0∞) := by
  have hnn : (1 : ℝ≥0) ≤ nativeModulusErr n := by
    rw [← NNReal.coe_le_coe]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      norm_num [nativeModulusErr]
  exact_mod_cast hnn

/-! ### Efficiency certificates -/

section Efficiency

/-- Postprocessing `genModulus` into a validated optional pair is computable in polynomial time. -/
private theorem computableInPolyTime_pairOfGenModulusOut :
    ComputableInPolyTime pairOfGenModulusOut
      (encSilentOption (encProd encNat (encProd encNat encNat)))
      (encSilentOption (encProd encNat encNat)) := by
  let EOut := encSilentOption (encProd encNat (encProd encNat encNat))
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun _ (x : ℕ × ℕ × ℕ) =>
      if isBalancedModulusPair x.snd.fst x.snd.snd then some x.snd else none)
    (ComputableInPolyTime.id' (encIn := EOut)) (.const none)
    (by realize_ppt [isBalancedModulusPair])
  refine helim.of_enc_eq fun out => ?_
  cases out <;> rfl

/-- `genBalancedModulus` is uniform strict PPT in `n`. -/
theorem isPPTOn_genBalancedModulus :
    IsPPTOn encUnary (encSilentOption (encProd encNat encNat)) genBalancedModulus := by
  have _ := isPPTOn_genModulus
  have _ := computableInPolyTime_pairOfGenModulusOut
  realize_ppt [genBalancedModulus]

private theorem computableInPolyTime_map_keyPairOfFactors :
    ComputableInPolyTime (Option.map keyPairOfFactors)
      (encSilentOption (encProd encNat encNat))
      (encSilentOption (encProd encBits encBits)) :=
  ComputableInPolyTime.id'.optionMapWithInput (by realize_ppt [keyPairOfFactors])

/-- `nativeKeyGen` is uniform strict PPT in `n`. -/
theorem isPPTOn_nativeKeyGen :
    IsPPTOn encUnary (encSilentOption (encProd encBits encBits)) nativeKeyGen := by
  have _ := isPPTOn_genBalancedModulus
  have _ := computableInPolyTime_map_keyPairOfFactors
  realize_ppt [nativeKeyGen]

end Efficiency

/-! ### Support soundness, exact completeness, and failure-tail bounds -/

/-- A balanced-modulus factor pair whose primes each have at least `n` bits. -/
@[expose] def GoodBalancedPair (n : ℕ) (pq : ℕ × ℕ) : Prop :=
  Valid pq ∧ n ≤ pq.fst.size ∧ n ≤ pq.snd.size

private theorem pairOfGenModulusOut_eq_none_of_lt_three {n : ℕ} (hn : n < 3)
    {out : Option (ℕ × ℕ × ℕ)} (hout : out ∈ (ProbComp.eval (genModulus n)).support) :
    pairOfGenModulusOut out = none := by
  cases out with
  | none => rfl
  | some t =>
    rcases t with ⟨_, p, q⟩
    obtain ⟨hp_lo, hp_hi, hq_lo, hq_hi, _⟩ := mem_support_genModulus_bounds hout
    have hbal : isBalancedModulusPair p q = false := by
      simp only [isBalancedModulusPair, decide_eq_false_iff_not, not_and]
      intro _ _ hne hp2 hq2
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        simp only [Nat.zero_sub, Nat.add_one_sub_one, pow_zero, pow_one]
          at hp_lo hp_hi hq_lo hq_hi <;>
        omega
    simp only [pairOfGenModulusOut, hbal, Bool.false_eq_true, ↓reduceIte]

/-- For `n < 3`, no distinct odd `n`-bit prime pair exists, so `genBalancedModulus n` reduces to
`PMF.pure none`. -/
theorem eval_genBalancedModulus_lt_three {n : ℕ} (hn : n < 3) :
    ProbComp.eval (genBalancedModulus n) = PMF.pure none := by
  simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure]
  exact PMF.bind_eq_pure_of_forall_mem_support fun _ hout =>
    congrArg PMF.pure (pairOfGenModulusOut_eq_none_of_lt_three hn hout)

/-- Every `some pq` in the support of `genBalancedModulus n` is a valid balanced prime pair whose
factors both have exact bit length `n`. -/
theorem goodBalancedPair_of_mem_support_genBalancedModulus {n : ℕ} {pq : ℕ × ℕ}
    (h : some pq ∈ (ProbComp.eval (genBalancedModulus n)).support) :
    GoodBalancedPair n pq ∧ pq.fst.size = n ∧ pq.snd.size = n := by
  have hn3 : 3 ≤ n := by
    by_contra hlt
    rw [eval_genBalancedModulus_lt_three (by omega : n < 3), PMF.support_pure,
      Set.mem_singleton_iff] at h
    cases h
  simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at h
  rcases h with ⟨_ | ⟨_, p, q⟩, hout, hpair⟩
  · simp [pairOfGenModulusOut] at hpair
  · simp only [pairOfGenModulusOut] at hpair
    split_ifs at hpair with hbal
    cases hpair
    have hvalid : Valid (p, q) := isBalancedModulusPair_eq_true_iff.mp hbal
    obtain ⟨hp_lo, hp_hi, hq_lo, hq_hi, _⟩ := mem_support_genModulus_bounds hout
    have hp_sz : p.size = n :=
      le_antisymm (Nat.size_le.mpr hp_hi) (by have := Nat.lt_size.mpr hp_lo; omega)
    have hq_sz : q.size = n :=
      le_antisymm (Nat.size_le.mpr hq_hi) (by have := Nat.lt_size.mpr hq_lo; omega)
    exact ⟨⟨hvalid, hp_sz.ge, hq_sz.ge⟩, hp_sz, hq_sz⟩

private theorem eval_nativeKeyGen (n : ℕ) :
    ProbComp.eval (nativeKeyGen n) =
      (ProbComp.eval (genBalancedModulus n)).map (Option.map keyPairOfFactors) := by
  rw [nativeKeyGen, ProbComp.eval_bind]
  simp only [ProbComp.eval_pure]
  exact PMF.bind_pure_comp (Option.map keyPairOfFactors) _

private theorem mem_support_keyGen_pure (d : Desc) (n : ℕ) :
    (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) ∈
      (ProbComp.eval (keyGen (fun _ => pure d) n)).support := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.support_pure,
    Set.mem_singleton_iff]

/-- Every `some keys` emitted by `nativeKeyGen n` is the encoded Paillier key pair of a valid
`BalancedModulus.Desc` whose prime factors both have exact bit length `n`. -/
theorem exists_desc_of_mem_support_nativeKeyGen {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : some keys ∈ (ProbComp.eval (nativeKeyGen n)).support) :
    ∃ d : Desc, d.p.size = n ∧ d.q.size = n ∧
      keys = (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) := by
  rw [eval_nativeKeyGen, PMF.mem_support_map_iff] at hkeys
  rcases hkeys with ⟨_ | pq, hpq, hmap⟩
  · cases hmap
  · simp only [Option.map_some, Option.some.injEq] at hmap
    obtain ⟨⟨hvalid, _, _⟩, hp_sz, hq_sz⟩ := goodBalancedPair_of_mem_support_genBalancedModulus hpq
    exact ⟨⟨pq, hvalid⟩, hp_sz, hq_sz, hmap.symm⟩

/-- **Exact decryption completeness of `nativeKeyGen`**: every key pair `some keys` in the support
of `nativeKeyGen n` decrypts every supported ciphertext of `m < ofBits keys.1` back to
`some (encNat m)`. -/
theorem decrypt_encrypt_of_mem_support_nativeKeyGen {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : some keys ∈ (ProbComp.eval (nativeKeyGen n)).support) {m : ℕ} (hm : m < ofBits keys.1)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = some (encNat m) := by
  obtain ⟨d, _, _, rfl⟩ := exists_desc_of_mem_support_nativeKeyGen hkeys
  exact decrypt_encrypt (mem_support_keyGen_pure d n) hm hct

/-- **Exact homomorphic addition under `nativeKeyGen`**: every key pair `some keys` in the support
of `nativeKeyGen n` preserves plaintext addition modulo `ofBits keys.1` under `decrypt`. -/
theorem decrypt_addCiphertexts_of_mem_support_nativeKeyGen {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : some keys ∈ (ProbComp.eval (nativeKeyGen n)).support) {m₁ m₂ : ℕ}
    {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n keys.1 m₂)).support) :
    decrypt keys.2 (addCiphertexts keys.1 ct₁ ct₂) =
      some (encNat ((m₁ + m₂) % ofBits keys.1)) := by
  obtain ⟨d, _, _, rfl⟩ := exists_desc_of_mem_support_nativeKeyGen hkeys
  exact decrypt_addCiphertexts (mem_support_keyGen_pure d n) hct₁ hct₂

private theorem goodBalancedPair_of_primes {n p q : ℕ} (hn : 3 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp_lo : 2 ^ (n - 1) ≤ p) (hp_hi : p < 2 ^ n)
    (hq_lo : 2 ^ (n - 1) ≤ q) (hq_hi : q < 2 ^ n) :
    GoodBalancedPair n (p, q) ∧ isBalancedModulusPair p q = true := by
  have h4 : 4 ≤ 2 ^ (n - 1) :=
    (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 < p := by omega
  have hq2 : 2 < q := by omega
  have hp_lt_sz : n - 1 < p.size := Nat.lt_size.mpr hp_lo
  have hq_lt_sz : n - 1 < q.size := Nat.lt_size.mpr hq_lo
  have hp_size : p.size = n := le_antisymm (Nat.size_le.mpr hp_hi) (by omega)
  have hq_size : q.size = n := le_antisymm (Nat.size_le.mpr hq_hi) (by omega)
  have hv : Valid (p, q) := ⟨hp, hq, hpq, hp2, hq2, hp_size.trans hq_size.symm⟩
  exact ⟨⟨hv, hp_size.ge, hq_size.ge⟩, isBalancedModulusPair_eq_true_iff.mpr hv⟩

/-- **Failure tail of `genBalancedModulus`**: for every `n`, the probability that
`genBalancedModulus n` fails to output `some pq` for a valid balanced prime pair whose factors each
have at least `n` bits is at most `(6 * n ^ 2 + 6 * n + 2) / 2 ^ n`. -/
theorem toOuterMeasure_genBalancedModulus_not_good_le (n : ℕ) :
    (ProbComp.eval (genBalancedModulus n)).toOuterMeasure
      {out | ¬ ∃ pq, out = some pq ∧ GoodBalancedPair n pq} ≤
      (nativeModulusErr n : ℝ≥0∞) := by
  by_cases hn : n < 3
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans
      (one_le_nativeModulusErr_of_lt_three hn)
  · have hn3 : 3 ≤ n := by omega
    let badGen : Set (Option (ℕ × ℕ × ℕ)) :=
      {out | ¬ ∃ p q, out = some (p * q, p, q) ∧ p.Prime ∧ q.Prime ∧
        2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n}
    let diagGen : Set (Option (ℕ × ℕ × ℕ)) :=
      {out | ∃ p, out = some (p * p, p, p) ∧ p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n}
    have hmap : ProbComp.eval (genBalancedModulus n) =
        (ProbComp.eval (genModulus n)).map pairOfGenModulusOut := by
      simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
        Function.comp_def]
    have hsub : (ProbComp.eval (genBalancedModulus n)).toOuterMeasure
        {out | ¬ ∃ pq, out = some pq ∧ GoodBalancedPair n pq} ≤
        (ProbComp.eval (genModulus n)).toOuterMeasure badGen +
          (ProbComp.eval (genModulus n)).toOuterMeasure diagGen := by
      rw [hmap, PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono fun out hout => ?_).trans
        (MeasureTheory.measure_union_le _ _)
      by_cases hbad : out ∈ badGen
      · exact Or.inl hbad
      · right
        simp only [badGen, Set.mem_ofPred_eq, not_not] at hbad
        rcases hbad with ⟨p, q, rfl, hp, hq, hp_lo, hp_hi, hq_lo, hq_hi⟩
        by_cases hpq : p = q
        · subst hpq
          exact ⟨p, rfl, hp, hp_lo, hp_hi⟩
        · obtain ⟨hgood, hbal⟩ :=
            goodBalancedPair_of_primes hn3 hp hq hpq hp_lo hp_hi hq_lo hq_hi
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, pairOfGenModulusOut, hbal, ↓reduceIte]
            at hout
          exact False.elim (hout ⟨(p, q), rfl, hgood⟩)
    calc (ProbComp.eval (genBalancedModulus n)).toOuterMeasure
          {out | ¬ ∃ pq, out = some pq ∧ GoodBalancedPair n pq}
        ≤ (ProbComp.eval (genModulus n)).toOuterMeasure badGen +
            (ProbComp.eval (genModulus n)).toOuterMeasure diagGen := hsub
      _ ≤ (6 * (n : ℝ≥0∞) ^ 2 + 2) * (2 ^ n : ℝ≥0∞)⁻¹ +
            (6 * (n : ℝ≥0∞)) * (2 ^ n : ℝ≥0∞)⁻¹ :=
          add_le_add (toOuterMeasure_genModulus_invalid_le_inv_two_pow n)
            (toOuterMeasure_genModulus_diag_le n)
      _ = (nativeModulusErr n : ℝ≥0∞) := by rw [coe_nativeModulusErr]; ring

/-- For every `n ≥ 3`, `genBalancedModulus n` assigns positive probability to outputting `some pq`
with `GoodBalancedPair n pq`. -/
theorem exists_goodBalancedPair_mem_support {n : ℕ} (hn : 3 ≤ n) :
    ∃ out ∈ {out | ∃ pq, out = some pq ∧ GoodBalancedPair n pq},
      out ∈ (ProbComp.eval (genBalancedModulus n)).support := by
  obtain ⟨p, q, hp, hq, hp_prime, hq_prime, hpq⟩ := Nat.exists_two_primes_Ico (by omega : 1 < n)
  rw [Finset.mem_Ico] at hp hq
  have hprime_sup : ∀ r, 2 ^ (n - 1) ≤ r → r < 2 ^ n → r.Prime →
      some r ∈ (ProbComp.eval (randomPrime n)).support := fun r hr_lo hr_hi hr_p => by
    rw [PMF.mem_support_iff, eval_randomPrime_some hr_lo hr_hi hr_p]
    refine mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))) ?_
    have hpos : 0 < 3 * n ^ 2 := by nlinarith
    have h0 : (0 : ℕ) ∈ Finset.range (3 * n ^ 2) := Finset.mem_range.mpr hpos
    have hle1 : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range (3 * n ^ 2),
        ((ProbComp.eval (primeAttempt n)).toOuterMeasure {a | ¬ a.snd = true}) ^ i := by
      simpa using Finset.single_le_sum (f := fun i =>
        ((ProbComp.eval (primeAttempt n)).toOuterMeasure {a | ¬ a.snd = true}) ^ i)
        (fun _ _ => zero_le) h0
    exact (lt_of_lt_of_le zero_lt_one hle1).ne'
  have hgen_sup : some (p * q, p, q) ∈ (ProbComp.eval (genModulus n)).support :=
    mem_support_genModulus_iff.mpr
      ⟨hprime_sup p hp.left hp.right hp_prime, hprime_sup q hq.left hq.right hq_prime, rfl⟩
  obtain ⟨hgood, hbal⟩ :=
    goodBalancedPair_of_primes hn hp_prime hq_prime hpq hp.left hp.right hq.left hq.right
  refine ⟨some (p, q), ⟨(p, q), rfl, hgood⟩, ?_⟩
  simp only [genBalancedModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff]
  exact ⟨some (p * q, p, q), hgen_sup, by simp only [pairOfGenModulusOut, hbal, ↓reduceIte]⟩

/-! ### Conditioned `BalancedModulus.Desc` setup and `CloseTo` transfer -/

open Classical in
/-- Extract a `BalancedModulus.Desc` from a validated optional output on the conditioned support. -/
private noncomputable def toBalancedDescOpt (out : Option (ℕ × ℕ)) : Desc :=
  if h : ∃ pq, out = some pq ∧ Valid pq then
    ⟨h.choose, h.choose_spec.2⟩
  else
    ⟨(5, 7), ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by decide⟩⟩

private theorem toBalancedDescOpt_some {pq : ℕ × ℕ} (hv : Valid pq) :
    toBalancedDescOpt (some pq) = ⟨pq, hv⟩ := by
  have hex : ∃ pq', (some pq : Option (ℕ × ℕ)) = some pq' ∧ Valid pq' := ⟨pq, rfl, hv⟩
  rw [toBalancedDescOpt, dite_eq_left hex]
  exact Subtype.ext (Option.some.inj hex.choose_spec.1.symm)

/-- **Conditioned balanced-modulus setup**: conditions `genBalancedModulus (max n 3)` on producing
`some pq` for a valid balanced modulus pair whose primes each have at least `max n 3` bits. -/
noncomputable def balancedModulusSetup (n : ℕ) : PMF Desc :=
  ((ProbComp.eval (genBalancedModulus (max n 3))).filter
    {out | ∃ pq, out = some pq ∧ GoodBalancedPair (max n 3) pq}
    (exists_goodBalancedPair_mem_support (le_max_right n 3))).map toBalancedDescOpt

/-- Every modulus description in the support of `balancedModulusSetup n` has factors of at least
`n` bits. -/
theorem mem_support_balancedModulusSetup_size (n : ℕ) :
    ∀ d ∈ (balancedModulusSetup n).support, n ≤ d.p.size ∧ n ≤ d.q.size := by
  intro d hd
  rw [balancedModulusSetup, PMF.support_map] at hd
  obtain ⟨out, hout, rfl⟩ := hd
  rw [PMF.mem_support_filter_iff] at hout
  rcases hout with ⟨⟨pq, rfl, hvalid, hp_sz, hq_sz⟩, _⟩
  rw [toBalancedDescOpt_some hvalid]
  exact ⟨(le_max_left n 3).trans hp_sz, (le_max_left n 3).trans hq_sz⟩

/-- For `3 ≤ n`, pushing `balancedModulusSetup n` forward along `some ∘ Subtype.val` recovers
`genBalancedModulus n` conditioned on `GoodBalancedPair n`. -/
theorem map_val_balancedModulusSetup {n : ℕ} (hn : 3 ≤ n) :
    (balancedModulusSetup n).map (fun d => some d.val) =
      (ProbComp.eval (genBalancedModulus n)).filter
        {out | ∃ pq, out = some pq ∧ GoodBalancedPair n pq}
        (exists_goodBalancedPair_mem_support hn) := by
  rw [balancedModulusSetup]
  simp_rw [max_eq_left hn]
  rw [PMF.map_comp]
  refine (PMF.map_congr_on_support _ _ id fun x hx => ?_).trans (PMF.map_id _)
  rw [PMF.mem_support_filter_iff] at hx
  rcases hx with ⟨⟨pq, rfl, hv, _, _⟩, _⟩
  simp only [Function.comp_apply, toBalancedDescOpt_some hv, id_eq]

/-- `genBalancedModulus n` is within `nativeModulusErr n` statistical distance (`CloseTo`) of the
conditioned law `(balancedModulusSetup n).map (fun d => some d.val)`. -/
theorem closeTo_genBalancedModulus_balancedModulusSetup (n : ℕ) :
    CloseTo (ProbComp.eval (genBalancedModulus n))
      ((balancedModulusSetup n).map fun d => some d.val) (nativeModulusErr n : ℝ≥0∞) := by
  by_cases hn : n < 3
  · exact fun E => (Probability.PMF.toOuterMeasure_le_one _ E).trans
      ((one_le_nativeModulusErr_of_lt_three hn).trans le_add_self)
  · rw [map_val_balancedModulusSetup (by omega : 3 ≤ n)]
    exact closeTo_self_filter_of_le _ _ _ (toOuterMeasure_genBalancedModulus_not_good_le n)

/-- The optional public-key marginal of `nativeKeyGen n` is within `nativeModulusErr n` statistical
distance of `(balancedModulusSetup n).map (fun d => some (encNat d.modulus))`. -/
theorem closeTo_nativeKeyGen_idealKeyGen (n : ℕ) :
    CloseTo ((ProbComp.eval (nativeKeyGen n)).map (Option.map Prod.fst))
      ((balancedModulusSetup n).map fun d => some (encNat d.modulus))
      (nativeModulusErr n : ℝ≥0∞) := by
  have h1 : (ProbComp.eval (nativeKeyGen n)).map (Option.map Prod.fst) =
      (ProbComp.eval (genBalancedModulus n)).map
        (Option.map fun pq => encNat (pq.fst * pq.snd)) := by
    rw [eval_nativeKeyGen, PMF.map_comp]
    congr 1
    ext (_ | pq) <;> rfl
  have h2 : (balancedModulusSetup n).map (fun d => some (encNat d.modulus)) =
      ((balancedModulusSetup n).map fun d => some d.val).map
        (Option.map fun pq => encNat (pq.fst * pq.snd)) := by
    simp only [PMF.map_comp, Function.comp_def, Option.map_some, Desc.modulus, Desc.p, Desc.q]
  rw [h1, h2]
  exact (closeTo_genBalancedModulus_balancedModulusSetup n).map _

/-- The public-key marginal of `orEmptyKeyGen nativeKeyGen n` is within `nativeModulusErr n`
statistical distance of `(balancedModulusSetup n).map (fun d => encNat d.modulus)`. -/
theorem closeTo_orEmptyKeyGen_nativeKeyGen_idealKeyGen (n : ℕ) :
    CloseTo ((ProbComp.eval (orEmptyKeyGen nativeKeyGen n)).map Prod.fst)
      ((balancedModulusSetup n).map fun d => encNat d.modulus)
      (nativeModulusErr n : ℝ≥0∞) := by
  have h1 : (ProbComp.eval (orEmptyKeyGen nativeKeyGen n)).map Prod.fst =
      ((ProbComp.eval (nativeKeyGen n)).map (Option.map Prod.fst)).map (·.getD []) := by
    simp only [orEmptyKeyGen, ProbComp.eval_map, PMF.map_comp]
    congr 1
    ext (_ | _) <;> rfl
  have h2 : (balancedModulusSetup n).map (fun d => encNat d.modulus) =
      ((balancedModulusSetup n).map fun d => some (encNat d.modulus)).map (·.getD []) := by
    simp only [PMF.map_comp, Function.comp_def, Option.getD_some]
  rw [h1, h2]
  exact (closeTo_nativeKeyGen_idealKeyGen n).map _

/-- Outside probability `nativeModulusErr n`, `nativeKeyGen n` outputs
`some (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))` for a valid Paillier
description `d` with `n`-bit factors. -/
theorem toOuterMeasure_nativeKeyGen_not_desc_le (n : ℕ) :
    (ProbComp.eval (nativeKeyGen n)).toOuterMeasure
      {out | ¬ ∃ d : Desc, n ≤ d.p.size ∧ n ≤ d.q.size ∧
        out = some (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))} ≤
      (nativeModulusErr n : ℝ≥0∞) := by
  rw [eval_nativeKeyGen, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono ?_).trans
    (toOuterMeasure_genBalancedModulus_not_good_le n)
  rintro out hout ⟨pq, rfl, hgood⟩
  apply hout
  let d : Desc := ⟨pq, hgood.left⟩
  exact ⟨d, hgood.right.left, hgood.right.right, by
    simp [keyPairOfFactors, d, Desc.modulus, Desc.totient, Desc.p, Desc.q]⟩

/-! ### Conditional and statistical correctness and homomorphism -/

private def goodOptKeyPairs (n : ℕ) : Set (Option (List Bool × List Bool)) :=
  {out | ∃ d : Desc, n ≤ d.p.size ∧ n ≤ d.q.size ∧
    out = some (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))}

private theorem closeTo_nativeKeyGen_bind_pure {β : Type} (n : ℕ)
    (K : Option (List Bool × List Bool) → PMF β) (target : β)
    (hK : ∀ keys, some keys ∈ (ProbComp.eval (nativeKeyGen n)).support →
      K (some keys) = PMF.pure target) :
    CloseTo ((ProbComp.eval (nativeKeyGen n)).bind K) (PMF.pure target)
      (nativeModulusErr n : ℝ≥0∞) := by
  rw [closeTo_pure_iff]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le (ProbComp.eval (nativeKeyGen n)) K
    (goodOptKeyPairs n) {target}ᶜ 0 ?_).trans ?_
  · rintro _ hsupp ⟨d, _, _, rfl⟩
    rw [hK _ hsupp, PMF.toOuterMeasure_pure_apply]
    simp
  · rw [add_zero]
    exact toOuterMeasure_nativeKeyGen_not_desc_le n

private theorem two_pow_le_modulus_of_size {n : ℕ} {d : Desc}
    (hp : n ≤ d.p.size) (hq : n ≤ d.q.size) :
    2 ^ (2 * n - 2) ≤ d.modulus := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact d.one_lt_modulus.le
  · have hp_lo : 2 ^ (n - 1) ≤ d.p := Nat.lt_size.mp (by omega : n - 1 < d.p.size)
    have hq_lo : 2 ^ (n - 1) ≤ d.q := Nat.lt_size.mp (by omega : n - 1 < d.q.size)
    rw [show 2 * n - 2 = (n - 1) + (n - 1) by omega, pow_add]
    exact Nat.mul_le_mul hp_lo hq_lo

/-- Unconditional statistical decryption correctness under `nativeKeyGen` for every `n` and every
`n`-bit-safe message `m < 2 ^ (2 * n - 2)`. -/
theorem closeTo_decrypt_encrypt_nativeKeyGen_of_lt {n m : ℕ}
    (hm : m < 2 ^ (2 * n - 2)) :
    CloseTo
      (ProbComp.eval do
        match ← nativeKeyGen n with
        | none => return none
        | some keys =>
          let ct ← encrypt n keys.fst m
          return decrypt keys.snd ct)
      (PMF.pure (some (encNat m))) (nativeModulusErr n : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind]
  refine closeTo_nativeKeyGen_bind_pure n _ (some (encNat m)) fun keys hkeys => ?_
  obtain ⟨d, hp, hq, hkeq⟩ := exists_desc_of_mem_support_nativeKeyGen hkeys
  have hm_lt : m < ofBits keys.fst := by
    rw [hkeq, ofBits_encNat]
    exact lt_of_lt_of_le hm (two_pow_le_modulus_of_size hp.ge hq.ge)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  exact PMF.bind_eq_pure_of_forall_mem_support fun ct hct =>
    congrArg PMF.pure (decrypt_encrypt_of_mem_support_nativeKeyGen hkeys hm_lt hct)

/-- Statistical plaintext-addition correctness under `nativeKeyGen` for every `n` and
`m₁ + m₂ < 2 ^ (2 * n - 2)`. -/
theorem closeTo_decrypt_addCiphertexts_nativeKeyGen_of_lt {n m₁ m₂ : ℕ}
    (hm : m₁ + m₂ < 2 ^ (2 * n - 2)) :
    CloseTo
      (ProbComp.eval do
        match ← nativeKeyGen n with
        | none => return none
        | some keys =>
          let ct₁ ← encrypt n keys.fst m₁
          let ct₂ ← encrypt n keys.fst m₂
          return decrypt keys.snd (addCiphertexts keys.fst ct₁ ct₂))
      (PMF.pure (some (encNat (m₁ + m₂)))) (nativeModulusErr n : ℝ≥0∞) := by
  simp only [ProbComp.eval_bind]
  refine closeTo_nativeKeyGen_bind_pure n _ (some (encNat (m₁ + m₂))) fun keys hkeys => ?_
  obtain ⟨d, hp, hq, hkeq⟩ := exists_desc_of_mem_support_nativeKeyGen hkeys
  have hm_lt : m₁ + m₂ < ofBits keys.fst := by
    rw [hkeq, ofBits_encNat]
    exact lt_of_lt_of_le hm (two_pow_le_modulus_of_size hp.ge hq.ge)
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_eq_pure_of_forall_mem_support fun ct₁ hct₁ => ?_
  exact PMF.bind_eq_pure_of_forall_mem_support fun ct₂ hct₂ => congrArg PMF.pure (by
    rw [decrypt_addCiphertexts_of_mem_support_nativeKeyGen hkeys hct₁ hct₂, Nat.mod_eq_of_lt hm_lt])

private theorem closeTo_addCiphertexts_pair (d : Desc) (n m₁ m₂ : ℕ)
    (hp : n ≤ d.p.size) (hq : n ≤ d.q.size) :
    CloseTo
      ((ProbComp.eval (encrypt n (encNat d.modulus) m₁)).bind fun ct₁ =>
        (ProbComp.eval (encrypt n (encNat d.modulus) m₂)).bind fun ct₂ =>
          PMF.pure (some (encNat d.modulus, addCiphertexts (encNat d.modulus) ct₁ ct₂)))
      ((ProbComp.eval (encrypt n (encNat d.modulus) (m₁ + m₂))).bind fun ct =>
        PMF.pure (some (encNat d.modulus, ct)))
      (10 / 2 ^ n) := by
  have h := (closeTo_addCiphertexts d n m₁ m₂ ⟨hp, hq⟩).map
    (fun ct => some (encNat d.modulus, ct))
  have hlhs :
      (ProbComp.eval (do
        let ct₁ ← encrypt n (encNat d.modulus) m₁
        let ct₂ ← encrypt n (encNat d.modulus) m₂
        return addCiphertexts (encNat d.modulus) ct₁ ct₂)).map
          (fun ct => some (encNat d.modulus, ct)) =
        (ProbComp.eval (encrypt n (encNat d.modulus) m₁)).bind fun ct₁ =>
          (ProbComp.eval (encrypt n (encNat d.modulus) m₂)).bind fun ct₂ =>
            PMF.pure (some (encNat d.modulus, addCiphertexts (encNat d.modulus) ct₁ ct₂)) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  have hrhs :
      (ProbComp.eval (encrypt n (encNat d.modulus) (m₁ + m₂))).map
          (fun ct => some (encNat d.modulus, ct)) =
        (ProbComp.eval (encrypt n (encNat d.modulus) (m₁ + m₂))).bind fun ct =>
          PMF.pure (some (encNat d.modulus, ct)) :=
    (PMF.bind_pure_comp (fun ct => some (encNat d.modulus, ct)) _).symm
  rwa [hlhs, hrhs] at h

/-- Statistical rerandomization under `nativeKeyGen`: multiplying two independent word encryptions
under any emitted public key (and propagating `none` on key-generation failure) is within
`10 / 2 ^ n` of fresh encryption of the sum under the same key draw. -/
theorem closeTo_addCiphertexts_nativeKeyGen (n m₁ m₂ : ℕ) :
    CloseTo
      (ProbComp.eval do
        match ← nativeKeyGen n with
        | none => return none
        | some keys =>
          let ct₁ ← encrypt n keys.fst m₁
          let ct₂ ← encrypt n keys.fst m₂
          return some (keys.fst, addCiphertexts keys.fst ct₁ ct₂))
      (ProbComp.eval do
        match ← nativeKeyGen n with
        | none => return none
        | some keys =>
          let ct ← encrypt n keys.fst (m₁ + m₂)
          return some (keys.fst, ct))
      (10 / 2 ^ n) := by
  simp only [ProbComp.eval_bind]
  refine CloseTo.bind_right (ProbComp.eval (nativeKeyGen n)) fun keys? hkeys? => ?_
  cases keys? with
  | none =>
    simp only [ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le
  | some keys =>
    obtain ⟨d, hp, hq, rfl⟩ := exists_desc_of_mem_support_nativeKeyGen hkeys?
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure] using
      closeTo_addCiphertexts_pair d n m₁ m₂ hp.ge hq.ge

/-! ### IND-CPA step under DCR on `balancedModulusSetup` -/

/-- The empty public key `[]` decodes to modulus `0`, rejecting every challenge message pair. -/
@[simp] theorem validMessages_nil (n m₀ m₁ : ℕ) : validMessages n [] m₀ m₁ = false := by
  simp [validMessages, ofBits]

/-- Quantitative IND-CPA security bound for native Paillier (step after [KatzLindell2020],
Theorem 15.13, locator not verified): the chosen-message distinguishing advantage of `adversary`
against `(nativeKeyGen, encrypt)` in `optGameOn` at parameter `n` is bounded by the two DCR
advantages of `dcrDistinguisher` relative to `balancedModulusSetup` plus
`(12 * n ^ 2 + 12 * n + 14) / 2 ^ n`. -/
theorem advantage_nativeGame_le_dcr (adversary : AdversaryOf ℕ) (n : ℕ) :
    Encryption.advantage (optGameOn validMessages nativeKeyGen encrypt adversary) n ≤
      Game.advantage (dcrRealGame balancedModulusSetup (dcrDistinguisher adversary false) n)
        (dcrRandomGame balancedModulusSetup (dcrDistinguisher adversary false) n) +
      Game.advantage (dcrRealGame balancedModulusSetup (dcrDistinguisher adversary true) n)
        (dcrRandomGame balancedModulusSetup (dcrDistinguisher adversary true) n) +
      ((12 * n ^ 2 + 12 * n + 14 : ℕ) : ℝ≥0) / 2 ^ n := by
  simp only [Encryption.advantage,
    eval_optGameOn_eq_eval_gameOn_orEmptyKeyGen (validMessages_nil n)]
  refine (advantage_gameOn_le_dcr_of_closeTo (keyGen := orEmptyKeyGen nativeKeyGen)
    (setup := balancedModulusSetup) (ε := nativeModulusErr n)
    (closeTo_orEmptyKeyGen_nativeKeyGen_idealKeyGen n)
    (mem_support_balancedModulusSetup_size n) adversary).trans_eq ?_
  congr 1
  dsimp only [nativeModulusErr]
  push_cast
  ring

/-- Step toward Paillier IND-CPA security (after [KatzLindell2020], Theorem 15.13, locator not
verified; closing this gap is tracked in #5293): if decisional composite residuosity is hard
relative to `balancedModulusSetup` (the output law of `genBalancedModulus (max n 3)` conditioned on
`GoodBalancedPair (max n 3)`, whereas [KatzLindell2020] states DCR relative to `GenModulus`
itself), then `(nativeKeyGen, encrypt)` satisfies `Encryption.INDCPAOptOn validMessages encNat`. -/
theorem DCR.indcpaOn_nativePaillier (hDCR : DCR balancedModulusSetup) :
    INDCPAOptOn validMessages encNat nativeKeyGen encrypt := by
  have hneg : Negligible nativeModulusErr :=
    (show PolynomiallyBounded fun n => 6 * n ^ 2 + 6 * n + 2 by fun_prop).negligible_div_two_pow
  rw [indcpaOptOn_iff_indcpaOn_orEmptyKeyGen validMessages_nil]
  exact DCR.indcpaOn_of_closeTo (keyGen := orEmptyKeyGen nativeKeyGen)
    (setup := balancedModulusSetup) (ε := nativeModulusErr)
    closeTo_orEmptyKeyGen_nativeKeyGen_idealKeyGen hneg
    mem_support_balancedModulusSetup_size hDCR

end Cslib.Crypto.Paillier
