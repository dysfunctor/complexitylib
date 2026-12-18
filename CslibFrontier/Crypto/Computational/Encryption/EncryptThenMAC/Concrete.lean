/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Concrete Query Bounds and Reduction Steps for Encrypt-then-MAC

This module provides finite concrete advantage inequalities, conditional resource-parametric
reduction steps, and time-unbounded `Game.WithinQueries` transfers for Encrypt-then-MAC
(`encryptThenMAC E M hctLen`) and its PRF-based instantiation (`prfEncryptThenMAC`), building on
`CslibFrontier/Crypto/Computational/Encryption/EncryptThenMAC.lean`,
`CslibFrontier/Crypto/Computational/Encryption/Authenticated.lean`,
`CslibFrontier/Crypto/Computational/MAC.lean`, and `CslibFrontier/Crypto/Game/Concrete.lean`.

## Resource and model scope (`#4088`, `#5285`, `#5293`)

* **Unfolded concrete predicates:** Every theorem directly uses
  `Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin` without extra
  wrapper abbreviations.
* **Direct finite inequalities:** `advantage_ccaGame_encryptThenMAC_le` and
  `advantage_ccaGame_prfEncryptThenMAC_le` state unconditional finite inequalities relating CCA
  games to the constructed reducers (`etmToCPAAdversary`, `etmToMACForger`, `ccaToCPAAdversary`,
  `ccaToCIHiddenBitAdversary`, `cpaToPrfDistinguisher`, `macToPrfDistinguisher`, and
  `MACScheme.reindexForger`), with no admissibility premise on those reducers.
* **Conditional reduction steps (`*_of_reduction_le`):** Each `*_of_reduction_le` lemma below is
  a conditional algebraic reduction step—not a cited endpoint security theorem—parameterized by
  caller-supplied `(Within*, mapRes)` preserving the constructed reduction. Instantiating those
  classes with unbounded-description computational predicates (`IsOraclePPT`,
  `Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
  pointwise `IndistinguishableWithin`/`SuccWithin` until `#5285` description-size budgets exist.
* **Time-unbounded `Game.WithinQueries` caveat:** The `*Queries` theorems assume
  `Game.WithinQueries` bounds (unbounded runtime and description size), so computational primitives
  cannot attain small error against such adversaries; the intended regime is information-theoretic
  or one-time bounded `SymmetricCipher` / `MACScheme` instances.

## Main results

* `Cslib.Crypto.isQueryBounded_cpaToPrfDistinguisher`: query-count preservation for
  `cpaToPrfDistinguisher` on arbitrary auxiliary inputs `aux`.
* `Cslib.Crypto.advantage_ccaGame_encryptThenMAC_le`,
  `Cslib.Crypto.advantage_ccaGame_prfEncryptThenMAC_le`: unconditional finite IND-CCA advantage
  inequalities against constructed reducers (using `IsDecryptionQueryBounded` in the generic case).
* `Cslib.Crypto.intctxtWithin_encryptThenMAC_of_reduction_le`,
  `Cslib.Crypto.oneTimeINTCTXTWithin_encryptThenMAC_of_reduction_le`,
  `Cslib.Crypto.indcpaWithin_encryptThenMAC_of_reduction_le`,
  `Cslib.Crypto.oneTimeINDCPAWithin_encryptThenMAC_of_reduction_le`,
  `Cslib.Crypto.indcpaWithin_prfCipher_of_reduction_le`: conditional algebraic reduction steps over
  caller-supplied `(Within, mapRes)`.
* `Cslib.Crypto.intctxtQueries_encryptThenMAC`,
  `Cslib.Crypto.oneTimeINTCTXTQueries_encryptThenMAC`,
  `Cslib.Crypto.indcpaQueries_encryptThenMAC`,
  `Cslib.Crypto.oneTimeINDCPAQueries_encryptThenMAC`,
  `Cslib.Crypto.indccaQueries_encryptThenMAC`: time-unbounded `q`-query transfers for generic
  `(E, M)`, with `indccaQueries_encryptThenMAC` giving `ε_cpa n q + 2 * q * ε_mac n q`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 5.3–5.4, 6.1–6.2, and Chapter 9, Sections 9.1–9.4.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Query-Count Preservation and Unconditional Finite Advantage Bounds -/

/-- Query-count preservation for `cpaToPrfDistinguisher`: each encryption query of
`adversary n []` triggers at most one PRF query at any auxiliary input `aux` ([BonehShoup2023],
Theorem 5.2). -/
theorem isQueryBounded_cpaToPrfDistinguisher {adversary : OracleDistinguisher}
    {bit : Bool} {n Q : ℕ} (hq : (adversary n []).IsQueryBounded Q) (aux : List Bool) :
    (cpaToPrfDistinguisher adversary bit n aux).IsQueryBounded Q := by
  refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun req _ => ?_) hq ()
  dsimp only [cpaToPrfHandler, StateT.run]
  split
  · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
  · exact .pure _ 1

/-- Internal `4 * Qd n` two-world AE ⇒ CCA inequality derived from
`SymmetricCipher.guessingAdvantage_guessBit_ccaGame_le_two_mul` and
`Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit`. -/
private theorem advantage_ccaGame_le_four_mul (E : SymmetricCipher) (ctBound Qd : ℕ → ℕ)
    (adversary : CCAAdversary) (n : ℕ)
    (hqd : SymmetricCipher.IsDecryptionQueryBounded (adversary n []) (Qd n))
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
        (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) :
        ℝ) +
      4 * (Qd n : ℝ) *
        (Game.succProbability
          (ProbComp.eval
            (E.ciGame (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound Qd adversary) n)) :
          ℝ) := by
  have hcca : (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
        (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) =
      2 * (Game.guessingAdvantage
        (ProbComp.eval (Experiment.guessBit fun b => E.ccaGame adversary b n)) : ℝ) :=
    mod_cast Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
      (fun b => E.ccaGame adversary b n)
  have hcpa : (Game.advantage
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) :
        ℝ) =
      2 * (Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit fun b =>
        E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) b n)) : ℝ) :=
    mod_cast Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
      (fun b => E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) b n)
  have h94 := SymmetricCipher.guessingAdvantage_guessBit_ccaGame_le_two_mul
    E ctBound Qd adversary n hqd hctBound
  linarith

/-- **Finite concrete IND-CCA bound for Encrypt-then-MAC** ([BonehShoup2023], Theorems 9.1–9.2):
every CCA adversary making at most `qd` decryption queries against `encryptThenMAC E M hctLen` has
distinguishing advantage at most the CPA advantage of
`etmToCPAAdversary M (ccaToCPAAdversary ctBound adv)` against `E` plus `4 * qd` times the
SUF-CMA forgery probability of
`etmToMACForger E M tagBound (ccaToCIHiddenBitAdversary ctBound (fun _ => qd) adv)` against `M`. -/
theorem advantage_ccaGame_encryptThenMAC_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (ctBound tagBound : ℕ → ℕ)
    (adv : CCAAdversary) (n qd : ℕ)
    (hctBound : (encryptThenMAC E M hctLen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hqd : SymmetricCipher.IsDecryptionQueryBounded (adv n []) qd) :
    Game.advantage (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
      (ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n)) ≤
      Game.advantage
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            false n))
        (ProbComp.eval
          (E.cpaGame (etmToCPAAdversary M (SymmetricCipher.ccaToCPAAdversary ctBound adv))
            true n)) +
      4 * (qd : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (M.sufCmaGame
              (etmToMACForger E M tagBound
                (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => qd) adv)) n)) := by
  have hae := advantage_ccaGame_le_four_mul (encryptThenMAC E M hctLen) ctBound (fun _ => qd)
    adv n hqd hctBound
  rw [advantage_cpaGame_encryptThenMAC_eq E M hctLen _ n,
    succProbability_ciGame_encryptThenMAC_eq E M hctLen tagBound _ n htagBound] at hae
  exact NNReal.coe_le_coe.mp (by simpa using hae)

/-- End-to-end finite IND-CCA advantage bound for `prfEncryptThenMAC family hpoly hlen`
([BonehShoup2023], Theorems 5.2, 6.2, and 9.2): bounds the CCA advantage of any `q`-query
adversary by the actual PRF advantages of the constructed distinguishers at `n` and `2 * n` plus
`2 * q ^ 2 / 2 ^ n + 4 * q / 2 ^ (2 * n)`. -/
theorem advantage_ccaGame_prfEncryptThenMAC_le
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (ctBound tagBound : ℕ → ℕ) (adv : CCAAdversary) (n q : ℕ)
    (hctBound : (prfEncryptThenMAC family hpoly hlen).CiphertextLengthLE n (ctBound n))
    (htagBound : ∀ km ∈ (ProbComp.eval
        (((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)).keyGen n)).support,
      ∀ c, c.length = 2 * n →
      ∀ tag ∈ (ProbComp.eval
        (((prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)).sign km c)).support,
        tag.length ≤ tagBound n)
    (hq : (adv n []).IsQueryBounded q) :
    let etm := prfEncryptThenMAC family hpoly hlen
    let mac := (prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)
    let cpaRed := etmToCPAAdversary mac (SymmetricCipher.ccaToCPAAdversary ctBound adv)
    let ciRed := SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => q) adv
    let forger := MACScheme.reindexForger (fun m => 2 * m)
      (etmToMACForger (prfCipher family hpoly hlen) mac tagBound ciRed)
    Game.advantage (ProbComp.eval (etm.ccaGame adv false n))
      (ProbComp.eval (etm.ccaGame adv true n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher cpaRed false) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher cpaRed false) n)) +
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cpaToPrfDistinguisher cpaRed true) n))
        (ProbComp.eval (prfIdealGame id id (cpaToPrfDistinguisher cpaRed true) n)) +
      2 * (q : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n +
      4 * (q : ℝ≥0) *
        (Game.advantage
          (ProbComp.eval (prfRealGame id family (macToPrfDistinguisher forger) (2 * n)))
          (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher forger) (2 * n))) +
          1 / (2 : ℝ≥0) ^ (2 * n)) := by
  dsimp only
  let M₀ := (prfMAC family hpoly).reindex (fun m => 2 * m) (by fun_prop)
  let forger₀ := etmToMACForger (prfCipher family hpoly hlen) M₀ tagBound
    (SymmetricCipher.ccaToCIHiddenBitAdversary ctBound (fun _ => q) adv)
  let forger := MACScheme.reindexForger (fun m => 2 * m) forger₀
  have hbase := advantage_ccaGame_encryptThenMAC_le (prfCipher family hpoly hlen) M₀
    (prfCipher_ciphertext_length family hpoly hlen) ctBound tagBound adv n q hctBound htagBound
    (SymmetricCipher.isDecryptionQueryBounded_of_isQueryBounded hq)
  have hcpa_q : (etmToCPAAdversary M₀ (SymmetricCipher.ccaToCPAAdversary ctBound adv) n
      []).IsQueryBounded q :=
    isQueryBounded_etmToCPAAdversary M₀ _ n []
      (SymmetricCipher.isQueryBounded_ccaToCPAAdversary ctBound adv n [] hq)
  have hcpa := advantage_cpaGame_prfCipher_le family hpoly hlen
    (etmToCPAAdversary M₀ (SymmetricCipher.ccaToCPAAdversary ctBound adv)) n q hcpa_q
  have hmac : Game.succProbability (ProbComp.eval (M₀.sufCmaGame forger₀ n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (macToPrfDistinguisher forger) (2 * n)))
        (ProbComp.eval (prfIdealGame id id (macToPrfDistinguisher forger) (2 * n))) +
      1 / (2 : ℝ≥0) ^ (2 * n) := by
    rw [MACScheme.sufCmaGame_reindex (prfMAC family hpoly) (by fun_prop)
      (strictMono_mul_left_of_pos two_pos)]
    exact succProbability_sufCmaGame_prfMAC_le hpoly hlen forger (2 * n)
  refine hbase.trans (NNReal.coe_le_coe.mp ?_)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one]
  exact add_le_add hcpa (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hmac) (by positivity))

/-! ### Conditional Algebraic Reduction Steps (`_of_reduction_le`) -/

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): transfers MAC
`Game.SuccWithin` across caller-supplied `(WithinMAC, WithinCI, mapRes)` preserving
`etmToMACForger E M tagBound` (a step toward [BonehShoup2023], Theorem 9.2). Instantiating
`WithinMAC` or `WithinCI` with unbounded-description computational classes (`IsOraclePPT`,
`Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) collapses computational security under
pointwise `SuccWithin`. -/
theorem intctxtWithin_encryptThenMAC_of_reduction_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ResMAC ResCI : Type*}
    {WithinMAC : ℕ → ResMAC → Forger → Prop}
    {WithinCI : ℕ → ResCI → CIAdversary → Prop}
    {ε_mac : ℕ → ResMAC → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufCmaGame adv n)) WithinMAC ε_mac)
    (mapRes : ℕ → ResCI → ResMAC)
    (hadm : ∀ n r adv, WithinCI n r adv →
      WithinMAC n (mapRes n r) (etmToMACForger E M tagBound adv)) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ciGame adv n))
      WithinCI (fun n r => ε_mac n (mapRes n r)) :=
  (Game.SuccWithin.of_reduction hmac (etmToMACForger E M tagBound) mapRes (fun _ _ => 1)
    (fun _ _ => 0) hadm fun n _ adv _ => by
      rw [succProbability_ciGame_encryptThenMAC_eq E M hctLen tagBound adv n (htagBound n),
        one_mul, add_zero]).mono fun _ _ => by simp

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): transfers
one-time MAC `Game.SuccWithin` across caller-supplied `(WithinMAC, WithinCI, mapRes)` preserving
`etmToOneTimeMACForger E M tagBound` (a step toward [BonehShoup2023], Theorem 9.2). Instantiating
`WithinMAC` or `WithinCI` with unbounded-description computational classes collapses computational
security under pointwise `SuccWithin`. -/
theorem oneTimeINTCTXTWithin_encryptThenMAC_of_reduction_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support, ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    {ResMAC ResCI : Type*}
    {WithinMAC : ℕ → ResMAC → Forger → Prop}
    {WithinCI : ℕ → ResCI → CIAdversary → Prop}
    {ε_mac : ℕ → ResMAC → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufOneTimeGame adv n))
      WithinMAC ε_mac)
    (mapRes : ℕ → ResCI → ResMAC)
    (hadm : ∀ n r adv, WithinCI n r adv →
      WithinMAC n (mapRes n r) (etmToOneTimeMACForger E M tagBound adv)) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ciOneTimeGame adv n))
      WithinCI (fun n r => ε_mac n (mapRes n r)) :=
  (Game.SuccWithin.of_reduction hmac (etmToOneTimeMACForger E M tagBound) mapRes (fun _ _ => 1)
    (fun _ _ => 0) hadm fun n _ adv _ => by
      rw [succProbability_ciOneTimeGame_encryptThenMAC_eq E M hctLen tagBound adv n (htagBound n),
        one_mul, add_zero]).mono fun _ _ => by simp

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): transfers `E`'s
CPA `Game.IndistinguishableWithin` bound across caller-supplied `(WithinSrc, WithinOut, mapRes)`
preserving `etmToCPAAdversary M` (a step toward [BonehShoup2023], Theorem 9.2). Instantiating
`WithinSrc` or `WithinOut` with unbounded-description computational classes collapses computational
security under pointwise `IndistinguishableWithin`. -/
theorem indcpaWithin_encryptThenMAC_of_reduction_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ResSrc ResTgt : Type*}
    {WithinSrc : ℕ → ResSrc → OracleDistinguisher → Prop}
    {WithinOut : ℕ → ResTgt → OracleDistinguisher → Prop}
    {ε_cpa : ℕ → ResSrc → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) WithinSrc ε_cpa)
    (mapRes : ℕ → ResTgt → ResSrc)
    (hadm : ∀ n r adv, WithinOut n r adv →
      WithinSrc n (mapRes n r) (etmToCPAAdversary M adv)) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv true n))
      WithinOut (fun n r => ε_cpa n (mapRes n r)) :=
  (Game.IndistinguishableWithin.of_reduction hcpa (etmToCPAAdversary M) mapRes (fun _ _ => 1)
    (fun _ _ => 0) hadm fun n _ adv _ => by
      rw [advantage_cpaGame_encryptThenMAC_eq E M hctLen adv n, one_mul, add_zero]).mono
    fun _ _ => by simp

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): transfers `E`'s
one-time CPA `Game.IndistinguishableWithin` bound across caller-supplied
`(WithinSrc, WithinOut, mapRes)` preserving `etmToOneTimeCPAAdversary M` (a step toward
[BonehShoup2023], Theorem 9.2). Instantiating `WithinSrc` or `WithinOut` with unbounded-description
computational classes collapses computational security under pointwise
`IndistinguishableWithin`. -/
theorem oneTimeINDCPAWithin_encryptThenMAC_of_reduction_le (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ResSrc ResTgt : Type*}
    {WithinSrc : ℕ → ResSrc → OracleDistinguisher → Prop}
    {WithinOut : ℕ → ResTgt → OracleDistinguisher → Prop}
    {ε_cpa : ℕ → ResSrc → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) WithinSrc ε_cpa)
    (mapRes : ℕ → ResTgt → ResSrc)
    (hadm : ∀ n r adv, WithinOut n r adv →
      WithinSrc n (mapRes n r) (etmToOneTimeCPAAdversary M adv)) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adv true n))
      WithinOut (fun n r => ε_cpa n (mapRes n r)) :=
  (Game.IndistinguishableWithin.of_reduction hcpa (etmToOneTimeCPAAdversary M) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hadm fun n _ adv _ => by
      rw [advantage_cpaOneTimeGame_encryptThenMAC_eq E M hctLen adv n, one_mul, add_zero]).mono
    fun _ _ => by simp

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`): wraps
`advantage_cpaGame_prfCipher_le` (a step toward [BonehShoup2023], Theorem 5.2) across
caller-supplied `(WithinPRF, WithinCPA, mapRes)` preserving `cpaToPrfDistinguisher`.
Instantiating `WithinPRF` or `WithinCPA` with unbounded-description computational classes
(`IsOraclePPT`, `Game.WithinOracleTime`, `Game.WithinTimeAndQueries`) or fixed-key `WithinQueries`
collapses computational PRF security under pointwise `IndistinguishableWithin`. -/
theorem indcpaWithin_prfCipher_of_reduction_le {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun pair => family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ResPRF ResCPA : Type*}
    {WithinPRF : ℕ → ResPRF → OracleDistinguisher → Prop}
    {WithinCPA : ℕ → ResCPA → OracleDistinguisher → Prop}
    {ε_prf : ℕ → ResPRF → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (prfRealGame id family adv n))
      (fun adv n => ProbComp.eval (prfIdealGame id id adv n)) WithinPRF ε_prf)
    (q : ℕ → ResCPA → ℕ)
    (hq : ∀ n r adv, WithinCPA n r adv → (adv n []).IsQueryBounded (q n r))
    (mapRes : ℕ → ResCPA → ResPRF)
    (hadm : ∀ n r adv (b : Bool), WithinCPA n r adv →
      WithinPRF n (mapRes n r) (cpaToPrfDistinguisher adv b)) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adv false n))
      (fun adv n => ProbComp.eval ((prfCipher family hpoly hlen).cpaGame adv true n)) WithinCPA
      (fun n r => 2 * ε_prf n (mapRes n r) + 2 * (q n r : ℝ≥0) ^ 2 / (2 : ℝ≥0) ^ n) := by
  intro n r adv hA
  have hle := advantage_cpaGame_prfCipher_le family hpoly hlen adv n (q n r) (hq n r adv hA)
  have h0 := hprf n (mapRes n r) _ (hadm n r adv false hA)
  have h1 := hprf n (mapRes n r) _ (hadm n r adv true hA)
  refine NNReal.coe_le_coe.mp ?_
  push_cast
  exact hle.trans (by
    linarith [NNReal.coe_le_coe.mpr h0, NNReal.coe_le_coe.mpr h1])

/-! ### Time-Unbounded Query-Bounded (`Game.WithinQueries`) Transfers -/

/-- Query-bounded ciphertext integrity transfer for `encryptThenMAC`: transfers a time-unbounded
`Game.WithinQueries` MAC bound `ε_mac n q` verbatim to `encryptThenMAC E M hctLen`. Because
`Game.WithinQueries` imposes no runtime bound, small-error premises hold for information-theoretic
or zero-query instantiations. -/
theorem intctxtQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ε_mac : ℕ → ℕ → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufCmaGame adv n))
      Game.WithinQueries ε_mac) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ciGame adv n))
      Game.WithinQueries ε_mac := by
  obtain ⟨tagBound, _, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  exact intctxtWithin_encryptThenMAC_of_reduction_le E M hctLen tagBound htagBound hmac
    (fun _ q => q) fun _ _ _ hq => isQueryBounded_etmToMACForger E M tagBound _ _ _ hq

/-- Query-bounded one-time ciphertext integrity transfer for `encryptThenMAC` over time-unbounded
`Game.WithinQueries` adversaries (small-error premises hold for information-theoretic or one-time
bounded instantiations). -/
theorem oneTimeINTCTXTQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ε_mac : ℕ → ℕ → ℝ≥0}
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufOneTimeGame adv n))
      Game.WithinQueries ε_mac) :
    Game.SuccWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ciOneTimeGame adv n))
      Game.WithinQueries ε_mac := by
  obtain ⟨tagBound, _, htagBound⟩ := M.exists_tag_length_bound_of_length_eq
  exact oneTimeINTCTXTWithin_encryptThenMAC_of_reduction_le E M hctLen tagBound htagBound hmac
    (fun _ q => q) fun _ _ _ hq => isQueryBounded_etmToOneTimeMACForger E M tagBound _ _ _ hq

/-- Query-bounded IND-CPA transfer for `encryptThenMAC` over time-unbounded `Game.WithinQueries`
adversaries (small-error premises hold for information-theoretic or zero-query instantiations). -/
theorem indcpaQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ε_cpa : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries ε_cpa) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaGame adv true n))
      Game.WithinQueries ε_cpa :=
  indcpaWithin_encryptThenMAC_of_reduction_le E M hctLen hcpa (fun _ q => q)
    fun _ _ _ hq => isQueryBounded_etmToCPAAdversary M _ _ _ hq

/-- Query-bounded one-time IND-CPA transfer for `encryptThenMAC` over time-unbounded
`Game.WithinQueries` adversaries (small-error premises hold for information-theoretic or one-time
bounded instantiations). -/
theorem oneTimeINDCPAQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ε_cpa : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) Game.WithinQueries ε_cpa) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).cpaOneTimeGame adv true n))
      Game.WithinQueries ε_cpa :=
  oneTimeINDCPAWithin_encryptThenMAC_of_reduction_le E M hctLen hcpa (fun _ q => q)
    fun _ _ _ hq => isQueryBounded_etmToOneTimeCPAAdversary M _ _ _ hq

/-- Query-bounded IND-CCA transfer for `encryptThenMAC` ([BonehShoup2023], Theorem 9.2 and
Theorem 9.1 eq. (9.3)) over time-unbounded `Game.WithinQueries` adversaries. The advantage is
at most `ε_cpa n q + 2 * q * ε_mac n q`. Summing over `ccaToCIAtIndexAdversary` avoids the
`dyadicSize` overhead of `ccaToCIHiddenBitAdversary`. -/
theorem indccaQueries_encryptThenMAC (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n))
    {ε_cpa ε_mac : ℕ → ℕ → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries ε_cpa)
    (hmac : Game.SuccWithin (fun adv n => ProbComp.eval (M.sufCmaGame adv n))
      Game.WithinQueries ε_mac) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((encryptThenMAC E M hctLen).ccaGame adv true n))
      Game.WithinQueries (fun n q => ε_cpa n q + 2 * (q : ℝ≥0) * ε_mac n q) :=
  cca_withinQueries_of_ae (encryptThenMAC E M hctLen)
    (indcpaQueries_encryptThenMAC E M hctLen hcpa)
    (intctxtQueries_encryptThenMAC E M hctLen hmac)

end Cslib.Crypto
