/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
public import CslibFrontier.Crypto.Computational.Signcryption.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security and sharpness witnesses for word-level Zheng signcryption

This module complements `CslibFrontier.Crypto.Computational.Signcryption.Security` with:

* **Normalized `ℝ≥0` concrete bounds (`signcryptConcreteError`):** finite-`n` word-level CDH
  (`advantage_signcryptROMGame_cdhWord_le_nnreal`) and DDH
  (`advantage_signcryptROMGame_ddh_le_nnreal`) advantage bounds for `signcryptROMGame` (using
  `PrimeOrderGroupFamily.succProbability_cdhGame_le_advantage_ddh_add_inv_order` for DDH).
* **Unconditional `0`-query and empty-message boundaries (`advantage_signcryptROMGame_zeroQuery`,
  `advantage_signcryptROMGame_msgLen_zero`):** `0`-query adversaries over any
  `PrimeOrderGroupFamily` and adversaries on `msgLen n = 0` both achieve exact advantage `0`.
* **Explicit oracle-machine time-and-query compilation
  (`advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn`):** compiles
  `(t₁, q₁, q₂)` stage bounds into concrete `(Q₁, Q₂)` query budgets without constructing a
  reduction runtime or finite-control bound.
* **Existential per-adversary finite-control unpackings (`WithinWordCDHControl`,
  `WithinDDHControl`):** intermediate steps toward `#4088`, `#5285`, and `#5293`
  (`exists_wordCDHControlBound_signcryptROMGame`, `exists_ddhControlBound_signcryptROMGame`)
  extracting a `setup`/`ε`-independent `ControlProfile` `B` from `A.IsPPT` via
  `exists_withinControlProfile_of_isPPTOn` and `setup`/`ε`-independent query schedules `(Q₁, Q₂)`
  per description envelope `Bdesc`, without an explicit oracle-machine overhead map from adversary
  resources to `B`.
* **Universal `1`-query and insider sharpness witnesses:**
  - `signcryptZeroKeyAdversary`: setup-independent `1`-query `IsPPT` zero-receiver-key attack
    reading `groupParameters` dynamically, achieving exact advantage
    `(ProbComp.eval (F.sampleExp n d) 0).toNNReal` on `PMF.pure d` and advantage at least
    `(∑' d, setup n d * (F.order d)⁻¹).toNNReal - 1 / 2 ^ n` for arbitrary `setup`, refuting
    `SigncryptROMOneTimeINDCPA` on every constant group setup whenever `msgLen` is computable in
    unary polynomial time and `1 ≤ msgLen n` frequently
    (`not_signcryptROMOneTimeINDCPA_constSetup`).
  - `signcryptInsiderROMGame`, `signcryptInsiderAdversary`: `1`-query `IsPPT` honest-key
    sender-exposure attack achieving advantage at least
    `1 - (∑' d, setup n d * (F.order d)⁻¹).toNNReal` for both `SDSS1` and `SDSS2` across all
    prime-order groups whenever `1 ≤ msgLen n` (`advantage_signcryptInsiderROMGame_ge`), refuting
    `SigncryptInsiderROMOneTimeINDCPA` whenever `msgLen` is computable in unary polynomial time and
    `1 ≤ msgLen n` frequently (`not_signcryptInsiderROMOneTimeINDCPA`).

## Main definitions

* `Cslib.Crypto.Signcryption.signcryptConcreteError`: normalized `ℝ≥0` concrete security error
  surface.
* `Cslib.Crypto.Signcryption.signcryptZeroKeyAdversary`: universal `1`-query zero-key outsider
  adversary.
* `Cslib.Crypto.Signcryption.WordSigncryptInsiderAdversary`,
  `Cslib.Crypto.Signcryption.WordSigncryptInsiderAdversary.IsPPT`,
  `Cslib.Crypto.Signcryption.signcryptInsiderROMGame`,
  `Cslib.Crypto.Signcryption.SigncryptInsiderROMOneTimeINDCPA`,
  `Cslib.Crypto.Signcryption.signcryptInsiderAdversary`: insider confidentiality experiment and
  `1`-query attack exposing sender key `xA`.

## Main results

* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_cdhWord_le_nnreal`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_ddh_le_nnreal`: `ℝ≥0` concrete bounds.
* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_zeroQuery`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_msgLen_zero`: `0`-query and `msgLen = 0`
  exact `0` advantage boundaries.
* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn`:
  explicit `(t, q)` compilation bound.
* `Cslib.Crypto.Signcryption.exists_wordCDHControlBound_signcryptROMGame`,
  `Cslib.Crypto.Signcryption.exists_ddhControlBound_signcryptROMGame`: existential per-adversary
  finite-control unpackings.
* `Cslib.Crypto.Signcryption.isPPT_signcryptZeroKeyAdversary`,
  `Cslib.Crypto.Signcryption.isQueryBounded_signcryptZeroKeyAdversary`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_zeroKey_eq`,
  `Cslib.Crypto.Signcryption.inv_order_sub_le_advantage_signcryptROMGame_zeroKey`,
  `Cslib.Crypto.Signcryption.not_signcryptROMOneTimeINDCPA_constSetup`: universal zero-key
  refutations.
* `Cslib.Crypto.Signcryption.isPPT_signcryptInsiderAdversary`,
  `Cslib.Crypto.Signcryption.isQueryBounded_signcryptInsiderAdversary`,
  `Cslib.Crypto.Signcryption.advantage_signcryptInsiderROMGame_ge`,
  `Cslib.Crypto.Signcryption.not_signcryptInsiderROMOneTimeINDCPA`: insider sender-key break.

## References

* Original extensions toward `#5293` and `#4088` building on Zheng (1997) `SDSS1`/`SDSS2` from
  `CslibFrontier.Crypto.Computational.Signcryption.Scheme`; these concrete bounds, finite-control
  unpackings, and sharpness/insider witnesses are not registered entries in `manual/sources.md` or
  `references.bib`.
-/

public section

namespace Cslib.Crypto.Signcryption

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Normalized `ℝ≥0` concrete error surface and pointwise reductions -/

section ConcreteBounds

/-- Normalized `ℝ≥0` concrete security error for one-time outsider ROM Zheng signcryption under
stage query budgets `(q₁, q₂)`, parameter `n`, expected inverse group order `invOrderAvg`, and
CDH success bound `εCDH` (`noncomputable` due to `ℝ≥0` division). -/
@[expose] noncomputable def signcryptConcreteError (q₁ q₂ n : ℕ) (invOrderAvg εCDH : ℝ≥0) :
    ℝ≥0 :=
  ((2 * (q₁ + q₂) : ℕ) : ℝ≥0) * εCDH +
    ((4 * (q₁ + q₂) + 10 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n + 10 * invOrderAvg

private theorem coe_signcryptConcreteError (q₁ q₂ n : ℕ) (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (εCDH : ℝ≥0) :
    (signcryptConcreteError q₁ q₂ n (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
        εCDH : ℝ≥0∞) =
      (2 * (q₁ + q₂ : ℕ) : ℝ≥0∞) * (εCDH : ℝ≥0∞) +
        ((4 * (q₁ + q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n +
        (10 : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
  have h2Ne : ((2 : ℝ≥0) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [signcryptConcreteError, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div h2Ne,
    ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_pow,
    ENNReal.coe_toNNReal (F.expected_inv_order_ne_top (setup n))]
  push_cast
  rfl

/-- Concrete `ℝ≥0` word-CDH bound for `signcryptROMGame` in terms of `signcryptConcreteError`. -/
theorem advantage_signcryptROMGame_cdhWord_le_nnreal (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n)) := by
  have hword := advantage_signcryptROMGame_cdhWord_le F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂
  rw [← Game.coe_succProbability_ennreal] at hword
  rw [← coe_signcryptConcreteError Q₁ Q₂ n F.toPrimeOrderGroupFamily setup] at hword
  exact ENNReal.coe_le_coe.mp hword

/-- Concrete `ℝ≥0` DDH-backed advantage bound for `signcryptROMGame`, combining
`advantage_signcryptROMGame_le` with `succProbability_cdhGame_le_advantage_ddh_add_inv_order`. -/
theorem advantage_signcryptROMGame_ddh_le_nnreal (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    let invAvg := (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
    let D := F.toPrimeOrderGroupFamily.cdhToDDHDistinguisher
      (signcryptToCDHAdversary F v msgLen A)
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n invAvg
        (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame setup D n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup D n) + invAvg) := by
  intro invAvg D
  have hconc :
      Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
          (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
        signcryptConcreteError Q₁ Q₂ n invAvg
          (Game.succProbability (F.toPrimeOrderGroupFamily.cdhGame setup
            (signcryptToCDHAdversary F v msgLen A) n)) := by
    have hcdh := advantage_signcryptROMGame_le F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂
    rw [← coe_signcryptConcreteError Q₁ Q₂ n F.toPrimeOrderGroupFamily setup] at hcdh
    exact ENNReal.coe_le_coe.mp hcdh
  have hddh := F.toPrimeOrderGroupFamily.succProbability_cdhGame_le_advantage_ddh_add_inv_order
    setup (signcryptToCDHAdversary F v msgLen A) n
  exact hconc.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hddh zero_le) le_rfl) le_rfl)

end ConcreteBounds

/-! ### 2. Unconditional `0`-query and empty-message boundaries -/

section ZeroQueryAndEmptyMsg

/-- **Unconditional `0`-query exact boundary:** any adversary over any `PrimeOrderGroupFamily`
that makes `0` random-oracle queries in both `choose` and `guess` achieves distinguishing
advantage `0` regardless of computational runtime. -/
theorem advantage_signcryptROMGame_zeroQuery (F : PrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F) (n : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded 0)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded 0) :
    Game.advantage (signcryptROMGame F v setup msgLen A false n)
        (signcryptROMGame F v setup msgLen A true n) = 0 := by
  have heq : signcryptROMGame F v setup msgLen A false n =
      signcryptROMGame F v setup msgLen A true n := by
    refine PMF.bind_congr_on_support _ _ _ fun d hd =>
      PMF.bind_congr_on_support _ _ _ fun kpA hkpA =>
      PMF.bind_congr_on_support _ _ _ fun kpB hkpB =>
      PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ hch => ?_
    obtain ⟨xA, _, hxA⟩ := by
      simpa [signcryptKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure] using hkpA
    obtain ⟨xB, _, hxB⟩ := by
      simpa [signcryptKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure] using hkpB
    subst hxA hxB
    dsimp only at hch ⊢
    rw [F.smul_encode, F.smul_encode] at hch ⊢
    have hcache : cache₁ = fun _ => none :=
      ProbOracleComp.snd_eq_of_mem_support_runWith_zero _ (hQ₁ d hd _ _) _ hch
    subst hcache
    by_cases hlen : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
    · simp only [hlen, and_self, ↓reduceIte]
      let yA := F.encode d ((xA : ZMod (F.order d)) • F.generator d)
      let yB := F.encode d ((xB : ZMod (F.order d)) • F.generator d)
      have hbody (mBit : List Bool) : ((ProbOracleComp.runWith
          (RandomOracle.answer (romDist F msgLen n d))
          (signcryptOracleProb F v msgLen n d yB xA mBit) (fun _ => none)).bind
          fun ⟨cStar, cache₂⟩ => (ProbOracleComp.runWith
            (RandomOracle.answer (romDist F msgLen n d))
            (A.guess ⟨n, ⟨d, yA, yB⟩, cStar, choice.state⟩) cache₂).map Prod.fst) =
          (ProbComp.eval (F.sampleExp n d)).bind fun k => (BitString.uniformList (msgLen n)).bind
            fun ctStar => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
              (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
                (A.guess ⟨n, ⟨d, yA, yB⟩, ⟨ctStar, r₀.val, signcryptScalar F v d k r₀.val xA⟩,
                  choice.state⟩) (fun _ => none)).map Prod.fst := by
        simp only [yA, yB, signcryptOracleProb, signcryptOracleWithNonce,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, RandomOracle.answer, romDist,
          BitString.eval_sampleList, pmf_norm, Prod.map_apply, id_eq]
        refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
        have hxor : PMF.map (fun pad => BitString.listXor (msgLen n) [mBit, pad])
            (BitString.uniformList (msgLen n)) = BitString.uniformList (msgLen n) := by
          simpa only [BitString.listXor_pair_comm (msgLen n) mBit] using
            BitString.uniformList_map_listXor (msgLen n) mBit
        conv_rhs => rw [← hxor, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun pad hpad => ?_
        have hne : ∀ hq, (SigncryptOp.kdf, F.smul (d, k,
            F.encode d ((xB : ZMod (F.order d)) • F.generator d))) ≠ (SigncryptOp.hash, hq) :=
          fun _ h => by cases h
        simp only [Function.update_of_ne (hne _).symm, pmf_norm, Prod.map_apply, id_eq]
        refine PMF.bind_congr_on_support _ _ _ fun r₀ _ => ?_
        simp only [List.take_of_length_le (BitString.length_of_mem_support_uniformList hpad).le,
          List.take_of_length_le (length_encNat_mono (ZMod.val_lt r₀).le),
          ofBits_encNat, Nat.mod_eq_of_lt (ZMod.val_lt r₀), signcryptWithCoinsDet]
        exact ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _
          (hQ₂ d hd _ _ _ _ _ _ choice (fun _ => none)
            (signcryptScalar_lt F v d k r₀.val xA) (ZMod.val_lt r₀)
            (BitString.length_listXor _ _) hch) _ _
      simpa only [Bool.false_eq_true, ↓reduceIte, PMF.map, Function.comp_def, PMF.bind_pure_comp,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using
        (hbody choice.leftMessage).trans (hbody choice.rightMessage).symm
    · simp only [hlen, ↓reduceIte]
  rw [heq, Game.advantage_self]

/-- **Degenerate `msgLen n = 0` boundary:** when the challenge length is `0`, `m₀ = [] = m₁` on
every accepted pair, so every adversary has exact distinguishing advantage `0`. -/
theorem advantage_signcryptROMGame_msgLen_zero (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ} (A : WordSigncryptAdversary F) {n : ℕ}
    (hm0 : msgLen n = 0) :
    Game.advantage (signcryptROMGame F v setup msgLen A false n)
        (signcryptROMGame F v setup msgLen A true n) = 0 := by
  have heq : signcryptROMGame F v setup msgLen A false n =
      signcryptROMGame F v setup msgLen A true n := by
    refine PMF.bind_congr_on_support _ _ _ fun d _ =>
      PMF.bind_congr_on_support _ _ _ fun kpA _ =>
      PMF.bind_congr_on_support _ _ _ fun kpB _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨choice, _⟩ _ => ?_
    dsimp only
    by_cases hlen : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
    · simp only [hlen, and_self, ↓reduceIte]
      rcases hlen with ⟨h0, h1⟩
      rw [hm0] at h0 h1
      simp [List.length_eq_zero_iff.mp h0, List.length_eq_zero_iff.mp h1]
    · simp only [hlen, ↓reduceIte]
  rw [heq, Game.advantage_self]

end ZeroQueryAndEmptyMsg

/-! ### 3. Explicit `(t, q)` compilation from `ComputesOracleInTimeAndQueriesOn` -/

section TimeAndQueryCompilation

/-- **Explicit `(t, q)` compilation onto `advantage_signcryptROMGame_cdhWord_le_nnreal`:** derives
valid stage query bounds `(Q₁, Q₂)` from `ComputesOracleInTimeAndQueriesOn` on `A.choose` and
query bound `q₂` on `A.guess`, avoiding manual support quantification over `choice` and `oracle`
(this does not produce a runtime or finite-control bound for `signcryptToWordCDHAdversary`). -/
theorem advantage_signcryptROMGame_le_of_computesOracleInTimeAndQueriesOn
    (F : DecodablePrimeOrderGroupFamily) (v : Variant) (setup : ℕ → PMF F.Desc)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    {n descLen elemLen ordLen : ℕ}
    (hbD : ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descLen)
    (hbE : ∀ d ∈ (setup n).support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemLen)
    (hbO : ∀ d ∈ (setup n).support, (encNat (F.order d)).length ≤ ordLen)
    {t₁ q₁ q₂ : ℕ → ℕ}
    (hChoose : ComputesOracleInTimeAndQueriesOn
      (encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) encSigncryptChoice
      (fun x => t₁ ((encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) x).length)
      (fun x => q₁ ((encProd encUnary (encSigncryptPublicKeys F.toPrimeOrderGroupFamily)) x).length)
      (fun x => A.choose x.1 x.2))
    (hGuess : ∀ p : SigncryptGuessInput F.toPrimeOrderGroupFamily,
      (A.guess p).IsQueryBounded (q₂ (encSigncryptGuessInput F.toPrimeOrderGroupFamily p).length)) :
    let L₁ := signcryptChooseInputLen n descLen elemLen
    let Q₁ := stepEnvelope q₁ L₁
    let stLen := stepEnvelope t₁ L₁
    let Q₂ := stepEnvelope q₂ (signcryptGuessInputLen n descLen elemLen ordLen (msgLen n) stLen)
    Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
      signcryptConcreteError Q₁ Q₂ n
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n)) := by
  intro L₁ Q₁ stLen Q₂
  refine advantage_signcryptROMGame_cdhWord_le_nnreal F v setup msgLen A n Q₁ Q₂ ?_ ?_
  · intro d hd yA yB
    exact (hChoose.2 (n, ⟨d, F.encode d yA, F.encode d yB⟩)).mono
      (le_stepEnvelope q₁ (length_encChooseInput_le (hbD d hd) (hbE d hd yA) (hbE d hd yB)))
  · intro d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct hsup
    have hout := hChoose.1.length_le (n, ⟨d, F.encode d yA, F.encode d yB⟩)
      oracle (fun _ => none) cache₁ hsup
    have hlen1 := length_encChooseInput_le (n := n) (hbD d hd) (hbE d hd yA) (hbE d hd yB)
    have hst : choice.state.length ≤ stLen :=
      length_state_le_of_encSigncryptChoice_le (hout.trans (le_stepEnvelope t₁ hlen1))
    have hlen2 := length_encGuessInput_le (n := n) (hbD d hd) (hbE d hd yA) (hbE d hd yB)
      (hbO d hd) hr.le hs.le hct.le hst
    exact (hGuess _).mono (le_stepEnvelope q₂ hlen2)

end TimeAndQueryCompilation

/-! ### 4. Existential per-adversary `ControlProfile` unpackings -/

section ControlProfileBounds

/-- **Existential per-adversary finite-control unpacking (word-CDH, intermediate step toward
`#4088`, `#5285`, `#5293`):** given `v`, unary poly-time `msgLen`, and uniform strict oracle-PPT
`A`, `A.IsPPT` unpacks into a `setup`/`εCDH`-independent polynomially bounded `ControlProfile` `B`
via `exists_withinControlProfile_of_isPPTOn`, and every polynomial description envelope `Bdesc`
admits `setup`/`εCDH`-independent polynomial query schedules `(Q₁, Q₂)` such that any
`Game.SuccWithin` bound `εCDH` under `WithinWordCDHControl` transfers to `signcryptROMGame` (no
explicit oracle-machine finite-control overhead map from adversary resources to `B` is constructed;
oracle-budget lifting is left to `#4088`/`#5285`). -/
theorem exists_wordCDHControlBound_signcryptROMGame
    {F : DecodablePrimeOrderGroupFamily} (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {Bdesc : ℕ → ℕ}, PolynomiallyBounded Bdesc →
        ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
          ∀ {setup : ℕ → PMF F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0},
            Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
              (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH →
            (∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ Bdesc n) →
            ∀ n, Game.advantage
                (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
                (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
              signcryptConcreteError (Q₁ n) (Q₂ n) n
                (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal (εCDH n B) := by
  obtain ⟨B, hBprof, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_signcryptToWordCDHAdversary F v hmsgLen hA)
  refine ⟨B, hBprof, fun {Bdesc} hBPoly => ?_⟩
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hq₁, hq₂⟩ :=
    exists_signcryptQueryBounds_of_isPPT F.toPrimeOrderGroupFamily hmsgLen.polynomiallyBounded
      hBPoly hA
  refine ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, fun hCDH hB n => ?_⟩
  have hconc := advantage_signcryptROMGame_cdhWord_le_nnreal F v _ msgLen A n (Q₁ n) (Q₂ n)
    (fun d hd => hq₁ n d (hB n d hd))
    (fun d hd yA yB s r ct o ch c₁ hs hr =>
      hq₂ n d (hB n d hd) yA yB s r ct o ch c₁ hs.le hr.le)
  have hcdh := hCDH n B (signcryptToWordCDHAdversary F v msgLen A) (hw n)
  exact hconc.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hcdh zero_le) le_rfl) le_rfl)

/-- **Existential per-adversary finite-control unpacking (DDH, intermediate step toward
`#4088`, `#5285`, `#5293`):** given `v`, unary poly-time `msgLen`, and uniform strict oracle-PPT
`A`, `A.IsPPT` unpacks into a `setup`/`εDDH`-independent polynomially bounded `ControlProfile` `B`
via `exists_withinControlProfile_of_isPPTOn`, and every polynomial description envelope `Bdesc`
admits `setup`/`εDDH`-independent polynomial query schedules `(Q₁, Q₂)` such that any
`Game.IndistinguishableWithin` bound `εDDH` under `WithinDDHControl` transfers to `signcryptROMGame`
(no explicit oracle-machine finite-control overhead map from adversary resources to `B` is
constructed; oracle-budget lifting is left to `#4088`/`#5285`). -/
theorem exists_ddhControlBound_signcryptROMGame
    {F : DecodablePrimeOrderGroupFamily} (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {Bdesc : ℕ → ℕ}, PolynomiallyBounded Bdesc →
        ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
          ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0},
            Game.IndistinguishableWithin (F.toPrimeOrderGroupFamily.ddhRealGame setup)
              (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
              (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH →
            (∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ Bdesc n) →
            ∀ n,
              let invAvg := (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
              Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
                  (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤
                signcryptConcreteError (Q₁ n) (Q₂ n) n invAvg (εDDH n B + invAvg) := by
  obtain ⟨B, hBprof, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (F.toPrimeOrderGroupFamily.isPPT_cdhToDDHDistinguisher
      (isPPT_signcryptToCDHAdversary F v hmsgLen hA))
  refine ⟨B, hBprof, fun {Bdesc} hBPoly => ?_⟩
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hq₁, hq₂⟩ :=
    exists_signcryptQueryBounds_of_isPPT F.toPrimeOrderGroupFamily hmsgLen.polynomiallyBounded
      hBPoly hA
  refine ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, fun {setup} {εDDH} hDDH hB n => ?_⟩
  have hconc := advantage_signcryptROMGame_ddh_le_nnreal F v setup msgLen A n (Q₁ n) (Q₂ n)
    (fun d hd => hq₁ n d (hB n d hd))
    (fun d hd yA yB s r ct o ch c₁ hs hr =>
      hq₂ n d (hB n d hd) yA yB s r ct o ch c₁ hs.le hr.le)
  have hddh := hDDH n B
    (F.toPrimeOrderGroupFamily.cdhToDDHDistinguisher (signcryptToCDHAdversary F v msgLen A))
    (hw n)
  exact hconc.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hddh le_rfl) zero_le) le_rfl) le_rfl)

end ControlProfileBounds

/-! ### 5. Shared unmasking infrastructure and universal / insider sharpness witnesses -/

section SharpnessWitnesses

private def zeroBits (m : ℕ) : List Bool :=
  List.replicate m false

private def oneBits (m : ℕ) : List Bool :=
  List.replicate m true

@[fun_prop] private theorem computableInPolyTime_zeroBits {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    ComputableInPolyTime (fun n => zeroBits (msgLen n)) encUnary encBits := by
  unfold zeroBits
  realize_ppt

@[fun_prop] private theorem computableInPolyTime_oneBits {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    ComputableInPolyTime (fun n => oneBits (msgLen n)) encUnary encBits := by
  unfold oneBits
  realize_ppt

private theorem decide_xor_xor_oneBits {m : ℕ} (hm : 1 ≤ m) (bit : Bool) (pad : List Bool) :
    let mBit := if bit then oneBits m else zeroBits m
    decide (BitString.listXor m [BitString.listXor m [mBit, pad], pad] = oneBits m) = bit := by
  intro mBit
  have hmBit : mBit.length = m := by cases bit <;> simp [mBit, zeroBits, oneBits]
  rw [BitString.listXor_pair_comm m _ pad, BitString.listXor_pair_comm m mBit pad,
    BitString.listXor_pair_self_left_of_length pad hmBit]
  cases bit
  · refine decide_eq_false fun h => ?_
    have h0 := congrArg List.head? h
    rcases m, hm with _ | m
    · omega
    · simp [mBit, zeroBits, oneBits, List.replicate_succ] at h0
  · simp [mBit]

private def signcryptDenZMod (v : Variant) {q : ℕ} (xA r : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => r + xA
  | .sdss2 => 1 + xA * r

open Classical in
private theorem prob_signcryptDen_eq_zero_le (v : Variant) {q : ℕ} [Fact q.Prime] (xA : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      PMF.pure (decide (signcryptDenZMod v xA r = 0))) true ≤ (q : ℝ≥0∞)⁻¹ := by
  simpa only [ZMod.card] using
    Probability.PMF.uniformOfFintype_bind_pure_apply_true_le (α := ZMod q)
      (E := fun r => decide (signcryptDenZMod v xA r = 0)) fun r₁ hr₁ r₂ hr₂ => by
        rw [Set.mem_ofPred_eq, decide_eq_true_eq] at hr₁ hr₂
        cases v
        · exact (eq_neg_iff_add_eq_zero.mpr hr₁).trans (eq_neg_iff_add_eq_zero.mpr hr₂).symm
        · by_cases hx : xA = 0
          · simp [signcryptDenZMod, hx] at hr₁
          · have hinv (r : ZMod q) (hr : 1 + xA * r = 0) : r = -xA⁻¹ := by
              have hm : xA * r = -1 := add_eq_zero_iff_eq_neg'.mp hr
              calc r = xA⁻¹ * (xA * r) := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
                _ = -xA⁻¹ := by rw [hm, mul_neg, mul_one]
            exact (hinv r₁ hr₁).trans (hinv r₂ hr₂).symm

private noncomputable def oneKdfGuess (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (guardKey : SigncryptGuessInput F → Bool × List Bool) (input : SigncryptGuessInput F) :
    FunctionOracleComp SigncryptOp Bool := do
  let m := msgLen input.secParam
  let mask ← List.take m <$> ProbOracleComp.query (.kdf, (guardKey input).2)
  let m' := BitString.listXor m [input.ciphertext.ct, mask]
  return (guardKey input).1 && decide (m' = oneBits m)

private theorem isQueryBounded_oneKdfGuess (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (guardKey : SigncryptGuessInput F → Bool × List Bool) (input : SigncryptGuessInput F) :
    (oneKdfGuess F msgLen guardKey input).IsQueryBounded 1 := by
  dsimp only [oneKdfGuess]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  exact .liftBind _ _ 0 fun _ => .pure _ 0

private theorem runWith_oneKdfGuess_of_match (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (dist : SigncryptOp × List Bool → PMF (List Bool))
    (guardKey : SigncryptGuessInput F → Bool × List Bool)
    (n : ℕ) (pks : SigncryptPublicKeys F) (rVal sVal : ℕ) (bit : Bool) (hm : 1 ≤ msgLen n)
    {pad : List Bool} (hpad : pad.length = msgLen n)
    (cache : RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool)
    (shared : List Bool)
    (hmatch : let mBit := if bit then oneBits (msgLen n) else zeroBits (msgLen n)
      guardKey ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], rVal, sVal⟩, []⟩ =
        (true, shared))
    (hcache : cache (.kdf, shared) = some pad) :
    let mBit := if bit then oneBits (msgLen n) else zeroBits (msgLen n)
    (ProbOracleComp.runWith (RandomOracle.answer dist)
      (oneKdfGuess F msgLen guardKey
        ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], rVal, sVal⟩, []⟩)
      cache).map Prod.fst = PMF.pure bit := by
  intro mBit
  have hgk : guardKey ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], rVal, sVal⟩, []⟩ =
      (true, shared) := hmatch
  simp only [oneKdfGuess, hgk, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, RandomOracle.answer, hcache,
    Bool.true_and, PMF.pure_bind, Function.comp_apply, Prod.map_apply, id_eq,
    List.take_of_length_le hpad.le, PMF.map]
  exact congrArg PMF.pure (decide_xor_xor_oneBits hm bit pad)

private theorem runWith_oneKdfGuess_of_false (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (dist : SigncryptOp × List Bool → PMF (List Bool))
    (guardKey : SigncryptGuessInput F → Bool × List Bool) (input : SigncryptGuessInput F)
    (cache : RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool)
    (hfalse : (guardKey input).1 = false) :
    (ProbOracleComp.runWith (RandomOracle.answer dist)
      (oneKdfGuess F msgLen guardKey input) cache).map Prod.fst = PMF.pure false := by
  simp only [oneKdfGuess, hfalse, Bool.false_and, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]

private theorem isOraclePPTOn_oneKdfGuess (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {α : Type} {enc : α ↪ List Bool} {toGuess : α → SigncryptGuessInput F}
    {ok : α → Bool} {key : α → List Bool}
    (htoGuess : ComputableInPolyTime toGuess enc (encSigncryptGuessInput F))
    (hok : ComputableInPolyTime ok enc encBool)
    (hkey : ComputableInPolyTime key enc encBits) :
    IsOraclePPTOn (Operation := SigncryptOp) enc encBool
      (fun a => oneKdfGuess F msgLen (fun _ => (ok a, key a)) (toGuess a)) := by
  have hlim : ComputableInPolyTime (fun a => msgLen (toGuess a).secParam) enc encUnary := by
    have hsec : ComputableInPolyTime (fun a => (toGuess a).secParam) enc encUnary := by
      fun_prop
    exact hmsgLen.comp hsec
  have hq : IsOraclePPTOn (Operation := SigncryptOp) enc encBits
      (fun a => List.take (msgLen (toGuess a).secParam) <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.kdf, key a)) :=
    IsOraclePPTOn.query_take SigncryptOp.kdf hkey hlim
  have hpost : ComputableInPolyTime (fun p : α × List Bool =>
      ok p.1 && decide (BitString.listXor (msgLen (toGuess p.1).secParam)
        [(toGuess p.1).ciphertext.ct, p.2] =
          oneBits (msgLen (toGuess p.1).secParam)))
      (encProd enc encBits) encBool := by
    realize_ppt
  exact (hq.map_with (f := fun a pad =>
    ok a && decide (BitString.listXor (msgLen (toGuess a).secParam)
      [(toGuess a).ciphertext.ct, pad] =
        oneBits (msgLen (toGuess a).secParam))) hpost).congr fun a _ _ _ => by
    simp [oneKdfGuess, bind_pure_comp]

private noncomputable def signcryptConstChooseEval (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (msgLen : ℕ → ℕ) (n : ℕ) (bit : Bool)
    (guessFn : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool)
    (xA xB k : ℕ) (pad : List Bool) (r₀ : ZMod (F.order d)) : Game :=
  let yAWord := F.encode d ((xA : ZMod (F.order d)) • F.generator d)
  let yBWord := F.encode d ((xB : ZMod (F.order d)) • F.generator d)
  let mBit := if bit then oneBits (msgLen n) else zeroBits (msgLen n)
  let shared := F.smul (d, k, yBWord)
  let cache₂ := Function.update
    (Function.update (fun _ => (none : Option (List Bool))) (.kdf, shared) (some pad))
    (.hash, encSigncryptHashQuery ⟨shared, mBit⟩) (some (encNat r₀.val))
  (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
    (guessFn ⟨n, ⟨d, yAWord, yBWord⟩,
      ⟨BitString.listXor (msgLen n) [mBit, pad], r₀.val,
        signcryptScalar F v d k r₀.val xA⟩, []⟩ xA) cache₂).map Prod.fst

private theorem eval_constChoose_signcryptOracleD (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (msgLen : ℕ → ℕ) (n : ℕ) (bit : Bool)
    (guessFn : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool) :
    ((ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpA =>
      (ProbComp.eval (signcryptKeyGenProb F n d)).bind fun kpB =>
        (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey
            (if bit then oneBits (msgLen n) else zeroBits (msgLen n)))
          (fun _ => none)).bind fun ⟨cStar, cache₂⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
            (guessFn ⟨n, ⟨d, kpA.publicKey, kpB.publicKey⟩, cStar, []⟩ kpA.secretKey)
            cache₂).map Prod.fst) =
      ((ProbComp.eval (F.sampleExp n d)).bind fun xA =>
        (ProbComp.eval (F.sampleExp n d)).bind fun xB =>
          (ProbComp.eval (F.sampleExp n d)).bind fun k =>
            (BitString.uniformList (msgLen n)).bind fun pad =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
                signcryptConstChooseEval F v d msgLen n bit guessFn xA xB k pad r₀) := by
  simp only [signcryptKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure, F.smul_encode,
    signcryptOracleProb, signcryptOracleWithNonce, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, RandomOracle.answer, romDist, BitString.eval_sampleList, pmf_norm,
    Prod.map_apply, id_eq]
  refine PMF.bind_congr_on_support _ _ _ fun xA _ =>
    PMF.bind_congr_on_support _ _ _ fun xB _ =>
    PMF.bind_congr_on_support _ _ _ fun k _ =>
    PMF.bind_congr_on_support _ _ _ fun pad hpad => ?_
  have hne : ∀ kq hq : List Bool, (SigncryptOp.kdf, kq) ≠ (SigncryptOp.hash, hq) :=
    fun _ _ h => by cases h
  simp only [Function.update_of_ne (hne _ _).symm, pmf_norm, Prod.map_apply, id_eq]
  refine PMF.bind_congr_on_support _ _ _ fun r₀ _ => ?_
  simp only [signcryptConstChooseEval, F.smul_encode,
    List.take_of_length_le (BitString.length_of_mem_support_uniformList hpad).le,
    List.take_of_length_le (length_encNat_mono (ZMod.val_lt r₀).le),
    ofBits_encNat, Nat.mod_eq_of_lt (ZMod.val_lt r₀), signcryptWithCoinsDet,
    PMF.map, Function.comp_def]

/-! #### 5a. Universal zero-key `1`-query attack -/

/-- Universal `1`-query outsider adversary reading `input.publicKeys.groupParameters` dynamically:
selects `(0^m, 1^m)`, queries `.kdf` at `F.encode d 0`, and recovers `mBit` whenever
`yB = F.encode d 0`. -/
noncomputable def signcryptZeroKeyAdversary (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ) :
    WordSigncryptAdversary F where
  choose n _ := pure ⟨zeroBits (msgLen n), oneBits (msgLen n), []⟩
  guess := oneKdfGuess F msgLen fun input =>
    let zeroWord := F.encode input.publicKeys.groupParameters 0
    (input.publicKeys.receiverPublicKey == zeroWord, zeroWord)

/-- `signcryptZeroKeyAdversary F msgLen` is uniform strict oracle PPT whenever `msgLen` is
computable in unary polynomial time. -/
theorem isPPT_signcryptZeroKeyAdversary (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    (signcryptZeroKeyAdversary F msgLen).IsPPT := by
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime (fun x : ℕ × SigncryptPublicKeys F =>
        (⟨zeroBits (msgLen x.1), oneBits (msgLen x.1), []⟩ : SigncryptChoice))
        (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice := by
      realize_ppt
    exact hch.isOraclePPTOn
  · have hok : ComputableInPolyTime (fun inp : SigncryptGuessInput F =>
        inp.publicKeys.receiverPublicKey == F.encode inp.publicKeys.groupParameters 0)
        (encSigncryptGuessInput F) encBool := by
      realize_ppt
    have hkey : ComputableInPolyTime (fun inp : SigncryptGuessInput F =>
        F.encode inp.publicKeys.groupParameters 0) (encSigncryptGuessInput F) encBits := by
      realize_ppt
    exact (isOraclePPTOn_oneKdfGuess F msgLen hmsgLen ComputableInPolyTime.id' hok hkey).congr
      fun inp _ _ _ => rfl

/-- `signcryptZeroKeyAdversary` makes `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_signcryptZeroKeyAdversary (F : PrimeOrderGroupFamily)
    (msgLen : ℕ → ℕ) (n : ℕ) (pks : SigncryptPublicKeys F) (inp : SigncryptGuessInput F) :
    ((signcryptZeroKeyAdversary F msgLen).choose n pks).IsQueryBounded 0 ∧
      ((signcryptZeroKeyAdversary F msgLen).guess inp).IsQueryBounded 1 := by
  dsimp only [signcryptZeroKeyAdversary]
  exact ⟨.pure _ 0, isQueryBounded_oneKdfGuess F msgLen _ inp⟩

private theorem eval_signcryptZeroKey_setupD (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) (bit : Bool) :
    signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptZeroKeyAdversary F msgLen) bit n =
      (ProbComp.eval (F.sampleExp n d)).bind fun xB =>
        if xB = 0 then PMF.pure bit else PMF.pure false := by
  have hlen0 : (zeroBits (msgLen n)).length = msgLen n := by simp [zeroBits]
  have hlen1 : (oneBits (msgLen n)).length = msgLen n := by simp [oneBits]
  have hev := eval_constChoose_signcryptOracleD F v d msgLen n bit
    (fun inp _ => (signcryptZeroKeyAdversary F msgLen).guess inp)
  simp only [signcryptZeroKeyAdversary, PMF.map, Function.comp_def] at hev
  simp only [signcryptROMGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    signcryptZeroKeyAdversary, ProbOracleComp.runWith_pure, hlen0, hlen1, and_self, ↓reduceIte]
  rw [hev]
  rw [← PMF.bind_const (ProbComp.eval (F.sampleExp n d))
    ((ProbComp.eval (F.sampleExp n d)).bind fun xB =>
      if xB = 0 then PMF.pure bit else PMF.pure false)]
  refine PMF.bind_congr_on_support _ _ _ fun xA _ =>
    PMF.bind_congr_on_support _ _ _ fun xB hxB => ?_
  by_cases hx0 : xB = 0
  · subst hx0
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun pad hpad =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun r₀ _ => ?_
    have hpadLen := BitString.length_of_mem_support_uniformList hpad
    have hne : ∀ hq, (SigncryptOp.kdf, F.encode d 0) ≠ (SigncryptOp.hash, hq) :=
      fun _ h => by cases h
    simpa only [↓reduceIte, signcryptConstChooseEval, Nat.cast_zero, zero_smul, F.smul_encode,
      smul_zero, PMF.map, Function.comp_def, PMF.bind_pure_comp] using
      runWith_oneKdfGuess_of_match F msgLen (romDist F msgLen n d) _ n
        ⟨d, F.encode d ((xA : ZMod (F.order d)) • F.generator d), F.encode d 0⟩
        r₀.val (signcryptScalar F v d k r₀.val xA) bit hm hpadLen _ (F.encode d 0)
        (by simp) (by rw [Function.update_of_ne (hne _), Function.update_self])
  · have hne0 : F.encode d ((xB : ZMod (F.order d)) • F.generator d) ≠ F.encode d 0 := fun h => by
      have henc : (xB : ZMod (F.order d)) • F.generator d =
          (0 : ZMod (F.order d)) • F.generator d := by
        simpa only [zero_smul] using F.encode_injective d h
      have hv := congrArg ZMod.val (F.smul_generator_injective d henc)
      rw [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hxB), ZMod.val_zero] at hv
      exact hx0 hv
    simp only [hx0, ↓reduceIte]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun pad _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun r₀ _ => ?_
    simpa only [signcryptConstChooseEval, PMF.map, Function.comp_def, PMF.bind_pure_comp] using
      runWith_oneKdfGuess_of_false F msgLen (romDist F msgLen n d) _ _ _
        (by simp [beq_eq_false_iff_ne.mpr hne0])

/-- Exact distinguishing advantage of `signcryptZeroKeyAdversary F msgLen` on
`setup n = PMF.pure d` whenever `1 ≤ msgLen n`: `(ProbComp.eval (F.sampleExp n d) 0).toNNReal`. -/
theorem advantage_signcryptROMGame_zeroKey_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    Game.advantage (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptZeroKeyAdversary F msgLen) false n)
      (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptZeroKeyAdversary F msgLen) true n) =
      (ProbComp.eval (F.sampleExp n d) 0).toNNReal := by
  rw [eval_signcryptZeroKey_setupD F v d hm false, eval_signcryptZeroKey_setupD F v d hm true]
  have hF : ((ProbComp.eval (F.sampleExp n d)).bind fun xB =>
      if xB = 0 then PMF.pure false else PMF.pure false) = PMF.pure false := by
    simp [PMF.bind_const]
  have hT : ((ProbComp.eval (F.sampleExp n d)).bind fun xB =>
      if xB = 0 then PMF.pure true else PMF.pure false) true =
      ProbComp.eval (F.sampleExp n d) 0 := by
    have hfun : (fun xB => if xB = 0 then PMF.pure true else PMF.pure false) =
        fun xB => PMF.pure (decide (xB = 0)) := by
      funext xB; by_cases hx : xB = 0 <;> simp [hx]
    rw [hfun, Probability.PMF.bind_pure_decide_eq_apply_true']
  rw [hF, Game.advantage_pure_false_left, Game.succProbability, hT]

/-- Explicit `(∑' d, setup n d * (F.order d)⁻¹).toNNReal - 1 / 2 ^ n` advantage lower bound for
`signcryptZeroKeyAdversary` across arbitrary `setup` whenever `1 ≤ msgLen n`. -/
theorem inv_order_sub_le_advantage_signcryptROMGame_zeroKey (F : PrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal - 1 / (2 : ℝ≥0) ^ n ≤
      Game.advantage (signcryptROMGame F v setup msgLen
          (signcryptZeroKeyAdversary F msgLen) false n)
        (signcryptROMGame F v setup msgLen
          (signcryptZeroKeyAdversary F msgLen) true n) := by
  have hfiber (bit : Bool) : signcryptROMGame F v setup msgLen
      (signcryptZeroKeyAdversary F msgLen) bit n = (setup n).bind fun d =>
      signcryptROMGame F v (fun _ => PMF.pure d) msgLen
        (signcryptZeroKeyAdversary F msgLen) bit n := by simp only [signcryptROMGame, PMF.pure_bind]
  have hF : signcryptROMGame F v setup msgLen (signcryptZeroKeyAdversary F msgLen) false n =
      PMF.pure false := by
    rw [hfiber false]
    exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun d _ => by
      simp [eval_signcryptZeroKey_setupD F v d hm false, PMF.bind_const]
  have hT_pt (d : F.Desc) : (F.order d : ℝ≥0∞)⁻¹ ≤
      ProbComp.eval (F.sampleExp n d) 0 + ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
    let g : Game := (ProbComp.eval (F.sampleExp n d)).bind fun x : ℕ =>
      PMF.pure (decide ((x : ZMod (F.order d)) = 0))
    let u : Game := (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
      PMF.pure (decide (x = 0))
    have hle := Game.succProbability_le_add_of_advantage_le
      (Game.advantage_comm (game1 := u) (game2 := g) ▸
        F.advantage_bind_sampleExp_le n d fun t : ZMod (F.order d) => PMF.pure (decide (t = 0)))
    have hg0 : g true = ProbComp.eval (F.sampleExp n d) 0 := by
      rw [PMF.bind_apply, tsum_eq_single 0]
      · simp
      · intro x hx
        by_cases hsup : x ∈ (ProbComp.eval (F.sampleExp n d)).support
        · have hne : (x : ZMod (F.order d)) ≠ 0 := fun hz =>
            hx (by simpa [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hsup)]
              using congrArg ZMod.val hz)
          simp only [hne, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero]
        · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hsup)]
    rw [show u.succProbability = (F.order d : ℝ≥0)⁻¹ by simp [u, Game.succProbability, ZMod.card],
      Game.succProbability, hg0] at hle
    have hcoe := ENNReal.coe_le_coe.mpr hle
    rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero), ENNReal.coe_natCast,
      ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hcoe
    exact hcoe
  have hsum :
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤
        (signcryptROMGame F v setup msgLen (signcryptZeroKeyAdversary F msgLen) true n) true +
          ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
    calc ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
        ≤ ∑' d, setup n d *
            (ProbComp.eval (F.sampleExp n d) 0 + ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)) :=
          tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (hT_pt d) zero_le
      _ = (∑' d, setup n d * ProbComp.eval (F.sampleExp n d) 0) +
            ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ = _ := by
          refine congrArg (· + _) (Eq.symm ?_)
          rw [hfiber true, PMF.bind_apply]
          refine tsum_congr fun d => congrArg (setup n d * ·) ?_
          rw [eval_signcryptZeroKey_setupD F v d hm true,
            show (fun xB => if xB = 0 then PMF.pure true else PMF.pure false) =
              fun xB => PMF.pure (decide (xB = 0)) from funext fun xB => by
                by_cases hx : xB = 0 <;> simp [hx],
            Probability.PMF.bind_pure_decide_eq_apply_true']
  have hnn := ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩) hsum
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) ENNReal.coe_ne_top, ENNReal.toNNReal_coe] at hnn
  rw [hF, Game.advantage_pure_false_left]
  exact tsub_le_iff_right.mpr hnn

/-- **Universal constant-setup refutation:** for every `F`, variant `v`, fixed group `d`, and
unary polynomial-time `msgLen` that is frequently `≥ 1`, `SigncryptROMOneTimeINDCPA` fails for
`setup n = PMF.pure d`. -/
theorem not_signcryptROMOneTimeINDCPA_constSetup (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hm : ∃ᶠ n in Filter.atTop, 1 ≤ msgLen n) :
    ¬ SigncryptROMOneTimeINDCPA F v (fun _ => PMF.pure d) msgLen := by
  intro hsec
  have hq0 : (1 / (2 * F.order d : ℝ≥0)) ≠ 0 := by
    have hpos : 0 < F.order d := (F.prime_order d).pos
    positivity
  have hpow : ∀ᶠ n in Filter.atTop,
      (1 / (2 : ℝ≥0) ^ n : ℝ≥0) ≤ 1 / ((2 : ℝ≥0) * F.order d) := by
    refine Filter.eventually_atTop.mpr ⟨2 * F.order d, fun n hn => ?_⟩
    have hge : 2 * F.order d ≤ 2 ^ n :=
      (Nat.lt_pow_self Nat.one_lt_two).le.trans (Nat.pow_le_pow_right (by omega) hn)
    have hpos : (0 : ℝ≥0) < 2 * F.order d := by
      have := (F.prime_order d).pos
      positivity
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hge)
  have hfreq : ∃ᶠ n in Filter.atTop, (1 / (2 * F.order d : ℝ≥0)) ≤
      Game.advantage (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
          (signcryptZeroKeyAdversary F msgLen) false n)
        (signcryptROMGame F v (fun _ => PMF.pure d) msgLen
          (signcryptZeroKeyAdversary F msgLen) true n) := by
    refine (hm.and_eventually hpow).mono fun n ⟨hmn, hnPow⟩ => ?_
    have hadv := inv_order_sub_le_advantage_signcryptROMGame_zeroKey F v
      (fun _ => PMF.pure d) hmn
    simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at hadv
    have hfloor : (1 / (2 * F.order d : ℝ≥0)) ≤ (F.order d : ℝ≥0)⁻¹ - 1 / (2 : ℝ≥0) ^ n := by
      have hpos : (0 : ℝ≥0) < F.order d := by exact_mod_cast (F.prime_order d).pos
      exact le_tsub_of_add_le_right ((add_le_add_right hnPow _).trans (by
        have heq : (1 / ((2 : ℝ≥0) * F.order d)) + (1 / ((2 : ℝ≥0) * F.order d)) =
            (F.order d : ℝ≥0)⁻¹ := by
          field_simp [hpos.ne']
          ring
        exact heq.le))
    exact hfloor.trans hadv
  exact not_negligible_of_frequently_ge hq0 hfreq
    (hsec (signcryptZeroKeyAdversary F msgLen) (isPPT_signcryptZeroKeyAdversary F hmsgLen))

/-! #### 5b. Insider `xA`-exposure `1`-query attack (arbitrary group families) -/

/-- Two-stage word-level ROM adversary for insider one-time signcryption confidentiality (also
receiving the sender's secret scalar `kpA.secretKey`). -/
structure WordSigncryptInsiderAdversary (F : PrimeOrderGroupFamily) where
  /-- Choose two equal-length challenge messages `(m₀, m₁)` and state given `(n, pks, xA)`. -/
  choose : ℕ → SigncryptPublicKeys F → ℕ → FunctionOracleComp SigncryptOp SigncryptChoice
  /-- Distinguish `m₀` from `m₁` given `(n, pks, c*, st)` and sender key `xA`. -/
  guess : SigncryptGuessInput F → ℕ → FunctionOracleComp SigncryptOp Bool

/-- Both stages of `WordSigncryptInsiderAdversary` are uniform strict oracle PPT. -/
@[expose] def WordSigncryptInsiderAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : WordSigncryptInsiderAdversary F) : Prop :=
  IsOraclePPTOn (encProd encUnary (encProd (encSigncryptPublicKeys F) encNat)) encSigncryptChoice
    (fun ⟨n, pks, xA⟩ => A.choose n pks xA) ∧
  IsOraclePPTOn (encProd (encSigncryptGuessInput F) encNat) encBool
    (fun ⟨inp, xA⟩ => A.guess inp xA)

/-- Insider one-time ROM IND-CPA experiment for Zheng signcryption exposing `kpA.secretKey` to the
adversary alongside honest sender/receiver public keys and a single challenge ciphertext (weaker
than malicious-sender-key insider security, with no signcryption or unsigncryption oracles). -/
@[expose] noncomputable def signcryptInsiderROMGame (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) (A : WordSigncryptInsiderAdversary F)
    (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let kpA ← ProbComp.eval (signcryptKeyGenProb F n d)
    let kpB ← ProbComp.eval (signcryptKeyGenProb F n d)
    let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
    let dist := romDist F msgLen n d
    let (choice, cache₁) ← ProbOracleComp.runWith (RandomOracle.answer dist)
      (A.choose n pks kpA.secretKey) (fun _ => none)
    if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
      let mBit := if bit then choice.rightMessage else choice.leftMessage
      let (cStar, cache₂) ← ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) cache₁
      let (guessBit, _) ← ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, cStar, choice.state⟩ kpA.secretKey) cache₂
      return guessBit
    else
      PMF.pure false

/-- Insider one-time ROM IND-CPA security for Zheng signcryption (honest-key sender, single
challenge, no signcryption/unsigncryption oracles; false for both `SDSS1` and `SDSS2` whenever
`msgLen` is computable in unary polynomial time and frequently `≥ 1`). -/
@[expose] def SigncryptInsiderROMOneTimeINDCPA (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) : Prop :=
  ∀ A : WordSigncryptInsiderAdversary F, A.IsPPT →
    Negligible fun n =>
      Game.advantage (signcryptInsiderROMGame F v setup msgLen A false n)
        (signcryptInsiderROMGame F v setup msgLen A true n)

/-- Explicit `(0, 1)`-query insider adversary recovering `k = s * signcryptDen mod q` from `xA`,
guarding on `signcryptDen ≠ 0`, and querying `.kdf` at `k • yB` to decrypt `ct*`. -/
noncomputable def signcryptInsiderAdversary (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) : WordSigncryptInsiderAdversary F where
  choose n _ _ := pure ⟨zeroBits (msgLen n), oneBits (msgLen n), []⟩
  guess inp xA := oneKdfGuess F msgLen (fun i =>
    let d := i.publicKeys.groupParameters
    let den := signcryptDen F v d i.ciphertext.r xA
    (den != 0, F.smul (d, (i.ciphertext.s * den) % F.order d, i.publicKeys.receiverPublicKey)))
    inp

/-- `signcryptInsiderAdversary` is uniform strict oracle PPT whenever `msgLen` is computable in
unary polynomial time. -/
theorem isPPT_signcryptInsiderAdversary (F : PrimeOrderGroupFamily) (v : Variant) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    (signcryptInsiderAdversary F v msgLen).IsPPT := by
  refine ⟨?_, ?_⟩
  · have hch : ComputableInPolyTime (fun x : ℕ × SigncryptPublicKeys F × ℕ =>
        (⟨zeroBits (msgLen x.1), oneBits (msgLen x.1), []⟩ : SigncryptChoice))
        (encProd encUnary (encProd (encSigncryptPublicKeys F) encNat)) encSigncryptChoice := by
      realize_ppt
    exact hch.isOraclePPTOn
  · have hok : ComputableInPolyTime (fun p : SigncryptGuessInput F × ℕ =>
        signcryptDen F v p.1.publicKeys.groupParameters p.1.ciphertext.r p.2 != 0)
        (encProd (encSigncryptGuessInput F) encNat) encBool := by
      realize_ppt
    have hkey : ComputableInPolyTime (fun p : SigncryptGuessInput F × ℕ =>
        let d := p.1.publicKeys.groupParameters
        let den := signcryptDen F v d p.1.ciphertext.r p.2
        F.smul (d, (p.1.ciphertext.s * den) % F.order d, p.1.publicKeys.receiverPublicKey))
        (encProd (encSigncryptGuessInput F) encNat) encBits := by
      realize_ppt
    exact (isOraclePPTOn_oneKdfGuess F msgLen hmsgLen (ComputableInPolyTime.fst _ _) hok hkey).congr
      fun p _ _ _ => by simp [signcryptInsiderAdversary, oneKdfGuess]

/-- `signcryptInsiderAdversary` makes `0` queries in `choose` and `1` query in `guess`. -/
theorem isQueryBounded_signcryptInsiderAdversary (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (pks : SigncryptPublicKeys F) (inp : SigncryptGuessInput F)
    (xA : ℕ) :
    ((signcryptInsiderAdversary F v msgLen).choose n pks xA).IsQueryBounded 0 ∧
      ((signcryptInsiderAdversary F v msgLen).guess inp xA).IsQueryBounded 1 := by
  dsimp only [signcryptInsiderAdversary]
  exact ⟨.pure _ 0, isQueryBounded_oneKdfGuess F msgLen _ inp⟩

private theorem signcryptDen_ne_zero_iff (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (xA : ℕ) (r₀ : ZMod (F.order d)) :
    signcryptDen F v d r₀.val xA ≠ 0 ↔ signcryptDenZMod v (xA : ZMod (F.order d)) r₀ ≠ 0 := by
  have hcast : ((signcryptDen F v d r₀.val xA : ℕ) : ZMod (F.order d)) =
      signcryptDenZMod v (xA : ZMod (F.order d)) r₀ := by
    rw [natCast_signcryptDen, ZMod.natCast_zmod_val]
    cases v <;> rfl
  have hval : ZMod.val (signcryptDenZMod v (xA : ZMod (F.order d)) r₀) =
      signcryptDen F v d r₀.val xA := by
    rw [← hcast, ZMod.val_natCast_of_lt (signcryptDen_lt F v d r₀.val xA)]
  constructor <;> intro h h0 <;> apply h
  · rw [← hval, h0, ZMod.val_zero]
  · exact ZMod.val_injective (F.order d) (hval.trans (h0.trans ZMod.val_zero.symm))

private theorem insider_run_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) (bit : Bool) (xA xB k : ℕ)
    (r₀ : ZMod (F.order d)) (pad : List Bool) (hpad : pad.length = msgLen n)
    (hrun : bit = false ∨ signcryptDenZMod v (xA : ZMod (F.order d)) r₀ ≠ 0) :
    signcryptConstChooseEval F v d msgLen n bit (signcryptInsiderAdversary F v msgLen).guess
      xA xB k pad r₀ = PMF.pure bit := by
  by_cases hden : signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0
  · rcases hrun with rfl | hne
    · have hden0 : signcryptDen F v d r₀.val xA = 0 :=
        not_not.mp ((signcryptDen_ne_zero_iff F v d xA r₀).not.mpr (not_not.mpr hden))
      simpa only [signcryptConstChooseEval, signcryptInsiderAdversary, PMF.map,
        Function.comp_def, PMF.bind_pure_comp] using
        runWith_oneKdfGuess_of_false F msgLen (romDist F msgLen n d) _ _ _ (by simp [hden0])
    · exact absurd hden hne
  · dsimp only [signcryptConstChooseEval, signcryptInsiderAdversary]
    have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    let yAWord := F.encode d ((xA : ZMod (F.order d)) • F.generator d)
    let yBWord := F.encode d ((xB : ZMod (F.order d)) • F.generator d)
    let mBit := if bit then oneBits (msgLen n) else zeroBits (msgLen n)
    let shared := F.smul (d, k, yBWord)
    let cache₂ := Function.update
      (Function.update (fun _ => (none : Option (List Bool))) (SigncryptOp.kdf, shared) (some pad))
      (SigncryptOp.hash, encSigncryptHashQuery ⟨shared, mBit⟩) (some (encNat r₀.val))
    have hne : (SigncryptOp.kdf, shared) ≠
        (SigncryptOp.hash, encSigncryptHashQuery ⟨shared, mBit⟩) := fun h => by cases h
    have hdenNat : signcryptDen F v d r₀.val xA ≠ 0 :=
      (signcryptDen_ne_zero_iff F v d xA r₀).mpr hden
    have hkey :
        F.smul (d, (signcryptScalar F v d k r₀.val xA * signcryptDen F v d r₀.val xA) %
          F.order d, yBWord) = shared := by
      dsimp only [yBWord, shared]
      rw [F.smul_encode, F.smul_encode]
      refine congrArg (F.encode d) (congrArg (· • _) ?_)
      rw [ZMod.natCast_mod, Nat.cast_mul, signcryptScalar_cast_eq, natCast_signcryptDen,
        ZMod.natCast_zmod_val]
      cases v <;>
        · dsimp only [signcryptDenZMod] at hden
          simp [mul_assoc, inv_mul_cancel₀ hden]
    exact runWith_oneKdfGuess_of_match F msgLen (romDist F msgLen n d) _ n ⟨d, yAWord, yBWord⟩
      r₀.val (signcryptScalar F v d k r₀.val xA) bit hm hpad cache₂ shared
      (Prod.ext (bne_iff_ne.mpr hdenNat) hkey)
      (by dsimp only [cache₂]; rw [Function.update_of_ne hne, Function.update_self])

open Classical in
/-- **Insider sender-key-exposure advantage lower bound:** for every `F`, variant `v`, setup
`setup`, and `n` with `1 ≤ msgLen n`, `signcryptInsiderAdversary` breaks `signcryptInsiderROMGame`
with advantage at least `1 - (∑' d, setup n d * (F.order d)⁻¹).toNNReal`. -/
theorem advantage_signcryptInsiderROMGame_ge (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ} {n : ℕ} (hm : 1 ≤ msgLen n) :
    1 - (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      Game.advantage (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) false n)
        (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) true n) := by
  have hF : signcryptInsiderROMGame F v setup msgLen
      (signcryptInsiderAdversary F v msgLen) false n = PMF.pure false := by
    simp only [signcryptInsiderROMGame, signcryptInsiderAdversary, zeroBits, oneBits,
      List.length_replicate, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ProbOracleComp.runWith_pure, PMF.pure_bind, and_self, Bool.false_eq_true, ↓reduceIte]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
    have hev := eval_constChoose_signcryptOracleD F v d msgLen n false
      (signcryptInsiderAdversary F v msgLen).guess
    simp only [signcryptInsiderAdversary, zeroBits, Bool.false_eq_true, ↓reduceIte, PMF.map,
      Function.comp_def] at hev
    rw [hev]
    iterate 5 refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    exact insider_run_eq F v d hm false _ _ _ _ _
      (BitString.length_of_mem_support_uniformList (by assumption)) (Or.inl rfl)
  have hstep {α : Type} (p : PMF α) (f : α → Game) (b : Game)
      (h : ∀ a ∈ p.support, (PMF.pure true : Game) true ≤ (f a) true + b true) :
      (PMF.pure true : Game) true ≤ (p.bind f) true + b true := by
    rw [← PMF.bind_const p (PMF.pure true), ← PMF.bind_const p b]
    exact Probability.PMF.bind_apply_le_add_on_support p true h
  have hT : (1 : ℝ≥0∞) ≤
      (signcryptInsiderROMGame F v setup msgLen (signcryptInsiderAdversary F v msgLen) true n)
        true + ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
    simp only [signcryptInsiderROMGame, signcryptInsiderAdversary, zeroBits, oneBits,
      List.length_replicate, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ProbOracleComp.runWith_pure, PMF.pure_bind, and_self, ↓reduceIte]
    rw [PMF.bind_apply, ← tsum_add, ← show ∑' d, setup n d * 1 = 1 by simp [PMF.tsum_coe]]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    have hev := eval_constChoose_signcryptOracleD F v d msgLen n true
      (signcryptInsiderAdversary F v msgLen).guess
    simp only [signcryptInsiderAdversary, oneBits, ↓reduceIte, PMF.map, Function.comp_def]
      at hev
    rw [hev, show (1 : ℝ≥0∞) = (((ProbComp.eval (F.sampleExp n d)).bind fun _ =>
      PMF.pure true) : Game) true by simp [PMF.bind_const]]
    refine (Probability.PMF.bind_apply_le_add_on_support (ProbComp.eval (F.sampleExp n d))
      true fun xA _ => by
        refine hstep _ _ ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
          PMF.pure (decide (signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0)))
          fun xB _ => hstep _ _ _ fun k _ => hstep _ _ _ fun pad hp => ?_
        rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d))) (PMF.pure true)]
        refine Probability.PMF.bind_apply_le_add_on_support _ true fun r₀ _ => ?_
        by_cases hdz : signcryptDenZMod v (xA : ZMod (F.order d)) r₀ = 0
        · simp [hdz]
        · have hr := insider_run_eq F v d hm true xA xB k r₀ pad
            (BitString.length_of_mem_support_uniformList hp) (Or.inr hdz)
          simp only [signcryptInsiderAdversary] at hr
          simp [hr]).trans
      (add_le_add le_rfl (Probability.PMF.bind_apply_le_on_support _ fun _ _ =>
        prob_signcryptDen_eq_zero_le v _))
  have hnn := ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr
    ⟨PMF.apply_ne_top _ _, F.expected_inv_order_ne_top (setup n)⟩) hT
  rw [ENNReal.toNNReal_one, ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
    (F.expected_inv_order_ne_top (setup n))] at hnn
  rw [hF, Game.advantage_pure_false_left]
  exact tsub_le_iff_right.mpr hnn

/-- **Insider confidentiality failure (`SDSS1` and `SDSS2`):** exposing sender key `xA` violates
`SigncryptInsiderROMOneTimeINDCPA` on every prime-order group family and setup whenever `msgLen` is
computable in unary polynomial time and frequently `≥ 1` (since `F.order d ≥ 2`, giving advantage
at least `1 / 2` unconditionally). -/
theorem not_signcryptInsiderROMOneTimeINDCPA (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hm : ∃ᶠ n in Filter.atTop, 1 ≤ msgLen n) :
    ¬ SigncryptInsiderROMOneTimeINDCPA F v setup msgLen := by
  intro hsec
  have hfreq : ∃ᶠ n in Filter.atTop, (1 / 2 : ℝ≥0) ≤
      Game.advantage (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) false n)
        (signcryptInsiderROMGame F v setup msgLen
          (signcryptInsiderAdversary F v msgLen) true n) := by
    refine hm.mono fun n hmn => ?_
    have hhalf : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 1 / 2 := by
      have hle' : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
        Probability.PMF.tsum_mul_le_of_support (setup n) fun d _ =>
          ENNReal.inv_le_inv.mpr (by exact_mod_cast (F.prime_order d).two_le)
      have hle : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
        hle'.trans_eq (by rw [← ENNReal.coe_ofNat, ← ENNReal.coe_inv two_ne_zero, one_div])
      exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.toNNReal_coe (1 / 2))
    have hfloor : (1 / 2 : ℝ≥0) ≤
        1 - (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal :=
      le_tsub_of_add_le_right
        ((add_le_add_right hhalf (1 / 2)).trans (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 ≤ 1))
    exact hfloor.trans (advantage_signcryptInsiderROMGame_ge F v setup hmn)
  exact not_negligible_of_frequently_ge (by positivity) hfreq
    (hsec (signcryptInsiderAdversary F v msgLen) (isPPT_signcryptInsiderAdversary F v hmsgLen))

end SharpnessWitnesses

end Cslib.Crypto.Signcryption
