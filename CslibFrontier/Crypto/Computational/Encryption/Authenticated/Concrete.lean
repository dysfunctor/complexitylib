/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.ConstForgeExtension
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Malleability
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Crypto.Computational.FlipHeadBit
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Probability.HashFamily.UniformOffset
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Authenticated Encryption Bounds and Linear Dependence on Decryption Queries

Provides query-bounded (`AEWithinQueries` and `Game.WithinQueries`) transfers, a one-time
AE example showing linear dependence on decryption queries, and concrete malleability and
missing-integrity separations complementing
`CslibFrontier/Crypto/Computational/Encryption/Authenticated/`:

* **Query-bounded concrete transfers (`AEWithinQueries` / `Game.WithinQueries`):** reuses
  `Cslib.Crypto.AEWithinQueries` (`Authenticated.Reductions`) and
  `SymmetricCipher.advantage_ccaGame_le_sum` / `SymmetricCipher.advantage_ccaOneTimeGame_le_sum`
  (`Authenticated.AEImpliesCCA`) to derive the upper bound `εCPA n r.1 + 2 * r.2 * εCI n r.1`
  (`cca_indistinguishableWithin_queries_of_ae`, `cca_withinQueries_of_ae`,
  `ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE`, avoiding `dyadicSize` overhead).
  Because `AEWithinQueries` and `Game.WithinQueries` charge `0` for private samples and impose
  no runtime or description-size bounds, `cca_indistinguishableWithin_queries_of_ae` is expected
  to be non-vacuous only below a key-length barrier `r.1 < K n + 2` (for `n ≥ 1` and
  `r.1 ≥ K n + 2`, exhaustive key search over keys of length at most `K n` from `keyGen_ppt`
  would break `εCPA` without runtime bounds; not formalized here); uniform strict-PPT
  computational `AE ⇒ INDCCA` and `1AE ⇒ 1CCA` live in `Authenticated.AEImpliesCCA`.
* **Non-vacuous `1AE ⇒ 1CCA` witness and `Qd`-scaling sharpness (`otpLinearHashCipher`):**
  one-time pad encryption authenticated with a strongly universal linear-hash affine tag
  (`A * c ⊕ B`) has **exact `0`** one-time CPA advantage (`otpLinearHashCipher_oneTimeCPA_zero`)
  and `≤ 2 ^ (-tagLen n)` one-time ciphertext integrity (`otpLinearHashCipher_oneTimeCI_le`)
  against unbounded adversaries. The resulting `1CCA` bound is below one whenever
  `2 * qd < 2 ^ tagLen n`. If `2 ^ (-tagLen n)` is negligible, the cipher satisfies asymptotic
  `OneTimeAuthenticatedEncryption` and hence `OneTimeINDCCA`. Multi-query `INDCPA` fails for every
  tag length. An original/folklore `(1, qd)`-query attack (`tagGuessCCAAdv`, query-bounded only
  with no `IsOraclePPT` certificate since `BitString.enumList (tagLen n)` builds all
  `2 ^ tagLen n` tags) achieves exact advantage `qd / 2 ^ tagLen n` for `1 ≤ n` and
  `qd ≤ 2 ^ tagLen n`. This matches the upper bound up to a factor of two.
* **Malleability and missing-integrity separations:** `AEWithinQueries n (1, 1)` certification for
  `maulCCAAdversary`, exact `= 1` CCA refutations via `Game.IndistinguishableWithin.not_of_lt`,
  `OneTimeINDCPA ∧ ¬ OneTimeINDCCA` on the zero-tag case `otpLinearHashCipher (fun _ => 0) _`,
  and conditional `AEWithinQueries`-preserving concrete `constForgeExtension` CCA lifts plus an
  unconditional `< 1` `1CCA` vs `0`-query `1CI` separation (`INDCCA ⇏ 1CI` only up to the
  `constForgeExtension` premise and `0`-query `1CI` refutation).

## Main definitions

* `Cslib.Crypto.otpLinearHashCipher`: one-time pad with affine linear-hash MAC (`1AE ⇒ 1CCA`
  non-vacuity and linear-`Qd` sharpness witness, and zero-tag `1CPA ∧ ¬ 1CCA` witness).
* `Cslib.Crypto.tagGuessCCAAdv`: original/folklore `(1, qd)`-query decryption-tag guessing
  distinguisher against `otpLinearHashCipher` (query-bounded only, no `IsOraclePPT` certificate).

## Main results

* `Cslib.Crypto.cca_indistinguishableWithin_queries_of_ae`,
  `Cslib.Crypto.cca_withinQueries_of_ae`,
  `Cslib.Crypto.ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE`: concrete upper bounds
  `εCPA n r.1 + 2 * r.2 * εCI n r.1` for separate query budgets, also specialized to a total budget.
* `Cslib.Crypto.otpLinearHashCipher_oneTimeCPA_zero`,
  `Cslib.Crypto.otpLinearHashCipher_oneTimeINDCPA`,
  `Cslib.Crypto.otpLinearHashCipher_oneTimeCI_le`,
  `Cslib.Crypto.otpLinearHashCipher_ccaOneTime_indistinguishableWithin_queries`,
  `Cslib.Crypto.oneTimeAuthenticatedEncryption_otpLinearHashCipher`,
  `Cslib.Crypto.not_indcpa_otpLinearHashCipher`,
  `Cslib.Crypto.aeWithinQueries_tagGuessCCAAdv`,
  `Cslib.Crypto.advantage_ccaOneTimeGame_otpLinearHashCipher_tagGuess`: non-vacuous `1AE` witness
  and linear-`Qd` sharpness lower bound.
* `Cslib.Crypto.aeWithinQueries_maulCCAAdversary`,
  `Cslib.Crypto.advantage_ccaOneTimeGame_maulCCAAdversary_eq_one`,
  `Cslib.Crypto.not_ccaOneTime_indistinguishableWithin_of_maul`,
  `Cslib.Crypto.otpLinearHashCipher_zero_bitFlip_maul`,
  `Cslib.Crypto.not_oneTimeINDCCA_otpLinearHashCipher_zero`,
  `Cslib.Crypto.aeWithinQueries_simConstForgeCCA`,
  `Cslib.Crypto.constForgeExtension_cca_indistinguishableWithin_queries`,
  `Cslib.Crypto.constForgeExtension_ccaOneTime_indistinguishableWithin_queries`,
  `Cslib.Crypto.not_ciOneTime_succWithin_constForgeExtension`: malleability and missing-integrity
  concrete separations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Chapter 9, Sections 9.1 and 9.2.1–9.2.3 (Theorem 9.1, pp. 357–365).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section 1: Query-Bounded Concrete Transfers (`AEWithinQueries`, `WithinQueries`) -/

section ConcreteQueryTransfers

private theorem ccaWithinQueries_of_sum_le (E : SymmetricCipher)
    {cpa : OracleDistinguisher → Bool → ℕ → ProbComp Bool}
    {ci : CIAdversary → ℕ → ProbComp Bool} {cca : CCAAdversary → Bool → ℕ → ProbComp Bool}
    (hsum : ∀ (ctBound Qd : ℕ → ℕ) (adv : CCAAdversary) (n : ℕ),
      SymmetricCipher.IsDecryptionQueryBounded (adv n []) (Qd n) →
      E.CiphertextLengthLE n (ctBound n) →
      (Game.advantage (ProbComp.eval (cca adv false n))
          (ProbComp.eval (cca adv true n)) : ℝ) ≤
        (∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
          (ci (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j false adv) n)) : ℝ)) +
        (Game.advantage
          (ProbComp.eval (cpa (SymmetricCipher.ccaToCPAAdversary ctBound adv) false n))
          (ProbComp.eval (cpa (SymmetricCipher.ccaToCPAAdversary ctBound adv) true n)) : ℝ) +
        ∑ j ∈ Finset.range (Qd n), (Game.succProbability (ProbComp.eval
          (ci (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true adv) n)) : ℝ))
    {εCPA εCI : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cpa adv false n))
      (fun adv n => ProbComp.eval (cpa adv true n)) Game.WithinQueries εCPA)
    (hCI : Game.SuccWithin (fun adv n => ProbComp.eval (ci adv n)) Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (cca adv false n))
      (fun adv n => ProbComp.eval (cca adv true n))
      AEWithinQueries (fun n r => εCPA n r.1 + 2 * (r.2 : ℝ≥0) * εCI n r.1) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n r adv hadv
  have hcpa := NNReal.coe_le_coe.mpr (hCPA n r.1 _
    (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded
      ctBound adv n [] hadv.1))
  have hci (bit : Bool) : ∑ j ∈ Finset.range r.2,
      (Game.succProbability (ProbComp.eval
        (ci (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j bit adv) n)) : ℝ) ≤
      (r.2 : ℝ) * (εCI n r.1 : ℝ) := by
    have hterm : ∀ j ∈ Finset.range r.2, (Game.succProbability (ProbComp.eval
        (ci (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j bit adv) n)) : ℝ) ≤
        εCI n r.1 := fun j _ => NNReal.coe_le_coe.mpr (hCI n r.1 _
      (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded
        ctBound j bit adv n [] hadv.1))
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
  refine NNReal.coe_le_coe.mp ((hsum ctBound (fun _ => r.2) adv n hadv.2 (hctBound n)).trans ?_)
  dsimp only
  exact (add_le_add (add_le_add (hci false) hcpa) (hci true)).trans_eq (by push_cast; ring)

/-- **Concrete `AE ⇒ IND-CCA` query-bounded transfer (`AEWithinQueries`):**
an information-theoretic `(εCPA, εCI)` cipher against `Game.WithinQueries` adversaries achieves
`AEWithinQueries` IND-CCA advantage at most `εCPA n r.1 + 2 * r.2 * εCI n r.1` (without
`dyadicSize` loss). Because `Game.WithinQueries` and `AEWithinQueries` charge `0` for private
samples and impose no runtime or description-size bounds, this bound is expected to be non-vacuous
only below a key-length barrier `r.1 < K n + 2` (for `n ≥ 1` and `r.1 ≥ K n + 2`, exhaustive key
search over keys of length at most `K n` from `keyGen_ppt` would break `hCPA` without runtime
bounds; not formalized here). -/
theorem cca_indistinguishableWithin_queries_of_ae (E : SymmetricCipher)
    {εCPA εCI : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries εCPA)
    (hCI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciGame adv n)) Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n))
      AEWithinQueries (fun n r => εCPA n r.1 + 2 * (r.2 : ℝ≥0) * εCI n r.1) :=
  ccaWithinQueries_of_sum_le E E.advantage_ccaGame_le_sum hCPA hCI

/-- Specialization of `cca_indistinguishableWithin_queries_of_ae` to total query budgets
`Game.WithinQueries`. -/
theorem cca_withinQueries_of_ae (E : SymmetricCipher) {εCPA εCI : ℕ → ℕ → ℝ≥0}
    (hCPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaGame adv true n)) Game.WithinQueries εCPA)
    (hCI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciGame adv n)) Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n))
      Game.WithinQueries (fun n q => εCPA n q + 2 * (q : ℝ≥0) * εCI n q) :=
  (cca_indistinguishableWithin_queries_of_ae E hCPA hCI).of_within
    (fun _ q => (q, q)) (fun _ _ _ hq => aeWithinQueries_of_withinQueries hq)

/-- For an information-theoretic `(ε1CPA, ε1CI)` one-time AE cipher, the `1CCA` advantage under
`AEWithinQueries` is at most `ε1CPA n r.1 + 2 * r.2 * ε1CI n r.1`. Summing directly over
decryption queries avoids the `dyadicSize` overhead. The tag-guessing example below shows
that the linear dependence on `r.2` is necessary, leaving the optimal constant open. -/
theorem ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE (E : SymmetricCipher)
    {ε1CPA ε1CI : ℕ → ℕ → ℝ≥0}
    (h1CPA : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.cpaOneTimeGame adv true n)) Game.WithinQueries ε1CPA)
    (h1CI : Game.SuccWithin
      (fun adv n => ProbComp.eval (E.ciOneTimeGame adv n)) Game.WithinQueries ε1CI) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv true n))
      AEWithinQueries (fun n r => ε1CPA n r.1 + 2 * (r.2 : ℝ≥0) * ε1CI n r.1) :=
  ccaWithinQueries_of_sum_le E E.advantage_ccaOneTimeGame_le_sum h1CPA h1CI

end ConcreteQueryTransfers

/-! ### Section 2: Non-Vacuous `1AE ⇒ 1CCA` Witness and Linear-`Qd` Sharpness -/

section OTPLinearHashWitness

private theorem otpLinearHashKeyGen_take_drop {m n : ℕ} {kEnc kA : List Bool}
    (kB : List Bool) (hEnc : kEnc.length = n) (hA : kA.length = m * n) :
    (kEnc ++ kA ++ kB).take n = kEnc ∧
      ((kEnc ++ kA ++ kB).drop n).take (m * n) = kA ∧
      (kEnc ++ kA ++ kB).drop (n + m * n) = kB := by
  have h1 : (kEnc ++ kA).length = n + m * n := by simp [hEnc, hA]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_left' hEnc]
  · rw [List.append_assoc, List.drop_left' hEnc, List.take_left' hA]
  · rw [List.drop_left' h1]

/-- One-time pad encryption authenticated with a strongly universal binary linear-hash affine tag
`wordHash (tagLen n) kA c ⊕ kB`: achieves exact `0` one-time CPA advantage and `≤ 2 ^ (-tagLen n)`
one-time ciphertext integrity against unbounded adversaries. -/
noncomputable def otpLinearHashCipher (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) : SymmetricCipher where
  keyGen n := do
    let kEnc ← BitString.sampleList n
    let kA ← BitString.sampleList (tagLen n * n)
    let kB ← BitString.sampleList (tagLen n)
    return kEnc ++ kA ++ kB
  encrypt n k msg :=
    let c := List.zipWith xor (k.take n) msg
    let tag := List.zipWith xor
      (BitString.LinearHash.wordHash (tagLen n) ((k.drop n).take (tagLen n * n)) c)
      (k.drop (n + tagLen n * n))
    pure (c ++ tag)
  decrypt n k ct :=
    if ct.length == n + tagLen n then
      let c := ct.take n
      let tag := ct.drop n
      let expected := List.zipWith xor
        (BitString.LinearHash.wordHash (tagLen n) ((k.drop n).take (tagLen n * n)) c)
        (k.drop (n + tagLen n * n))
      if tag == expected then some (List.zipWith xor (k.take n) c) else none
    else none
  ctSpace n ct := ct.length == n + tagLen n
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by fun_prop
  decrypt_encrypt := fun n k hk msg hmsg ct hct => by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk hct
    obtain ⟨kEnc, hkEnc, kA, hkA, kB, hkB, rfl⟩ := hk
    subst hct
    have hkEncLen := BitString.length_of_mem_support_uniformList hkEnc
    have hkALen := BitString.length_of_mem_support_uniformList hkA
    have hkBLen := BitString.length_of_mem_support_uniformList hkB
    obtain ⟨htake, hmid, hdrop⟩ := otpLinearHashKeyGen_take_drop kB hkEncLen hkALen
    rw [htake, hmid, hdrop]
    have hcLen : (List.zipWith xor kEnc msg).length = n := by simp [hkEncLen, hmsg]
    have htagLen : (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA
        (List.zipWith xor kEnc msg)) kB).length = tagLen n := by
      simp [hkBLen]
    have hctLen : (List.zipWith xor kEnc msg ++ List.zipWith xor
        (BitString.LinearHash.wordHash (tagLen n) kA (List.zipWith xor kEnc msg)) kB).length =
        n + tagLen n := by
      rw [List.length_append, hcLen, htagLen]
    simp only [hctLen, beq_self_eq_true, ↓reduceIte, List.drop_left' hcLen, List.take_left' hcLen]
    exact congrArg some (BitString.zipWith_xor_self_left kEnc msg (hkEncLen.trans hmsg.symm))
  decrypt_eq_none_of_ctSpace_eq_false n k ct h := by simp [h]

private theorem otpLinearHashCipher_decrypt {tagLen : ℕ → ℕ}
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ}
    {kEnc kA kB ct : List Bool} (hEnc : kEnc.length = n) (hA : kA.length = tagLen n * n) :
    (otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) ct =
      if ct.length == n + tagLen n &&
          ct.drop n ==
            List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA (ct.take n)) kB
      then some (List.zipWith xor kEnc (ct.take n))
      else none := by
  obtain ⟨ht, hm, hd⟩ := otpLinearHashKeyGen_take_drop kB hEnc hA
  dsimp only [otpLinearHashCipher]
  rw [ht, hm, hd]
  by_cases hlen : ct.length = n + tagLen n <;> simp [hlen]

private theorem otpLinearHashCipher_decrypt_append {tagLen : ℕ → ℕ}
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ}
    {kEnc kA kB c tag : List Bool} (hEnc : kEnc.length = n) (hA : kA.length = tagLen n * n)
    (hc : c.length = n) (htagLen : tag.length = tagLen n) :
    (otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) (c ++ tag) =
      if tag == List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c) kB then
        some (List.zipWith xor kEnc c)
      else none := by
  rw [otpLinearHashCipher_decrypt htag hEnc hA, List.length_append, hc, htagLen, beq_self_eq_true,
    Bool.true_and, List.drop_left' hc, List.take_left' hc]

private theorem eval_cpaOneTime_xorPad_eq {α : Type} (n : ℕ)
    (auxSample : ProbComp α) (mkCt : α → List Bool → ProbComp (List Bool))
    (program : FunctionOracleComp Unit Bool) (already : Bool) :
    ((BitString.uniformList n).bind fun kEnc =>
      (ProbComp.eval auxSample).bind fun kAux =>
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool) (aq : Bool) =>
            if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
              (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc (undelimit req.2)))).map (·, true)
            else PMF.pure ([], aq))
          program already).map Prod.fst) =
    ((BitString.uniformList n).bind fun kEnc =>
      (ProbComp.eval auxSample).bind fun kAux =>
        (ProbOracleComp.runWith
          (fun (req : Unit × List Bool) (aq : Bool) =>
            if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
              (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc (dropDelimited req.2)))).map
                (·, true)
            else PMF.pure ([], aq))
          program already).map Prod.fst) := by
  induction program using ProbOracleComp.induction generalizing already with
  | pure b => simp [ProbOracleComp.runWith_pure]
  | sample_bind m cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    simp_rw [PMF.bind_comm _ (ProbComp.eval (ProbComp.unifFin m))]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun coin _ => ih coin already
  | query_bind req cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    by_cases hcond : (!already && (undelimit req.2).length == n &&
        (dropDelimited req.2).length == n) = true
    · simp only [hcond, ↓reduceIte, PMF.bind_map, Function.comp_def]
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      obtain ⟨⟨rfl, hm0⟩, hm1⟩ := hcond
      have htrueBranch (sel : List Bool → List Bool) (kEnc : List Bool) (kAux : α)
          (ct : List Bool) :
          (ProbOracleComp.runWith
            (fun (req : Unit × List Bool) (aq : Bool) =>
              if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
                (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc (sel req.2)))).map (·, true)
              else PMF.pure ([], aq)) (cont ct) true).map Prod.fst =
            (ProbOracleComp.runWith (fun _ (s : Unit) => PMF.pure ([], s)) (cont ct) ()).map
              Prod.fst :=
        ProbOracleComp.runWith_map_fst_of_invariant _ _ (fun _ => ()) (· = true)
          (fun _ _ h _ _ hmem => by
            subst h
            have h' := hmem
            simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte] at h'
            exact h'.2)
          (fun _ _ h => by subst h; simp [PMF.pure_map]) _ _ rfl
      simp_rw [htrueBranch undelimit, htrueBranch dropDelimited]
      have hswap (m : List Bool) (hm : m.length = n) :
          ((BitString.uniformList n).bind fun kEnc =>
            (ProbComp.eval auxSample).bind fun kAux =>
              (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc m))).bind fun ct =>
                (ProbOracleComp.runWith (fun _ (s : Unit) => PMF.pure ([], s)) (cont ct) ()).map
                  Prod.fst) =
          ((BitString.uniformList n).bind fun c =>
            (ProbComp.eval auxSample).bind fun kAux =>
              (ProbComp.eval (mkCt kAux c)).bind fun ct =>
                (ProbOracleComp.runWith (fun _ (s : Unit) => PMF.pure ([], s)) (cont ct) ()).map
                  Prod.fst) := by
        have hxor := hm ▸ BitString.uniformList_map_zipWith_xor m
        conv_lhs =>
          rw [← hxor, PMF.map, PMF.bind_bind]
          simp only [Function.comp_def, PMF.pure_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
        rw [BitString.zipWith_xor_self_right c m
          ((BitString.length_of_mem_support_uniformList hc).trans hm.symm)]
      rw [hswap _ hm0, hswap _ hm1]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact ih [] already

/-- **Exact `0` one-time CPA advantage for `otpLinearHashCipher`:** holds unconditionally against
every `OracleDistinguisher` regardless of runtime or query count. -/
theorem otpLinearHashCipher_oneTimeCPA_zero (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary false n))
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary true n)) = 0 := by
  let aux : ProbComp (List Bool × List Bool) :=
    BitString.sampleList (tagLen n * n) >>= fun kA => (kA, ·) <$> BitString.sampleList (tagLen n)
  let mkCt (p : List Bool × List Bool) (c : List Bool) : ProbComp (List Bool) :=
    pure (c ++ List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) p.1 c) p.2)
  have heval (bit : Bool) :
      ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary bit n) =
        ((BitString.uniformList n).bind fun kEnc =>
          (ProbComp.eval aux).bind fun kAux =>
            (ProbOracleComp.runWith
              (fun (req : Unit × List Bool) (aq : Bool) =>
                if !aq && (undelimit req.2).length == n && (dropDelimited req.2).length == n then
                  (ProbComp.eval (mkCt kAux (List.zipWith xor kEnc
                    (if bit then dropDelimited req.2 else undelimit req.2)))).map (·, true)
                else PMF.pure ([], aq))
              (adversary n []) false).map Prod.fst) := by
    simp only [SymmetricCipher.cpaOneTimeGame, otpLinearHashCipher,
      SymmetricCipher.oneTimeCPAEncryptionOracle, aux, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
      ProbOracleComp.eval_run_interpret_eq_runWith, pmf_norm, Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun kEnc hkEnc =>
      Probability.PMF.bind_congr_on_support _ _ _ fun kA hkA =>
        Probability.PMF.bind_congr_on_support _ _ _ fun kB hkB => ?_
    obtain ⟨ht, hm, hd⟩ := otpLinearHashKeyGen_take_drop kB
      (BitString.length_of_mem_support_uniformList hkEnc)
      (BitString.length_of_mem_support_uniformList hkA)
    simp only [ht, hm, hd, mkCt, apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.pure_map]
    exact (PMF.bind_pure_comp Prod.fst _).symm
  have heq : ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary false n) =
      ProbComp.eval ((otpLinearHashCipher tagLen htag).cpaOneTimeGame adversary true n) := by
    rw [heval false, heval true]
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      eval_cpaOneTime_xorPad_eq n aux mkCt (adversary n []) false
  rw [heq, Game.advantage_self]

/-- Asymptotic `OneTimeINDCPA` for `otpLinearHashCipher tagLen htag`. -/
theorem otpLinearHashCipher_oneTimeINDCPA (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) :
    (otpLinearHashCipher tagLen htag).OneTimeINDCPA := fun adv _ => by
  simp only [otpLinearHashCipher_oneTimeCPA_zero]
  negligible

private theorem otpLinearHash_postQuery_le {tagLen : ℕ → ℕ}
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ} (kEnc c0 : List Bool)
    (hkEnc : kEnc.length = n) (hc0 : c0.length = n)
    (cont : List Bool → FunctionOracleComp Unit (List Bool)) :
    ((BitString.uniformList (tagLen n * n)).bind fun kA =>
      (BitString.uniformList (tagLen n)).bind fun kB =>
        let tag0 := List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval
            ((otpLinearHashCipher tagLen htag).oneTimeCIEncryptionOracle n (kEnc ++ kA ++ kB) q s))
          (cont (c0 ++ tag0)) [c0 ++ tag0]).bind fun out =>
            PMF.pure (!out.2.contains out.1 &&
              ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) out.1).isSome))
      true ≤ (1 : ℝ≥0∞) / 2 ^ tagLen n := by
  let m := tagLen n
  let m0 : BitString n := BitString.ofList n c0
  have hc0' : c0 = List.ofFn m0 := (BitString.ofFn_ofList hc0).symm
  let respond (t : BitString m) : PMF (List Bool) :=
    (ProbOracleComp.runWith (fun _ (s : Unit) => PMF.pure ([], s))
      (cont (c0 ++ List.ofFn t)) ()).map Prod.fst
  have huni := (BitString.LinearHash.isDeltaUniversalHash_wordHash n m).bind_uniform_offset_le m0
    respond (fun ct' => BitString.ofList n (ct'.take n))
    (fun ct' => BitString.ofList m (ct'.drop n))
  rw [BitString.eval_sampleList, ← one_div] at huni
  refine (Probability.PMF.bind_apply_mono_on_support _ true fun kA hkA => ?_).trans huni
  have hkALen : kA.length = m * n := BitString.length_of_mem_support_uniformList hkA
  rw [BitString.uniformList, PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun offset _ => ?_
  let kB := List.ofFn offset
  have htagOf (c : List Bool) : List.zipWith xor (BitString.LinearHash.wordHash m kA c) kB =
      List.ofFn (BitString.ofList m (BitString.LinearHash.wordHash m kA c) + offset) := by
    rw [BitString.ofFn_add, BitString.ofFn_ofList (BitString.LinearHash.length_wordHash m kA c)]
  let t0 := BitString.ofList m (BitString.LinearHash.wordHash m kA (List.ofFn m0)) + offset
  let ct0 := c0 ++ List.ofFn t0
  let oracle := fun q s => ProbComp.eval
    ((otpLinearHashCipher tagLen htag).oneTimeCIEncryptionOracle n (kEnc ++ kA ++ kB) q s)
  let dec (ct' : List Bool) :=
    ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) ct').isSome
  have htag0 : List.zipWith xor (BitString.LinearHash.wordHash m kA c0) kB = List.ofFn t0 :=
    hc0'.symm ▸ htagOf (List.ofFn m0)
  have hor : ∀ q, oracle q [ct0] = PMF.pure ([], [ct0]) := fun q => by
    simp [oracle, SymmetricCipher.oneTimeCIEncryptionOracle]
  have hstay : ∀ q s, s = [ct0] → ∀ a s', (a, s') ∈ (oracle q s).support → s' = [ct0] :=
    fun q _ hs _ _ hx =>
      (Prod.mk.inj (by simpa only [hs, hor q, PMF.mem_support_pure_iff] using hx)).2
  have hinv := ProbOracleComp.runWith_invariant oracle (· = [ct0]) hstay (cont ct0) [ct0] rfl
  have hmapFst : (ProbOracleComp.runWith oracle (cont ct0) [ct0]).map Prod.fst = respond t0 :=
    ProbOracleComp.runWith_map_fst_of_invariant _ _ (fun _ => ()) (· = [ct0]) hstay
      (fun q _ hs => by rw [hs, hor q, PMF.pure_map]) _ _ rfl
  dsimp only [Function.comp_def]
  rw [htag0, show (ProbOracleComp.runWith oracle (cont ct0) [ct0]).bind
      (fun out => PMF.pure (!out.2.contains out.1 && dec out.1)) =
      (respond t0).bind fun ct' => PMF.pure (decide (ct' ≠ ct0) && dec ct') from by
    rw [← hmapFst, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun out hout => ?_
    rw [hinv out.1 out.2 hout]
    by_cases h : out.1 = ct0 <;> simp [h]]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ct' _ => ?_
  by_cases hwin : (decide (ct' ≠ ct0) && dec ct') = true
  · rw [hwin]
    obtain ⟨hne, hdec⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hwin
    simp only [dec, otpLinearHashCipher_decrypt htag hkEnc hkALen] at hdec
    split_ifs at hdec with hok
    · obtain ⟨hlen, htagEq⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hok
      have hc' : (ct'.take n).length = n := by simp [hlen]
      have hmsgNe : BitString.ofList n (ct'.take n) ≠ m0 := fun heq => hne <| by
        have hsame : ct'.take n = c0 := by
          simpa only [BitString.ofFn_ofList hc', ← hc0'] using congrArg List.ofFn heq
        rw [← List.take_append_drop n ct', htagEq, hsame, htag0]
      have hhashEq := (congrArg (BitString.ofList m) (htagEq.trans (htagOf _))).trans
        (BitString.ofList_ofFn _)
      simp [hmsgNe, BitString.ofFn_ofList hc', hhashEq.symm]
    · simp at hdec
  · simp only [Bool.eq_false_iff.mpr hwin, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

private theorem otpLinearHash_ciRun_preQuery_le {tagLen : ℕ → ℕ}
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ} (kEnc : List Bool)
    (hkEnc : kEnc.length = n) (program : FunctionOracleComp Unit (List Bool)) :
    ((BitString.uniformList (tagLen n * n)).bind fun kA =>
      (BitString.uniformList (tagLen n)).bind fun kB =>
        (ProbOracleComp.runWith
          (fun q s => ProbComp.eval
            ((otpLinearHashCipher tagLen htag).oneTimeCIEncryptionOracle n (kEnc ++ kA ++ kB) q s))
          program []).bind fun out =>
            PMF.pure (!out.2.contains out.1 &&
              ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) out.1).isSome))
      true ≤ (1 : ℝ≥0∞) / 2 ^ tagLen n := by
  induction program using ProbOracleComp.induction with
  | pure ct' =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind, List.contains_nil, Bool.not_false,
      Bool.true_and]
    refine Probability.PMF.bind_uniformList_apply_true_le_of_unique
      (BitString.uniformList (tagLen n * n)) (tagLen n) _ (fun kA => List.zipWith xor
        (BitString.LinearHash.wordHash (tagLen n) kA (ct'.take n)) (ct'.drop n))
      fun kA hkA kB hkB hkBne => ?_
    rw [otpLinearHashCipher_decrypt htag hkEnc (BitString.length_of_mem_support_uniformList hkA)]
    by_cases hlen : ct'.length = n + tagLen n
    · have hneTag : ct'.drop n ≠
          List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA (ct'.take n)) kB :=
        fun h => hkBne <| by
          have h' := congrArg (List.zipWith xor
            (BitString.LinearHash.wordHash (tagLen n) kA (ct'.take n))) h
          rw [BitString.zipWith_xor_self_left _ kB
            (by simp [BitString.length_of_mem_support_uniformList hkB])] at h'
          exact h'.symm
      simp [hlen, beq_false_of_ne hneTag]
    · simp [hlen]
  | sample_bind m' cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    simp_rw [PMF.bind_comm _ (ProbComp.eval (ProbComp.unifFin m'))]
    exact Probability.PMF.bind_apply_le_on_support _ fun coin _ => ih coin
  | query_bind req cont ih =>
    let oracle (kA kB : List Bool) := fun q s => ProbComp.eval
      ((otpLinearHashCipher tagLen htag).oneTimeCIEncryptionOracle n (kEnc ++ kA ++ kB) q s)
    by_cases hreq : req.2.length = n
    · let c0 := List.zipWith xor kEnc req.2
      let tag0 (kA kB : List Bool) :=
        List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB
      have hstep (kA kB : List Bool) (hA : kA.length = tagLen n * n) :
          ProbOracleComp.runWith (oracle kA kB) (ProbOracleComp.query req >>= cont) [] =
            ProbOracleComp.runWith (oracle kA kB) (cont (c0 ++ tag0 kA kB)) [c0 ++ tag0 kA kB] := by
        obtain ⟨ht, hm, hd⟩ := otpLinearHashKeyGen_take_drop kB hkEnc hA
        simp only [oracle, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_nil, hreq, beq_self_eq_true,
          Bool.true_and, ↓reduceIte, otpLinearHashCipher, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.pure_bind, ht, hm, hd, c0, tag0]
      have hcongr : ∀ kA ∈ (BitString.uniformList (tagLen n * n)).support,
          (BitString.uniformList (tagLen n)).bind (fun kB =>
            (ProbOracleComp.runWith (oracle kA kB) (ProbOracleComp.query req >>= cont) []).bind
              fun out => PMF.pure (!out.2.contains out.1 &&
                ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) out.1).isSome)) =
          (BitString.uniformList (tagLen n)).bind (fun kB =>
            (ProbOracleComp.runWith (oracle kA kB) (cont (c0 ++ tag0 kA kB))
              [c0 ++ tag0 kA kB]).bind fun out => PMF.pure (!out.2.contains out.1 &&
                ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) out.1).isSome)) :=
        fun kA hkA => Probability.PMF.bind_congr_on_support _ _ _ fun kB _ => by
          rw [hstep kA kB (BitString.length_of_mem_support_uniformList hkA)]
      rw [Probability.PMF.bind_congr_on_support _ _ _ hcongr]
      exact otpLinearHash_postQuery_le htag kEnc c0 hkEnc (by simp [c0, hkEnc, hreq]) cont
    · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        SymmetricCipher.oneTimeCIEncryptionOracle, List.isEmpty_nil, beq_false_of_ne hreq,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      exact ih []

/-- **Information-theoretic `1CI` bound for `otpLinearHashCipher`:** every `CIAdversary`
(regardless of runtime or query count) wins `ciOneTimeGame` with probability at most
`2 ^ (-tagLen n)`. -/
theorem otpLinearHashCipher_oneTimeCI_le (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary)
    (adversary : CIAdversary) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval ((otpLinearHashCipher tagLen htag).ciOneTimeGame adversary n)) ≤
      ((2 : ℝ≥0) ^ tagLen n)⁻¹ := by
  refine Game.succProbability_le_iff_apply_true_le.mpr ?_
  rw [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat, ← one_div]
  simp only [SymmetricCipher.ciOneTimeGame, otpLinearHashCipher, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, ProbOracleComp.eval_run_interpret_eq_runWith,
    PMF.bind_bind, PMF.pure_bind]
  exact Probability.PMF.bind_apply_le_on_support _ fun kEnc hkEnc =>
    otpLinearHash_ciRun_preQuery_le htag kEnc (BitString.length_of_mem_support_uniformList hkEnc)
      (adversary n [])

/-- **Non-vacuous concrete `AEWithinQueries` `1CCA` bound for `otpLinearHashCipher`:**
every `(qe, qd)` adversary has `ccaOneTimeGame` advantage at most `2 * qd / 2 ^ tagLen n`
(which is strictly `< 1` whenever `2 * qd < 2 ^ tagLen n`). -/
theorem otpLinearHashCipher_ccaOneTime_indistinguishableWithin_queries (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame adv true n))
      AEWithinQueries (fun n r => 2 * (r.2 : ℝ≥0) * ((2 : ℝ≥0) ^ tagLen n)⁻¹) := by
  simpa only [zero_add] using
    ccaOneTime_indistinguishableWithin_queries_of_oneTimeAE
      (otpLinearHashCipher tagLen htag)
      (fun n _ adv _ => (otpLinearHashCipher_oneTimeCPA_zero tagLen htag adv n).le)
      (fun n _ adv _ => otpLinearHashCipher_oneTimeCI_le tagLen htag adv n)

/-- Whenever `((2 : ℝ≥0) ^ tagLen n)⁻¹` is negligible (e.g. `tagLen = id`),
`otpLinearHashCipher tagLen htag` satisfies asymptotic `OneTimeAuthenticatedEncryption`. -/
theorem oneTimeAuthenticatedEncryption_otpLinearHashCipher (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary)
    (hneg : Negligible fun n => ((2 : ℝ≥0) ^ tagLen n)⁻¹) :
    (otpLinearHashCipher tagLen htag).OneTimeAuthenticatedEncryption :=
  ⟨otpLinearHashCipher_oneTimeINDCPA tagLen htag,
   SymmetricCipher.OneTimeCiphertextIntegrity.of_negligible fun adv _ => by
     negligible using fun n => otpLinearHashCipher_oneTimeCI_le tagLen htag adv n⟩

/-- Two encryption queries break multi-query `INDCPA` for every tag length because encryption
is deterministic. When `((2 : ℝ≥0) ^ tagLen n)⁻¹` is negligible, this separates `1AE` and
`1CCA` from multi-query `INDCPA`. Zero-length tags fail even `1CCA`. -/
theorem not_indcpa_otpLinearHashCipher (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) :
    ¬ (otpLinearHashCipher tagLen htag).INDCPA :=
  SymmetricCipher.not_indcpa_of_deterministic _ 0 fun _ _ _ _ => ⟨_, ProbComp.eval_pure _⟩

/-- Original/folklore explicit `(1, qd)`-query distinguisher proving linear-`Qd` sharpness of
Theorem 9.1 against `otpLinearHashCipher`: encrypts `(0^n, 1^n)`, flips the leading ciphertext
bit via `flipHeadBit`, and queries the first `qd n` distinct `tagLen n`-bit tags in
`BitString.enumList (tagLen n)`, outputting `true` iff any decryption query yields
`some (flipHeadBit (1^n))`. Query-bounded only (not `IsOraclePPT`-certified, since
`BitString.enumList (tagLen n)` builds all `2 ^ tagLen n` words). -/
def tagGuessCCAAdv (tagLen qd : ℕ → ℕ) : CCAAdversary :=
  fun n _ => do
    let ct ← ProbOracleComp.query (false, encProd encBits encBits
      (List.replicate n false, List.replicate n true))
    let c' := flipHeadBit (ct.take n)
    ((BitString.enumList (tagLen n)).take (qd n)).foldlM (fun acc tag => do
      let reply ← ProbOracleComp.query (true, c' ++ tag)
      return acc || (reply == encSilentOption encBits
        (some (flipHeadBit (List.replicate n true))))) false

/-- `tagGuessCCAAdv tagLen qd` satisfies `AEWithinQueries n (1, qd n)` for every `n`. -/
theorem aeWithinQueries_tagGuessCCAAdv (tagLen qd : ℕ → ℕ) (n : ℕ) :
    AEWithinQueries n (1, qd n) (tagGuessCCAAdv tagLen qd) := by
  unfold tagGuessCCAAdv
  have hfold (w : Bool → ℕ) (c' : List Bool) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun req : Bool × List Bool => w req.1)
        (((BitString.enumList (tagLen n)).take (qd n)).foldlM (fun acc tag => do
          let reply ←
            (ProbOracleComp.query (true, c' ++ tag) : FunctionOracleComp Bool (List Bool))
          return acc || (reply == encSilentOption encBits
            (some (flipHeadBit (List.replicate n true))))) false)
        (((BitString.enumList (tagLen n)).take (qd n)).length * w true) :=
    OracleComp.IsCostBounded.foldlM (k := w true) (fun _ _ =>
      (ProbOracleComp.isCostBounded_query_bind (n := 0)
        (cost := fun req : Bool × List Bool => w req.1) fun _ => .pure _ 0).mono
        (m := w true) (by simp)) false _
  refine ⟨?_, ?_⟩
  · exact (ProbOracleComp.isCostBounded_query_bind (n := 0)
      (cost := fun req : Bool × List Bool => if req.1 then 0 else 1) fun ct => by
        simpa using hfold (fun b => if b then 0 else 1) (flipHeadBit (ct.take n))).mono
      (m := 1) (by simp)
  · refine (ProbOracleComp.isCostBounded_query_bind
        (n := ((BitString.enumList (tagLen n)).take (qd n)).length)
        (cost := fun req : Bool × List Bool => if req.1 then 1 else 0) fun ct => by
          simpa using hfold (fun b => if b then 1 else 0) (flipHeadBit (ct.take n))).mono
        (m := qd n) ?_
    simp only [List.length_take, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact Nat.min_le_left _ _

private theorem tagGuessLoop_runWith_eval (tagLen : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ}
    (kEnc kA kB c0 c' target : List Bool) (bit : Bool) (tags : List (List Bool))
    (hEnc : kEnc.length = n) (hA : kA.length = tagLen n * n)
    (hc0 : c0.length = n) (hc' : c'.length = n) (hcne : c' ≠ c0)
    (htags : ∀ tag ∈ tags, tag.length = tagLen n) (acc : Bool) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval ((otpLinearHashCipher tagLen htag).oneTimeCCAOracle n
        (kEnc ++ kA ++ kB) bit q s))
      (tags.foldlM (fun acc tag => do
        let reply ← ProbOracleComp.query (true, c' ++ tag)
        return acc || (reply == encSilentOption encBits (some target))) acc)
      [c0 ++ List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB] =
    PMF.pure (acc || (tags.contains
      (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB) &&
        (List.zipWith xor kEnc c' == target)),
      [c0 ++ List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB]) := by
  induction tags generalizing acc with
  | nil => simp [ProbOracleComp.runWith_pure]
  | cons tag rest ih =>
    have htagLen : tag.length = tagLen n := htags tag (by simp)
    have hneCt : c' ++ tag ≠ c0 ++
        List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c0) kB := fun h => by
      have ht := congrArg (List.take n) h
      rw [List.take_left' hc', List.take_left' hc0] at ht
      exact hcne ht
    have hdec := otpLinearHashCipher_decrypt_append htag (kB := kB) hEnc hA hc' htagLen
    have hcond : (encSilentOption encBits
        ((otpLinearHashCipher tagLen htag).decrypt n (kEnc ++ kA ++ kB) (c' ++ tag)) ==
        encSilentOption encBits (some target)) =
        ((List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB == tag) &&
          (List.zipWith xor kEnc c' == target)) := by
      rw [hdec]
      by_cases hm : tag = List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB
      · simp [hm, encSilentOption_some]
      · simp [hm, encSilentOption, Ne.symm hm]
    rw [List.foldlM_cons]
    simp only [bind_assoc, pure_bind, runWith_norm, SymmetricCipher.oneTimeCCAOracle,
      List.contains_cons, List.contains_nil, Bool.or_false, beq_false_of_ne hneCt,
      Bool.false_eq_true, ↓reduceIte, pmf_norm, hcond, Bool.and_or_distrib_right]
    simpa only [SymmetricCipher.oneTimeCCAOracle, Bool.or_assoc] using
      ih (fun t ht => htags t (by simp [ht]))
        (acc || (List.zipWith xor (BitString.LinearHash.wordHash (tagLen n) kA c') kB == tag &&
          List.zipWith xor kEnc c' == target))

private theorem zipWith_xor_flipHeadBit {n : ℕ} (hn : 1 ≤ n) (k msg : List Bool)
    (hk : k.length = n) (hmsg : msg.length = n) :
    List.zipWith xor k (flipHeadBit (List.zipWith xor k msg)) = flipHeadBit msg := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | nil => simp at hk
  | cons k0 ks =>
    cases msg with
    | nil => simp at hmsg
    | cons m0 ms =>
      rw [flipHeadBit, List.zipWith_cons_cons, List.zipWith_cons_cons, List.headD_cons,
        List.tail_cons, BitString.zipWith_xor_self_left ks ms (by simp_all)]
      cases k0 <;> cases m0 <;> rfl

private theorem eval_ccaOneTimeGame_tagGuess (tagLen qd : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ} (hn : 1 ≤ n) (bit : Bool) :
    ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame
        (tagGuessCCAAdv tagLen qd) bit n) =
      if bit then
        (BitString.uniformList (tagLen n)).map
          ((BitString.enumList (tagLen n)).take (qd n)).contains
      else PMF.pure false := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let msg : List Bool := List.replicate (m + 1) bit
  let tgt : List Bool := flipHeadBit (List.replicate (m + 1) true)
  simp only [SymmetricCipher.ccaOneTimeGame, tagGuessCCAAdv, otpLinearHashCipher,
    SymmetricCipher.oneTimeCCAOracle, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
    List.isEmpty_nil, List.length_replicate, beq_self_eq_true, Bool.and_self, Bool.false_eq_true,
    ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, runWith_norm,
    pmf_norm]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kEnc hkEnc =>
    (Probability.PMF.bind_congr_on_support _ _ _ fun kA hkA => ?_).trans
      (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  have hEnc := BitString.length_of_mem_support_uniformList hkEnc
  have hA := BitString.length_of_mem_support_uniformList hkA
  have hmsgEq : (if bit then List.replicate (m + 1) true else List.replicate (m + 1) false) =
      msg := by cases bit <;> rfl
  have hc0Len : (List.zipWith xor kEnc msg).length = m + 1 := by simp [msg, hEnc]
  have hc'Len : (flipHeadBit (List.zipWith xor kEnc msg)).length = m + 1 := by
    simpa [length_flipHeadBit_of_ne_nil
      (List.ne_nil_of_length_pos (by rw [hc0Len]; exact Nat.succ_pos m))] using hc0Len
  have hexp : List.zipWith xor kEnc (flipHeadBit (List.zipWith xor kEnc msg)) =
      flipHeadBit msg := zipWith_xor_flipHeadBit (by omega) kEnc msg hEnc (by simp [msg])
  have hcmp : (flipHeadBit msg == tgt) = bit := by
    cases bit <;> simp [msg, tgt, List.replicate_succ, flipHeadBit]
  let w := BitString.LinearHash.wordHash (tagLen (m + 1)) kA
    (flipHeadBit (List.zipWith xor kEnc msg))
  let g := ((BitString.enumList (tagLen (m + 1))).take (qd (m + 1))).contains
  refine (Probability.PMF.bind_congr_on_support _ _
      (fun kB => PMF.pure (bit && g (List.zipWith xor w kB))) fun kB _ => ?_).trans ?_
  · obtain ⟨ht, hm, hd⟩ := otpLinearHashKeyGen_take_drop kB hEnc hA
    simp only [ht, hm, hd, hmsgEq, List.take_left' hc0Len]
    have hloop := tagGuessLoop_runWith_eval tagLen htag kEnc kA kB
      (List.zipWith xor kEnc msg) (flipHeadBit (List.zipWith xor kEnc msg)) tgt bit
      ((BitString.enumList (tagLen (m + 1))).take (qd (m + 1))) hEnc hA hc0Len hc'Len
      (flipHeadBit_ne_self _)
      (fun t ht => BitString.length_of_mem_enumList (List.mem_of_mem_take ht)) false
    simp only [otpLinearHashCipher, SymmetricCipher.oneTimeCCAOracle, ht, hm, hd] at hloop
    dsimp only [tgt] at hloop
    rw [show (fun a : Bool × List (List Bool) => PMF.pure a.1) = PMF.pure ∘ Prod.fst from rfl,
      PMF.bind_pure_comp, hloop, PMF.pure_map, hexp, hcmp]
    cases bit <;> simp [g, w]
  · cases bit
    · simp [PMF.bind_const]
    · simp only [Bool.true_and, ↓reduceIte]
      have hcomm : (fun kB => List.zipWith xor w kB) = (fun kB => List.zipWith xor kB w) := by
        funext kB
        exact List.ext_getElem (by simp [Nat.min_comm]) fun i _ _ => by simp [Bool.xor_comm]
      have hlenW : w.length = tagLen (m + 1) := BitString.LinearHash.length_wordHash _ _ _
      have hmapXor :
          (BitString.uniformList (tagLen (m + 1))).map (fun kB => List.zipWith xor w kB) =
            BitString.uniformList (tagLen (m + 1)) := by
        rw [hcomm]
        exact (congrArg
          (fun l => (BitString.uniformList l).map (fun kB => List.zipWith xor kB w))
          hlenW.symm).trans ((BitString.uniformList_map_zipWith_xor w).trans
            (congrArg BitString.uniformList hlenW))
      exact (PMF.bind_pure_comp (g ∘ (fun kB => List.zipWith xor w kB))
        (BitString.uniformList (tagLen (m + 1)))).trans
          ((PMF.map_comp _ (BitString.uniformList (tagLen (m + 1))) g).symm.trans
            (congrArg (PMF.map g) hmapXor))

/-- **Linear-`Qd` sharpness lower bound for Theorem 9.1 (`1AE ⇒ 1CCA`):**
original/folklore witness (`tagGuessCCAAdv`, query-bounded only with no `IsOraclePPT` certificate).
For `1 ≤ n` and `qd n ≤ 2 ^ tagLen n`, `tagGuessCCAAdv tagLen qd` makes `(1, qd n)` queries
(`AEWithinQueries`) against `otpLinearHashCipher tagLen htag` and achieves exact `ccaOneTimeGame`
advantage `(qd n : ℝ≥0) / (2 : ℝ≥0) ^ tagLen n` (matching the `2 * qd * 2^(-tagLen n)` upper
bound up to the constant factor `2`). -/
theorem advantage_ccaOneTimeGame_otpLinearHashCipher_tagGuess (tagLen qd : ℕ → ℕ)
    (htag : ComputableInPolyTime tagLen encUnary encUnary) {n : ℕ} (hn : 1 ≤ n)
    (hqd : qd n ≤ 2 ^ tagLen n) :
    Game.advantage
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame
        (tagGuessCCAAdv tagLen qd) false n))
      (ProbComp.eval ((otpLinearHashCipher tagLen htag).ccaOneTimeGame
        (tagGuessCCAAdv tagLen qd) true n)) =
      (qd n : ℝ≥0) / (2 : ℝ≥0) ^ tagLen n := by
  let tags := (BitString.enumList (tagLen n)).take (qd n)
  rw [eval_ccaOneTimeGame_tagGuess tagLen qd htag hn false,
    eval_ccaOneTimeGame_tagGuess tagLen qd htag hn true]
  simp only [Bool.false_eq_true, ↓reduceIte, Game.advantage_pure_false_left, Game.succProbability]
  have hprob : ((BitString.uniformList (tagLen n)).map tags.contains) true =
      ((qd n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ tagLen n)⁻¹) := by
    rw [BitString.uniformList_map_apply, div_eq_mul_inv,
      ← BitString.countP_enumList (tagLen n) tags.contains]
    have hsplit : (BitString.enumList (tagLen n)).countP tags.contains =
        tags.countP tags.contains +
          ((BitString.enumList (tagLen n)).drop (qd n)).countP tags.contains := by
      conv_lhs => rw [← List.take_append_drop (qd n) (BitString.enumList (tagLen n))]
      exact List.countP_append
    have hfirst : tags.countP tags.contains = qd n := by
      rw [List.countP_eq_length.mpr fun _ hx => List.contains_iff_mem.mpr hx]
      exact List.length_take_of_le (by simpa [BitString.length_enumList] using hqd)
    have hnodup : (tags ++ (BitString.enumList (tagLen n)).drop (qd n)).Nodup := by
      rw [List.take_append_drop]
      exact BitString.nodup_enumList (tagLen n)
    have hsecond : ((BitString.enumList (tagLen n)).drop (qd n)).countP tags.contains = 0 :=
      List.countP_eq_zero.mpr fun _ hx hmem =>
        (List.disjoint_of_nodup_append hnodup).symm hx (List.contains_iff_mem.mp hmem)
    simp [hsplit, hfirst, hsecond]
  rw [hprob]
  ennreal_to_nnreal
  rw [div_eq_mul_inv]

end OTPLinearHashWitness

/-! ### Section 3: Malleability and Missing-Integrity Concrete Separations -/

section ConcreteSeparations

/-- `SymmetricCipher.maulCCAAdversary` satisfies `AEWithinQueries n (1, 1)` (`1` encryption query
and `1` decryption query). -/
theorem aeWithinQueries_maulCCAAdversary (maul : ℕ → List Bool → List Bool)
    (target : Bool) (ctBound : ℕ → ℕ) (n : ℕ) :
    AEWithinQueries n (1, 1) (SymmetricCipher.maulCCAAdversary maul target ctBound) := by
  refine ⟨?_, ?_⟩
  · exact (ProbOracleComp.isCostBounded_query_map_bind (n := 0)
      (cost := fun req : Bool × List Bool => if req.1 then 0 else 1) fun _ =>
      (ProbOracleComp.isCostBounded_query_map_bind (n := 0)
        (cost := fun req : Bool × List Bool => if req.1 then 0 else 1) fun _ => .pure _ 0).mono
        (m := 0) (by simp)).mono (m := 1) (by simp)
  · exact (ProbOracleComp.isCostBounded_query_map_bind (n := 1)
      (cost := fun req : Bool × List Bool => if req.1 then 1 else 0) fun _ =>
      (ProbOracleComp.isCostBounded_query_map_bind (n := 0)
        (cost := fun req : Bool × List Bool => if req.1 then 1 else 0) fun _ => .pure _ 0).mono
        (m := 1) (by simp)).mono (m := 1) (by simp)

/-- Exact `= 1` one-time CCA advantage from a `1`-query ciphertext maul at `n ≥ 1`. -/
theorem advantage_ccaOneTimeGame_maulCCAAdversary_eq_one (E : SymmetricCipher)
    {maul : ℕ → List Bool → List Bool} (target : Bool) (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hctBound : E.CiphertextLengthLE n (ctBound n))
    (hmaul : ∀ bit, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul n ct ≠ ct ∧
          E.decrypt n k (maul n ct) = some (List.replicate n (cond target bit !bit))) :
    Game.advantage
      (ProbComp.eval (E.ccaOneTimeGame (SymmetricCipher.maulCCAAdversary maul target ctBound)
        false n))
      (ProbComp.eval (E.ccaOneTimeGame (SymmetricCipher.maulCCAAdversary maul target ctBound)
        true n)) = 1 := by
  rw [E.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure target false ctBound (Or.inr hn) hctBound
      (hmaul false),
    E.eval_ccaOneTimeGame_maulCCAAdversary_eq_pure target true ctBound (Or.inl rfl) hctBound
      (hmaul true)]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- Concrete `AEWithinQueries` `1CCA` refutation from a `1`-query ciphertext maul: no bound
`ε` with `ε n (1, 1) < 1` can hold. -/
theorem not_ccaOneTime_indistinguishableWithin_of_maul (E : SymmetricCipher)
    {maul : List Bool → List Bool} (target : Bool) {n : ℕ} (hn : 1 ≤ n)
    (hmaul : ∀ bit, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k (List.replicate n bit))).support,
        maul ct ≠ ct ∧
          E.decrypt n k (maul ct) = some (List.replicate n (cond target bit !bit)))
    {ε : ℕ → ℕ × ℕ → ℝ≥0} (hlt : ε n (1, 1) < 1) :
    ¬ Game.IndistinguishableWithin
      (fun adv m => ProbComp.eval (E.ccaOneTimeGame adv false m))
      (fun adv m => ProbComp.eval (E.ccaOneTimeGame adv true m))
      AEWithinQueries ε := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  exact Game.IndistinguishableWithin.not_of_lt n (1, 1)
    (SymmetricCipher.maulCCAAdversary (fun _ => maul) target ctBound)
    (aeWithinQueries_maulCCAAdversary (fun _ => maul) target ctBound n)
    (by
      rw [advantage_ccaOneTimeGame_maulCCAAdversary_eq_one E target ctBound hn (hctBound n) hmaul]
      exact hlt)

/-- Bitwise negation mauls every ciphertext of the zero-tag `otpLinearHashCipher (fun _ => 0) _`
of length `n ≥ 1` into an encryption of the negated bit-vector (witnessing `1CPA ∧ ¬ 1CCA`). -/
theorem otpLinearHashCipher_zero_bitFlip_maul {n : ℕ} (hn : 1 ≤ n) (bit : Bool) (k : List Bool)
    (hk : k ∈ (ProbComp.eval
      ((otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0)).keyGen n)).support)
    (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval
      ((otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0)).encrypt n k
        (List.replicate n bit))).support) :
    ct.map Bool.not ≠ ct ∧
      (otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0)).decrypt n k
        (ct.map Bool.not) = some (List.replicate n (!bit)) := by
  supp_cases hk [otpLinearHashCipher, BitString.eval_sampleList, zero_mul] with
    ⟨kEnc, hkEnc, kA, hkA, kB, hkB, rfl⟩
  supp_cases hct [otpLinearHashCipher, BitString.eval_sampleList, zero_mul]
  have hkEncL := BitString.length_of_mem_support_uniformList hkEnc
  have hkAL : kA = [] :=
    List.eq_nil_of_length_eq_zero (BitString.length_of_mem_support_uniformList hkA)
  have hkBL : kB = [] :=
    List.eq_nil_of_length_eq_zero (BitString.length_of_mem_support_uniformList hkB)
  subst hkAL
  subst hkBL
  simp only [List.append_nil, List.take_of_length_le hkEncL.le, List.drop_of_length_le hkEncL.le,
    BitString.LinearHash.wordHash, BitString.listRows, List.range_zero, List.map_nil,
    List.zipWith_nil_left, List.take_nil]
  have hcL : (List.zipWith xor kEnc (List.replicate n bit)).length = n := by simp [hkEncL]
  refine ⟨fun hEq => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases kEnc with _ | ⟨b0, _⟩
    · simp at hkEncL
    · cases b0 <;> cases bit <;> simp [List.replicate_succ] at hEq
  · have hctL : ((List.zipWith xor kEnc (List.replicate n bit)).map Bool.not).length = n := by
      rw [List.length_map, hcL]
    dsimp only [otpLinearHashCipher]
    simp only [zero_mul, add_zero, hctL, beq_self_eq_true, List.drop_of_length_le hctL.le,
      List.take_of_length_le hctL.le, List.take_of_length_le hkEncL.le,
      List.drop_of_length_le hkEncL.le, List.take_nil, BitString.LinearHash.wordHash,
      BitString.listRows, List.range_zero, List.map_nil, List.zipWith_nil_left, ↓reduceIte]
    congr 1
    refine List.ext_getElem (by simp [hkEncL]) fun i hi1 hi2 => ?_
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_replicate]
    have hbool : ∀ a b : Bool, (a ^^ !(a ^^ b)) = (!b) := fun a b => by cases a <;> cases b <;> rfl
    exact hbool _ bit

/-- `otpLinearHashCipher (fun _ => 0) _` fails `OneTimeINDCCA` (separating `OneTimeINDCPA` from
`OneTimeINDCCA` without adding a duplicate OTP cipher). -/
theorem not_oneTimeINDCCA_otpLinearHashCipher_zero :
    ¬ (otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0)).OneTimeINDCCA :=
  SymmetricCipher.not_oneTimeINDCCA_of_maul
    (otpLinearHashCipher (fun _ => 0) (ComputableInPolyTime.const 0))
    (maul := fun _ ct => ct.map Bool.not) (by fun_prop) false 1
    fun _ hn bit k hk ct hct => by
      simpa [Bool.cond_false] using otpLinearHashCipher_zero_bitFlip_maul hn bit k hk ct hct

/-- `SymmetricCipher.simConstForgeCCA` preserves `AEWithinQueries` without increasing either
encryption or decryption queries. -/
theorem aeWithinQueries_simConstForgeCCA (oneTime : Bool) (ctBound : ℕ → ℕ)
    (decBound : ℕ → List Bool → ℕ) {n : ℕ} {r : ℕ × ℕ} {adversary : CCAAdversary}
    (h : AEWithinQueries n r adversary) :
    AEWithinQueries n r
      (SymmetricCipher.simConstForgeCCA oneTime ctBound decBound adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_simConstForgeCCA h.1,
   SymmetricCipher.isDecryptionQueryBounded_simConstForgeCCA h.2⟩

/-- Conditional `AEWithinQueries` multi-query CCA preservation for
`SymmetricCipher.constForgeExtension` (non-trivial only below the key-length barrier on `r.1`). -/
theorem constForgeExtension_cca_indistinguishableWithin_queries (E : SymmetricCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaGame adv true n)) AEWithinQueries ε) :
    Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaGame adv false n))
      (fun adv n => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaGame adv true n))
      AEWithinQueries ε := by
  obtain ⟨ctBound, _, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdec⟩ := E.exists_decryption_length_bound
  intro n r adv hadv
  dsimp only
  rw [SymmetricCipher.eval_ccaGame_constForgeExtension E ctBound decBound adv false n (hct n)
      (hdec n),
    SymmetricCipher.eval_ccaGame_constForgeExtension E ctBound decBound adv true n (hct n)
      (hdec n)]
  exact h n r _ (aeWithinQueries_simConstForgeCCA false ctBound decBound hadv)

/-- Conditional `AEWithinQueries` one-time CCA preservation for
`SymmetricCipher.constForgeExtension`. -/
theorem constForgeExtension_ccaOneTime_indistinguishableWithin_queries (E : SymmetricCipher)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv false n))
      (fun adv n => ProbComp.eval (E.ccaOneTimeGame adv true n)) AEWithinQueries ε) :
    Game.IndistinguishableWithin
      (fun adv n =>
        ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaOneTimeGame adv false n))
      (fun adv n =>
        ProbComp.eval ((SymmetricCipher.constForgeExtension E).ccaOneTimeGame adv true n))
      AEWithinQueries ε := by
  obtain ⟨ctBound, _, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdec⟩ := E.exists_decryption_length_bound
  intro n r adv hadv
  dsimp only
  rw [SymmetricCipher.eval_ccaOneTimeGame_constForgeExtension E ctBound decBound adv false n
      (hct n) (hdec n),
    SymmetricCipher.eval_ccaOneTimeGame_constForgeExtension E ctBound decBound adv true n (hct n)
      (hdec n)]
  exact h n r _ (aeWithinQueries_simConstForgeCCA true ctBound decBound hadv)

/-- Any concrete `Game.WithinQueries` one-time CI bound `< 1` at `0` queries fails for
`constForgeExtension E` (refuting `0`-query `1CI`). -/
theorem not_ciOneTime_succWithin_constForgeExtension (E : SymmetricCipher)
    {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hlt : ε n 0 < 1) :
    ¬ Game.SuccWithin
      (fun adv m => ProbComp.eval ((SymmetricCipher.constForgeExtension E).ciOneTimeGame adv m))
      Game.WithinQueries ε := by
  refine Game.SuccWithin.not_of_lt n 0 (fun _ _ => pure [true])
    (OracleComp.IsCostBounded.pure _ 0) ?_
  rw [Game.succProbability_eq_one_iff.mpr
    (SymmetricCipher.eval_ciOneTimeGame_constForgeExtension_eq_pure_true E n)]
  exact hlt

end ConcreteSeparations

end Cslib.Crypto
