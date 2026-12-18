/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Encryption.Authenticated.Concrete
import CslibFrontier.Tactic.GameHop

/-!
# Query-bounded concrete security of real-or-ideal authenticated encryption

Query-bounded concrete counterparts of the equivalence between real-or-ideal authenticated
encryption (`aeRealGame` vs `aeIdealGame`) and chosen-ciphertext security (`ccaGame`) plus
ciphertext integrity (`ciGame`) in `CslibFrontier.Crypto.Computational.Encryption.RealIdealAE`.

Every transfer is stated over explicit encryption/decryption query budgets
(`Cslib.Crypto.AEWithinQueries` from `Authenticated.Reductions` and `Game.WithinQueries`). The
per-channel query counts of the reductions live next to the reductions in
`CslibFrontier.Crypto.Computational.Encryption.RealIdealAE`; they are bundled here into
`AEWithinQueries` budgets, so no statement takes a hypothesis about a constructed reduction.
The bounds are information-theoretic transfers: they are meaningful whenever the source bounds
are, e.g. for one-time or query-bounded constructions.

## Main results

* `Cslib.Crypto.realIdealAE_indistinguishableWithin_queries`: `INDCCA` and `CiphertextIntegrity`
  bounds give a real/ideal bound with loss `r.2` on the CI error.
* `Cslib.Crypto.cpa_indistinguishableWithin_queries`, `Cslib.Crypto.ci_succWithin_queries`,
  `Cslib.Crypto.cca_indistinguishableWithin_queries`: real/ideal bounds give `INDCPA`,
  `CiphertextIntegrity`, and `INDCCA` bounds.

The bundles `aeWithinQueries_aeToCCAAdversary`, `aeWithinQueries_cpaToAEAdversary`, and
`aeWithinQueries_ciToAEAdversary` state the `AEWithinQueries` budgets of the three reductions.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], §5.2.1
  (Definitions 5.2–5.4 and Theorem 5.5, pp. 151–153).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 9.1 and 9.2.2–9.2.3 (printed pp. 357–365).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped NNReal

/-! ### Query budgets of the reductions -/

/-- `aeToCCAAdversary` preserves `AEWithinQueries`. -/
theorem aeWithinQueries_aeToCCAAdversary (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    {adversary : CCAAdversary} {n : ℕ} {r : ℕ × ℕ}
    (h : AEWithinQueries n r adversary) :
    AEWithinQueries n r (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.1,
    SymmetricCipher.isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.2⟩

/-- `cpaToAEAdversary` satisfies `AEWithinQueries n (Qe, 0)` whenever `adversary` makes at most
`Qe` CPA queries. -/
theorem aeWithinQueries_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    {adversary : OracleDistinguisher} {n Qe : ℕ} (hq : (adversary n []).IsQueryBounded Qe) :
    AEWithinQueries n (Qe, 0) (SymmetricCipher.cpaToAEAdversary ctBound bit adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_cpaToAEAdversary ctBound bit [] hq,
    SymmetricCipher.isDecryptionQueryBounded_cpaToAEAdversary ctBound bit adversary n []⟩

/-- `ciToAEAdversary` satisfies `AEWithinQueries n (Qe, 1)` whenever `adversary` makes at most `Qe`
CI encryption queries. -/
theorem aeWithinQueries_ciToAEAdversary (ctBound : ℕ → ℕ)
    {adversary : CIAdversary} {n Qe : ℕ} (hq : (adversary n []).IsQueryBounded Qe) :
    AEWithinQueries n (Qe, 1) (SymmetricCipher.ciToAEAdversary ctBound adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_ciToAEAdversary ctBound [] hq,
    SymmetricCipher.isDecryptionQueryBounded_ciToAEAdversary ctBound adversary n []⟩

/-! ### Transfers -/

/-- Concrete `(Qe, Qd)` forward transfer from `INDCCA` and `CiphertextIntegrity` to `RealIdealAE`.
A `(Qe, Qd)` real/ideal adversary reduces to a `(Qe, Qd)` CCA adversary and `Qd` CI adversaries
making `Qe` queries each, one per decryption index. -/
theorem realIdealAE_indistinguishableWithin_queries
    (E : SymmetricCipher) {εCCA : ℕ → ℕ × ℕ → ℝ≥0} {εCI : ℕ → ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinQueries εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries (fun n r => εCCA n r + (r.2 : ℝ≥0) * εCI n r.1) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdecBound⟩ := E.exists_decryption_length_bound
  intro n r adversary hadv
  let B := SymmetricCipher.aeToCCAAdversary ctBound decBound adversary
  have hsum := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound (fun _ => r.2) B true n
    (SymmetricCipher.isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.2)
    (hctBound n)
  have hterm : ∀ j ∈ Finset.range r.2, (Game.succProbability (ProbComp.eval
      (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true B) n)) : ℝ) ≤
      εCI n r.1 := fun j _ => NNReal.coe_le_coe.mpr (hCI n r.1 _
    (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded ctBound j
      true B n [] (SymmetricCipher.isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound []
        hadv.1)))
  have hci : ∑ j ∈ Finset.range r.2, (Game.succProbability (ProbComp.eval
      (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true B) n)) : ℝ) ≤
      (r.2 : ℝ) * εCI n r.1 := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have htri : (Game.advantage (ProbComp.eval (E.aeRealGame adversary n))
      (ProbComp.eval (E.aeIdealGame adversary n)) : ℝ) ≤
      (Game.advantage (ProbComp.eval (E.ccaGame B false n))
        (ProbComp.eval (E.ccaGame B true n)) : ℝ) +
      ∑ j ∈ Finset.range r.2, (Game.succProbability (ProbComp.eval
        (E.ciGame (SymmetricCipher.ccaToCIAtIndexAdversary ctBound j true B) n)) : ℝ) := by
    rw [← E.eval_ccaGame_aeToCCAAdversary ctBound decBound adversary n (hctBound n) (hdecBound n),
      ← E.eval_ccaRejectGame_aeToCCAAdversary ctBound decBound adversary n (hctBound n)]
    game_trans [ProbComp.eval (E.ccaGame B true n)] using [le_rfl, hsum]
  exact_mod_cast htri.trans
    (add_le_add (NNReal.coe_le_coe.mpr (hCCA n r B (aeWithinQueries_aeToCCAAdversary ctBound
      decBound hadv))) hci)

/-- Concrete query-bounded `RealIdealAE → INDCPA` transfer (`(q, 0)` AE queries, `2 * εAE` loss). -/
theorem cpa_indistinguishableWithin_queries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.cpaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaGame adversary true n))
      Game.WithinQueries (fun n q => 2 * εAE n (q, 0)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n q adversary hq
  have hAE' := fun bit => hAE n (q, 0) _ (aeWithinQueries_cpaToAEAdversary ctBound bit hq)
  exact (E.advantage_cpaGame_le_aeRealGame_aeIdealGame ctBound adversary n (hctBound n)).trans
    ((add_le_add (hAE' false) (hAE' true)).trans_eq (two_mul _).symm)

/-- Concrete query-bounded `RealIdealAE → CiphertextIntegrity` transfer (`(q, 1)` AE queries). -/
theorem ci_succWithin_queries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      Game.WithinQueries (fun n q => εAE n (q, 1)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n q adversary hq
  rw [E.succProbability_ciGame_eq_advantage_aeRealGame_aeIdealGame ctBound adversary n (hctBound n)]
  exact hAE n (q, 1) _ (aeWithinQueries_ciToAEAdversary ctBound hq)

/-- Concrete query-bounded `RealIdealAE → INDCCA` transfer: a `(Qe, Qd)` CCA adversary loses
`2 * εAE n (Qe, 0)` for the CPA hop and `εAE n (Qe, 1)` per decryption index in each world. -/
theorem cca_indistinguishableWithin_queries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinQueries
      (fun n r => 2 * εAE n (r.1, 0) + 2 * (r.2 : ℝ≥0) * εAE n (r.1, 1)) :=
  (cca_indistinguishableWithin_queries_of_ae E (cpa_indistinguishableWithin_queries E hAE)
    (ci_succWithin_queries E hAE)).mono fun _ _ => le_rfl

end Cslib.Crypto
