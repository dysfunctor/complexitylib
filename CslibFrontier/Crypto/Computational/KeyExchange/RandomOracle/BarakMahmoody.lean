/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMFailBound
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMTruncated

import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.HeavyQuery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Barak–Mahmoody Seminormal Key-Recovery and Query-Bounded Attack in the ROM

This module proves the **seminormal-form intermediate step** toward the Barak–Mahmoody '09
arbitrary-round random-oracle key-exchange separation tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735. Every main theorem here assumes
`P.IsSeminormal` (`∀ r : Fin P.rounds, P.stepBound r ≤ 1`), corresponding to the seminormal-form
analysis step rather than the general arbitrary-round separation theorem:

## Main results

* **Seminormal Key-Recovery Inequalities (`barakMahmoody_seminormal_success_ge`,
  `barakMahmoody_seminormal_success_ge_six`)**:
  `Pr[k_E = k_B] ≥ P.agreementProb - 2 * η / (1 - 2 * η) ^ 2 - 2 * η` where
  `η = P.totalBudget * δ`, and `Pr[k_E = k_B] ≥ P.agreementProb - 6 * P.totalBudget * δ` whenever
  `P.totalBudget * δ ≤ 1 / 8`.
* **Seminormal Query-Bounded Attack (`barakMahmoody_seminormal_attack`)**:
  Markov truncation of `bmHeavyQueryEve` at `Q_max = ⌈48 * q ^ 2 / ε ^ 2⌉` produces an explicit
  strictly `ProbOracleComp.IsQueryBounded Q_max` eavesdropper `bmTruncatedOracleComp` outputting
  a query cache `E'` such that offline posterior key sampling (`alicePosteriorKeyProb`) achieves
  `Pr[k_E = k_B] ≥ P.agreementProb - ε` for `0 < ε ≤ 1`.

## Remaining Gaps on Issue #13735

This module does not yet establish the general arbitrary-round non-seminormal theorem from
`[BarakMahmoody2009]`; remaining gaps tracked under issue #13735 are:
* an arbitrary-to-seminormal protocol compiler (`toSeminormal`) splitting multi-query turns into
  single-query sub-turns,
* the general arbitrary-round separation theorem lifted through `toSeminormal`,
* concrete Merkle Puzzles instantiation (with `stepBound r = N > 1`), and
* primary-source theorem-locator verification and `CslibFrontierResults/Entries/` registration.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal

variable {Query Digest Msg Key : Type}

/-! ### Per-Fiber Key-Recovery Inequalities -/

/-- Independent-intersection fiber bound on any valid non-aborted final fiber `(T, E, false)`. -/
private theorem barakMahmoody_indep_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 ≤ δ)
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : bmValid P δ T P.rounds le_rfl E false) :
    open scoped Classical in
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      indepIntersectionCondProb P E T vB) ≤
    2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  obtain ⟨hG_nn, hG_le⟩ := bmPrefixGoodProb_bounds P P.rounds le_rfl E T
  have hZ_eq : (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * (1 : ℝ)) =
      realPrefixCacheProb P P.rounds le_rfl E T := by
    rw [← prefix_fiber_eq_realRun_sum P P.rounds le_rfl T E _, realPrefixCacheProb]
    exact Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by dsimp only; split_ifs <;> simp
  by_cases hR0 : P.rounds = 0
  · refine le_trans (le_of_eq <| by simp [indepIntersectionCondProb, HasIntersection,
        PartyRun.queries, PartyRun.allLog, roLogQueries, hR0])
      (mul_nonneg (by positivity) (hG_nn.trans hG_le))
  · let H0 : Query → Digest := fun q => (E q).getD (Classical.choice inferInstance)
    have hst0 := (bmPrefixState_eq_iff P δ H0 T P.rounds le_rfl E false).mpr
      ⟨hv, fun q d hq => by simp [H0, hq]⟩
    have hnh := bmPrefixState_not_ab_no_heavy P δ H0 T P.rounds (Nat.pos_of_ne_zero hR0) le_rfl
      (congrArg Prod.snd hst0)
    rw [hst0, show truncateTranscript le_rfl T = T from funext fun _ => rfl] at hnh
    by_cases hpos : 0 < bmPrefixGoodProb P P.rounds le_rfl E T
    · refine (Finset.sum_le_sum fun vA _ => Finset.sum_le_sum fun vB _ =>
        mul_le_mul_of_nonneg_left (bmGood_indepIntersection_le P E T δ hδ hpos hnh.2 vB)
          ENNReal.toReal_nonneg).trans_eq ?_
      rw [← hZ_eq]
      simp_rw [Finset.mul_sum, mul_one, mul_comm (2 * ((P.totalBudget : ℝ) * δ))]
      rfl
    · have hC0 : realPrefixCacheProb P P.rounds le_rfl E T = 0 := by
        linarith [hG_nn, hnh.1, not_lt.mp hpos]
      have h2 (vA vB) : realRunWithCacheProb P P.rounds le_rfl E T vA vB = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun (p : _ × _) _ =>
            (ENNReal.toReal_nonneg : 0 ≤ realRunWithCacheProb P P.rounds le_rfl E T p.1 p.2)).mp
          ((Fintype.sum_prod_type' _).trans (by simpa only [mul_one] using hZ_eq.trans hC0))
          (vA, vB) (mem_univ _)
      simp [h2, hC0]

/-- Real intersection on a valid non-aborted final fiber `(T, E, false)` implies `BMFail`. -/
private theorem bmFail_of_valid_fiber_inter (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : bmValid P δ T P.rounds le_rfl E false)
    (H : Query → Digest) (T' : Fin P.rounds → Msg)
    (vA : PartyRun P false P.rounds le_rfl) (vB : PartyRun P true P.rounds le_rfl)
    (h : roAgreesCache H E ∧ truncateTranscript le_rfl T' = T)
    (h1 : HasIntersection (vA.truncate le_rfl le_rfl).queries
      (vB.truncate le_rfl le_rfl).queries (roCacheDom E)) :
    BMFail P δ (H, T', vA, vB) := by
  obtain ⟨hAg, hT'⟩ := h
  obtain rfl : T' = T := funext (congrFun hT')
  have hst : bmPrefixState P δ H T' P.rounds le_rfl = (E, false) :=
    (bmPrefixState_eq_iff P δ H T' P.rounds le_rfl E false).mpr ⟨hv, hAg⟩
  refine not_good_imp_bmFailPrefix P δ (H, T', vA, vB) P.rounds le_rfl E
    (fun j hj => ?_) (fun j hj => ?_) h1
  · by_contra hne
    have htr := bmPrefixState_ab_mono P δ H T' (Nat.le_of_lt hj) le_rfl
      (Bool.eq_true_of_not_eq_false hne)
    rw [hst] at htr
    cases htr
  · exact (bmPrefixState_dom_mono P δ H T' (Nat.le_of_lt hj) le_rfl).trans (hst ▸ Subset.rfl)

/-- Reindex a full-round `(T, E)` fiber sum of a function of `(T, vA, vB)` onto
`realRunWithCacheProb`. -/
private theorem full_fiber_sum_eq_realRun (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (f : (Fin P.rounds → Msg) →
      PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T', vA, vB) := x
      if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T then
        (fullPrefixLaw P P.rounds le_rfl x).toReal * f T' vA vB else 0) =
      ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB * f T vA vB := by
  classical
  refine (Finset.sum_congr rfl fun ⟨H, T', vA, vB⟩ _ => ?_).trans
    (prefix_fiber_eq_realRun_sum P P.rounds le_rfl T E (fun vA vB => f T vA vB))
  dsimp only
  by_cases h : roAgreesCache H E ∧ truncateTranscript le_rfl T' = T
  · have hT : T' = T := funext fun i => congrFun h.2 i
    have hA : vA.truncate le_rfl le_rfl = vA := by cases vA; rfl
    have hB : vB.truncate le_rfl le_rfl = vB := by cases vB; rfl
    simp [h, hT, hA, hB]
  · simp [h]

/-- Unified per-fiber recovery inequality covering both `ab = false` and `ab = true`. -/
private theorem barakMahmoody_agree_fiber (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest) (ab : Bool)
    (hv : ab = false →
      ∃ T', truncateTranscript le_rfl T' = T ∧ bmValid P δ T' P.rounds le_rfl E false) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T', vA, vB) := x
      if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T then
        (μ x).toReal * (if P.aliceKey vA.lastState (List.ofFn T') =
          P.bobKey vB.lastState (List.ofFn T') then 1 else 0) else 0) ≤
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T', _, vB) := x
      if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T then
        (μ x).toReal * alicePosteriorKeyProb P E T'
          (P.bobKey vB.lastState (List.ofFn T')) else 0) +
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T', _, _) := x
      if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T then
        if ab = true then (μ x).toReal else 0 else 0) +
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T', _, _) := x
      if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T then
        if BMFail P δ x ∧ ab = false then (μ x).toReal else 0 else 0) +
    2 * ((P.totalBudget : ℝ) * δ) * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  intro μ
  cases ab
  · obtain ⟨T', hT', hv'⟩ := hv rfl
    have hvf : bmValid P δ T P.rounds le_rfl E false := (funext fun i => congrFun hT' i) ▸ hv'
    dsimp only [μ]
    rw [full_fiber_sum_eq_realRun P T E fun T' vA vB =>
        if P.aliceKey vA.lastState (List.ofFn T') = P.bobKey vB.lastState (List.ofFn T')
        then 1 else 0,
      full_fiber_sum_eq_realRun P T E fun T' _ vB =>
        alicePosteriorKeyProb P E T' (P.bobKey vB.lastState (List.ofFn T'))]
    simp only [Bool.false_eq_true, ↓reduceIte, ite_self, Finset.sum_const_zero, add_zero,
      and_true]
    refine (eve_fiber_recovery_le P T E).trans (add_le_add (add_le_add le_rfl ?_)
      (barakMahmoody_indep_fiber_le P δ hδ T E hvf))
    rw [← prefix_fiber_eq_realRun_sum P P.rounds le_rfl T E _]
    refine Finset.sum_le_sum fun ⟨H, T', vA, vB⟩ _ => ?_
    dsimp only
    split_ifs with h h1 hf <;> simp only [mul_one, mul_zero, le_refl, ENNReal.toReal_nonneg]
    exact absurd (bmFail_of_valid_fiber_inter P δ T E hvf H T' vA vB h h1) hf
  · simp only [↓reduceIte, Bool.true_eq_false, and_false, ite_self, Finset.sum_const_zero,
      add_zero]
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun ⟨_, T', _, _⟩ _ => by
        dsimp only; split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg
          (alicePosteriorKeyProb_bounds P E T' _).1; exact le_rfl])
      (Finset.sum_le_sum fun ⟨_, _, _, _⟩ _ => by
        dsimp only; split_ifs <;> simp [ENNReal.toReal_nonneg]))
      (mul_nonneg (by positivity) ((bmPrefixGoodProb_bounds P P.rounds le_rfl E T).1.trans
        (bmPrefixGoodProb_bounds P P.rounds le_rfl E T).2))

/-- Partitioned agreement bound summing `barakMahmoody_agree_fiber` over all `(T, E, ab)`. -/
private theorem barakMahmoody_agree_partition_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key] (δ : ℝ) (hδ : 0 ≤ δ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (_, T, vA, vB) := x
      (μ x).toReal * (if P.aliceKey vA.lastState (List.ofFn T) =
        P.bobKey vB.lastState (List.ofFn T) then 1 else 0)) ≤
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, vB) := x
        (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
          (P.bobKey vB.lastState (List.ofFn T))) +
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        if (bmPrefixState P δ H T P.rounds le_rfl).2 = true then (μ x).toReal else 0) +
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        if BMFail P δ x ∧ (bmPrefixState P δ H T P.rounds le_rfl).2 = false then
          (μ x).toReal else 0) + 2 * ((P.totalBudget : ℝ) * δ) := by
  classical
  intro μ
  have hpA := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun _ T _ _ vA vB =>
    if P.aliceKey vA.lastState (List.ofFn T) = P.bobKey vB.lastState (List.ofFn T) then 1 else 0)
  have hpE := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun _ T E _ _ vB =>
    alicePosteriorKeyProb P E T (P.bobKey vB.lastState (List.ofFn T)))
  have hpAb := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun _ _ _ ab _ _ =>
    if ab = true then 1 else 0)
  have hpFN := bmPrefix_fiber_partition P δ P.rounds le_rfl (fun H T _ ab vA vB =>
    if BMFail P δ (H, T, vA, vB) ∧ ab = false then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at hpAb hpFN
  dsimp only [bmHeavyQueryEve, μ] at hpA hpE hpAb hpFN ⊢
  rw [← bmValid_prefix_const_prob_sum P δ (2 * ((P.totalBudget : ℝ) * δ)) P.rounds le_rfl,
    hpA, hpE, hpAb, hpFN]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun E _ =>
    Finset.sum_le_sum fun ab _ => ?_
  by_cases hex : ∃ T', truncateTranscript le_rfl T' = T ∧ bmValid P δ T' P.rounds le_rfl E ab
  · simp only [hex, ↓reduceIte]
    convert barakMahmoody_agree_fiber P δ hδ T E ab fun hab => hab ▸ hex
  · simp [hex]

/-! ### Main Theorems: Seminormal Key-Recovery Bound and `O(q^2 / ε^2)`-Query Attack -/

open scoped Classical in
/-- **Barak–Mahmoody Key-Recovery Inequality for Seminormal Protocols** (intermediate step toward
issue #13735; `[BarakMahmoody2009]`): assuming `P.IsSeminormal` and `η = P.totalBudget * δ` with
`2 * η < 1`, `Pr[k_E = k_B] ≥ P.agreementProb - 2 * η / (1 - 2 * η) ^ 2 - 2 * η`. Does not
include the general arbitrary-round reduction (`toSeminormal`). -/
theorem barakMahmoody_seminormal_success_ge (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ) (hη : 2 * ((P.totalBudget : ℝ) * δ) < 1) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let η := (P.totalBudget : ℝ) * δ
    let prEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
        (P.bobKey vB.lastState (List.ofFn T))
    prEve ≥ P.agreementProb - 2 * η / (1 - 2 * η) ^ 2 - 2 * η := by
  intro μ η prEve
  have hpartSum := barakMahmoody_agree_partition_le P δ hδ
  let failSum (b : Bool) : ℝ := ∑ x,
    if BMFail P δ x ∧ (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = b then (μ x).toReal else 0
  have hab' : (1 / 2 : ℝ) * (∑ x, if (bmPrefixState P δ x.1 x.2.1 P.rounds le_rfl).2 = true then
      (μ x).toReal else 0) ≤ failSum true := bmHeavyQueryEve_abort_le P δ P.rounds le_rfl
  have hfail := bmHeavyQueryEve_fail_le P hsemi δ hδ hη
  have hbound : 2 * failSum true + failSum false ≤
      2 * ∑ x, if BMFail P δ x then (μ x).toReal else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => by
      dsimp only; cases (bmPrefixState P δ H T P.rounds le_rfl).2 <;>
        by_cases h : BMFail P δ (H, T, vA, vB) <;> simp [h, two_mul, ENNReal.toReal_nonneg]
  have hmul2 : 2 * (η / (1 - 2 * η) ^ 2) = 2 * η / (1 - 2 * η) ^ 2 := by ring
  dsimp only [μ, η, prEve, failSum] at hpartSum hab' hfail hbound hmul2 ⊢
  have h1 : P.agreementProb ≤ _ :=
    (show P.agreementProb = _ from agreementProb_eq_fullPrefixLaw_sum P).symm ▸ hpartSum
  linarith

/-- Linearized seminormal key-recovery bound (intermediate step toward issue #13735): for
`P.IsSeminormal` and `P.totalBudget * δ ≤ 1 / 8`,
`Pr[k_E = k_B] ≥ P.agreementProb - 6 * P.totalBudget * δ`. -/
theorem barakMahmoody_seminormal_success_ge_six (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (δ : ℝ) (hδ : 0 ≤ δ)
    (hη8 : (P.totalBudget : ℝ) * δ ≤ 1 / 8) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal * alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
        (P.bobKey vB.lastState (List.ofFn T))
    prEve ≥ P.agreementProb - 6 * ((P.totalBudget : ℝ) * δ) := by
  intro μ prEve
  let η := (P.totalBudget : ℝ) * δ
  have hη0 : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) hδ
  have hbase := barakMahmoody_seminormal_success_ge P hsemi δ hδ (by linarith)
  dsimp only at hbase
  have hsq : (1 / 2 : ℝ) ≤ (1 - 2 * η) ^ 2 := by nlinarith
  have hdiv : 2 * η / (1 - 2 * η) ^ 2 ≤ 4 * η := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Barak–Mahmoody Seminormal `O(q^2 / ε^2)`-Query Attack** (intermediate step toward
issue #13735; `[BarakMahmoody2009]`): for any seminormal ROM key-agreement protocol `P` with
`q = P.totalBudget > 0` and any `0 < ε ≤ 1`, setting `δ = ε / (12 * q)` and
`Q_max = ⌈48 * q ^ 2 / ε ^ 2⌉` yields an explicit strictly `ProbOracleComp.IsQueryBounded Q_max`
eavesdropper `bmTruncatedOracleComp` outputting a query cache `E'` such that offline posterior key
sampling (`alicePosteriorKeyProb`) achieves `Pr[k_E = k_B] ≥ P.agreementProb - ε`. Does not include
the general arbitrary-round reduction (`toSeminormal`). -/
theorem barakMahmoody_seminormal_attack (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hsemi : P.IsSeminormal) (hq : 0 < P.totalBudget)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    open scoped Classical in
    let δ := ε / (12 * (P.totalBudget : ℝ))
    let Q_max := Nat.ceil (48 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2)
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prTruncEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache Query Digest,
          (((ProbComp.eval ((bmTruncatedOracleComp P δ T Q_max).runLog
            fun q => pure (H q))).map Prod.fst) E').toReal *
            alicePosteriorKeyProb P E' T (P.bobKey vB.lastState (List.ofFn T))
    (∀ T, (bmTruncatedOracleComp P δ T Q_max).IsQueryBounded Q_max) ∧
      prTruncEve ≥ P.agreementProb - ε := by
  classical
  intro δ Q_max μ prTruncEve
  refine ⟨fun T => bmTruncatedOracleComp_isQueryBounded P δ T Q_max, ?_⟩
  have hqR : (0 : ℝ) < P.totalBudget := Nat.cast_pos.mpr hq
  have hδ : 0 < δ := div_pos hε0 (by positivity)
  have hη : (P.totalBudget : ℝ) * δ = ε / 12 := by simp only [δ]; field_simp
  have hQ_ge : 48 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 ≤ (Q_max : ℝ) := Nat.le_ceil _
  have hQ_pos : 0 < Q_max := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hQ_ge)
  have hsucc := barakMahmoody_seminormal_success_ge_six P hsemi δ hδ.le (by linarith)
  dsimp only at hsucc
  rw [hη] at hsucc
  have htail : _ ≤ ε / 2 := (eveCache_markov_tail P
      (fun H T => (bmHeavyQueryEve P δ H T).1) Q_max hQ_pos _
      (bmHeavyQueryEve_expected_queries_le P δ hδ)).trans (by
    rw [div_div, div_le_iff₀ (mul_pos hδ (Nat.cast_pos.mpr hQ_pos))]
    have h1 : 2 * (P.totalBudget : ℝ) / (ε / 2) =
        48 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 * δ := by
      simp only [δ]; field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right hQ_ge hδ.le
    have h3 : 2 * (P.totalBudget : ℝ) ≤ (ε / 2) * ((Q_max : ℝ) * δ) := by
      rw [← div_le_iff₀' (by positivity : (0 : ℝ) < ε / 2)]; linarith
    linarith)
  have hdiff := truncated_eve_recovery_loss_le P (fun H T => (bmHeavyQueryEve P δ H T).1)
    (fun T => bmTruncatedOracleComp P δ T Q_max) Q_max
    (fun H T hfit => bmTruncatedOracleComp_eq_of_card_le P δ H T Q_max hfit)
  have hsingle : (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        (((ProbComp.eval ((bmTruncatedOracleComp P δ T Q_max).runLog
          fun q => pure (H q))).map Prod.fst) (bmHeavyQueryEve P δ H T).1).toReal *
          alicePosteriorKeyProb P (bmHeavyQueryEve P δ H T).1 T
            (P.bobKey vB.lastState (List.ofFn T))) ≤ prTruncEve := by
    dsimp only [prTruncEve]
    refine Finset.sum_le_sum fun ⟨H, T, _, vB⟩ _ => ?_
    dsimp only
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun E' _ =>
      mul_nonneg ENNReal.toReal_nonneg (alicePosteriorKeyProb_bounds P E' T _).1)
      (Finset.mem_univ (bmHeavyQueryEve P δ H T).1)) ENNReal.toReal_nonneg
  dsimp only [μ] at hdiff hsingle
  linarith

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate 2-turn seminormal `ROMKeyAgreement` over `Fin 4 → Bool`: Alice speaks on turn
`0` (querying `0`), Bob speaks on turn `1` (querying `1`), and both keys equal `H 0 ^^ H 1`. -/
private abbrev bmWitnessROKA : ROMKeyAgreement (Fin 4) Bool Bool Bool where
  rounds := 2
  speaker r := if r.val = 0 then false else true
  StateA := Bool
  StateB := Bool
  initA := false
  initB := false
  aliceStep _ _ _ := ProbOracleComp.query 0 >>= fun d => pure (d, d)
  bobStep _ _ _ := ProbOracleComp.query 1 >>= fun d => pure (d, d)
  aliceKey sA tr := xor sA (tr.getD 1 false)
  bobKey sB tr := xor (tr.getD 0 false) sB
  stepBound _ := 1
  aliceStep_bounded _ _ _ _ := by
    simpa using (ProbOracleComp.IsQueryBounded.query
      (spec := ROSpec (Fin 4) Bool) 0).bind fun d => OracleComp.IsCostBounded.pure (d, d) 0
  bobStep_bounded _ _ _ _ := by
    simpa using (ProbOracleComp.IsQueryBounded.query
      (spec := ROSpec (Fin 4) Bool) 1).bind fun d => OracleComp.IsCostBounded.pure (d, d) 0

/-- Concrete non-vacuity witness for `barakMahmoody_seminormal_attack` (`rounds = 2`,
`q = 2`, `ε = 1 / 4`, `Q_max = 3072`): both parties speak, keys depend non-trivially on oracle
outputs `H 0` and `H 1`, and recovery `≥ 3 / 4` strictly beats `1 / 2` random guessing. -/
private example :
    let δ := (1 / 4 : ℝ) / (12 * (bmWitnessROKA.totalBudget : ℝ))
    let Q_max := Nat.ceil (48 * (bmWitnessROKA.totalBudget : ℝ) ^ 2 / (1 / 4 : ℝ) ^ 2)
    let μ := bmWitnessROKA.fullPrefixLaw bmWitnessROKA.rounds le_rfl
    Q_max = 3072 ∧
    (∀ T, (bmWitnessROKA.bmTruncatedOracleComp δ T Q_max).IsQueryBounded Q_max) ∧
    (∑ x : (Fin 4 → Bool) × (Fin 2 → Bool) ×
        bmWitnessROKA.PartyRun false 2 le_rfl × bmWitnessROKA.PartyRun true 2 le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache (Fin 4) Bool,
          (((ProbComp.eval ((bmWitnessROKA.bmTruncatedOracleComp δ T Q_max).runLog
            fun q => pure (H q))).map Prod.fst) E').toReal *
            bmWitnessROKA.alicePosteriorKeyProb E' T
              (bmWitnessROKA.bobKey vB.lastState (List.ofFn T))) ≥ 3 / 4 := by
  intro δ Q_max μ
  have hbud : bmWitnessROKA.totalBudget = 2 := by decide
  have hbudR : (bmWitnessROKA.totalBudget : ℝ) = 2 := by exact_mod_cast hbud
  have hQ : Q_max = 3072 := by simp only [Q_max, hbudR]; norm_num
  have hagree : bmWitnessROKA.agreementProb = 1 :=
    (bmWitnessROKA.toKeyExchange_correct_iff).mp fun _ _ hmem => by
      simp only [toKeyExchange, jointFullLaw, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨T, vA, vB⟩, ⟨H, _, hstep2⟩, rfl⟩
      rw [execPrefix] at hstep2
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep2
      rcases hstep2 with ⟨⟨T1, vA1, vB1⟩, hstep1, ⟨⟨m2, sB2⟩, raw2⟩, hrun2, heq2⟩
      rw [execPrefix] at hstep1
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep1
      rcases hstep1 with ⟨⟨T0, vA0, vB0⟩, hstep0, ⟨⟨m1, sA1⟩, raw1⟩, hrun1, heq1⟩
      rw [execPrefix, PMF.mem_support_pure_iff] at hstep0
      rcases Prod.mk.inj heq2 with ⟨rfl, heq2'⟩
      rcases Prod.mk.inj heq2' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq1'⟩
      rcases Prod.mk.inj heq1' with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hstep0 with ⟨rfl, hstep0'⟩
      rcases Prod.mk.inj hstep0' with ⟨rfl, rfl⟩
      have hr1 : ((m1, sA1), raw1) ∈
          (ProbComp.eval ((ProbOracleComp.query (0 : Fin 4) >>= fun d =>
            pure (d, d)).runLog fun q => pure (H q))).support := hrun1
      have hr2 : ((m2, sB2), raw2) ∈
          (ProbComp.eval ((ProbOracleComp.query (1 : Fin 4) >>= fun d =>
            pure (d, d)).runLog fun q => pure (H q))).support := hrun2
      rw [eval_runLog_query_bind, eval_runLog_pure, PMF.mem_support_map_iff] at hr1 hr2
      simp only [PMF.mem_support_pure_iff] at hr1 hr2
      rcases hr1 with ⟨_, rfl, hrun1⟩
      rcases Prod.mk.inj hrun1 with ⟨hm1, _⟩
      rcases Prod.mk.inj hm1 with ⟨rfl, rfl⟩
      rcases hr2 with ⟨_, rfl, hrun2⟩
      rcases Prod.mk.inj hrun2 with ⟨hm2, _⟩
      rcases Prod.mk.inj hm2 with ⟨rfl, rfl⟩
      simp [bmWitnessROKA, PartyRun.lastState, PartyRun.snoc, Fin.snoc]
  have ⟨hb, hrec⟩ := bmWitnessROKA.barakMahmoody_seminormal_attack (fun _ => le_rfl) (by decide)
    (1 / 4) (by norm_num) (by norm_num)
  dsimp only [δ, Q_max, μ] at hrec ⊢
  rw [hagree] at hrec
  exact ⟨hQ, hb, by linarith⟩

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
