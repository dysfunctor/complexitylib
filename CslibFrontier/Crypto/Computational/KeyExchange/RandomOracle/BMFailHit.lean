/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.AdaptiveEve
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BipartiteGraph

import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Ring

/-!
# One-Step Hitting Factorization for Failure Events

This module provides unified (`party : Bool`) turn-by-turn query-hitting factorizations for
`ROMKeyAgreement.execPrefix` and `fullPrefixLaw`, factored out toward the Barak–Mahmoody '09
failure bound tracked at https://github.com/cslib-community/cslib-frontier/issues/13735.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.activeTurnQueries`: distinct queries
  issued by `party` on the final turn of a `(k + 1)`-turn prefix.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.execPrefix_hit_eq`: decomposes the turn-`r`
  hitting event of `execPrefix P P.rounds` marginalized onto good pairs `(vA, vB)` into `party`
  step `roFirstQueryProb` weights.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.fiber_hit_of_execPrefix_eq`: averages any
  fixed-oracle hitting identity against `fullPrefixLaw` into sums against `realRunWithCacheProb`.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Prefix Truncation, Extension, and Turn-Log Helpers -/

/-- Truncating `extendRuns vA_k vB_k sp s' L` back by one turn recovers `(vA_k, vB_k)`. -/
private theorem extendRuns_truncate {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk : k + 1 ≤ P.rounds}
    (vA_k : PartyRun P false k (Nat.le_of_succ_le hk))
    (vB_k : PartyRun P true k (Nat.le_of_succ_le hk))
    (sp : Bool) (s' : P.partyState sp)
    (L : BoundedLog Query Digest (P.partyTurnBound sp ⟨k, hk⟩)) :
    (extendRuns vA_k vB_k sp s' L).1.truncate (Nat.le_succ k) hk = vA_k ∧
      (extendRuns vA_k vB_k sp s' L).2.truncate (Nat.le_succ k) hk = vB_k := by
  cases sp <;> simp [extendRuns, PartyRun.truncate_snoc]

/-- Queries issued by `party` on the final turn of a `(k + 1)`-turn prefix. -/
@[expose] def activeTurnQueries {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk1 : k + 1 ≤ P.rounds} (party : Bool) [DecidableEq Query]
    (vA : PartyRun P false (k + 1) hk1) (vB : PartyRun P true (k + 1) hk1) : Finset Query :=
  if party then roLogQueries (vB.log (Fin.last k)).entries
  else roLogQueries (vA.log (Fin.last k)).entries

/-- On `extendRuns vA_k vB_k party s' L`, `activeTurnQueries party` extracts `roLogQueries L`. -/
private theorem activeTurnQueries_extendRuns {P : ROMKeyAgreement Query Digest Msg Key}
    {k : ℕ} {hk1 : k + 1 ≤ P.rounds} (party : Bool) [DecidableEq Query]
    (vA_k : PartyRun P false k (Nat.le_of_succ_le hk1))
    (vB_k : PartyRun P true k (Nat.le_of_succ_le hk1))
    (s' : P.partyState party)
    (L : BoundedLog Query Digest (P.partyTurnBound party ⟨k, hk1⟩)) :
    activeTurnQueries party (extendRuns vA_k vB_k party s' L).1
        (extendRuns vA_k vB_k party s' L).2 =
      roLogQueries L.entries := by
  cases party <;> simp [activeTurnQueries, extendRuns, PartyRun.snoc, Fin.snoc_last]

/-! ### One-Step Hitting Factorization -/

/-- An event disjoint from `μ.support` has `toReal` probability `0`. -/
private theorem toOuterMeasure_toReal_eq_zero {α : Type*} (μ : PMF α) (s : Set α)
    (h : ∀ p ∈ μ.support, p ∉ s) : (μ.toOuterMeasure s).toReal = 0 := by
  rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (Set.disjoint_left.mpr h), ENNReal.toReal_zero]

/-- Unified fixed-oracle marginalization of a turn-`r` hit onto `(vA_k, vB_k)`. -/
theorem execPrefix_hit_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (party : Bool) (r : Fin P.rounds) (hsp : P.speaker r = party) (hb1 : P.stepBound r ≤ 1)
    (H : Query → Digest) (T_k : Fin r.val → Msg) (E : ROCache Query Digest) :
    open scoped Classical in
    let hk := Nat.le_of_lt r.isLt
    let S := fun (vA : PartyRun P false r.val hk) (vB : PartyRun P true r.val hk) =>
      if party then vA.queries \ roCacheDom E else vB.queries \ roCacheDom E
    (∑ T : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
      ∑ vB : PartyRun P true P.rounds le_rfl,
        if truncateTranscript hk T = T_k ∧
            ¬ HasIntersection (vA.truncate hk le_rfl).queries
              (vB.truncate hk le_rfl).queries (roCacheDom E) ∧
            (∃ q ∈ activeTurnQueries party (vA.truncate r.isLt le_rfl)
              (vB.truncate r.isLt le_rfl),
              q ∈ S (vA.truncate hk le_rfl) (vB.truncate hk le_rfl)) then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
    ∑ vA : PartyRun P false r.val hk, ∑ vB : PartyRun P true r.val hk,
      if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
        (execPrefix P r.val hk H (T_k, vA, vB)).toReal *
          ∑ q ∈ S vA vB, (roFirstQueryProb (P.partyStep party r
            (activeState vA vB party) (List.ofFn T_k)) q).toReal
      else 0 := by
  classical
  subst hsp
  intro hk S
  let A : Set ((Fin (r.val + 1) → Msg) ×
      PartyRun P false (r.val + 1) r.isLt × PartyRun P true (r.val + 1) r.isLt) :=
    {y | Fin.init y.1 = T_k ∧
      ¬ HasIntersection (y.2.1.truncate (Nat.le_succ r.val) r.isLt).queries
          (y.2.2.truncate (Nat.le_succ r.val) r.isLt).queries (roCacheDom E) ∧
      ∃ q ∈ activeTurnQueries (P.speaker r) y.2.1 y.2.2,
        q ∈ S (y.2.1.truncate (Nat.le_succ r.val) r.isLt)
          (y.2.2.truncate (Nat.le_succ r.val) r.isLt)}
  trans ((execPrefix P (r.val + 1) r.isLt H).toOuterMeasure A).toReal
  · rw [← map_truncate_execPrefix P r.isLt le_rfl H, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]
    congr 1
  · rw [execPrefix, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
    simp_rw [Fintype.sum_prod_type, ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
    rw [Finset.sum_eq_single T_k _ (fun h => absurd (Finset.mem_univ _) h)]
    · refine Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => ?_
      by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
      · simp only [hG, not_true_eq_false, ↓reduceIte]
        exact mul_eq_zero_of_right _ (toOuterMeasure_toReal_eq_zero _ _ fun _ _ hp =>
          absurd hG (by simpa [A, extendRuns_truncate] using hp.2.1))
      · have hstepB : (P.partyStep (P.speaker r) r (activeState vA vB (P.speaker r))
            (List.ofFn T_k)).IsQueryBounded (P.stepBound r) := by
          cases hsp' : P.speaker r with
          | false => exact P.aliceStep_bounded r _ _ hsp'
          | true => exact P.bobStep_bounded r _ _ hsp'
        simp only [hG, not_false_eq_true, ↓reduceIte]
        congr 1
        rw [← eval_runLog_hit_toReal_of_isQueryBounded_le_one H hstepB hb1 (S vA vB)]
        congr 1
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun p => ?_
        by_cases hmem : p ∈ (ProbComp.eval ((P.partyStep (P.speaker r) r
            (activeState vA vB (P.speaker r)) (List.ofFn T_k)).runLog
            fun q => pure (H q))).support
        · have hlen : p.2.length ≤ P.partyTurnBound (P.speaker r) r := by
            simpa [partyTurnBound] using hstepB.length_runLog_le _ _ hmem
          simp [Set.indicator_apply, A, Fin.init_snoc, extendRuns_truncate,
            activeTurnQueries_extendRuns, hlen, hG]
        · simp [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr hmem]
    · exact fun yT _ hne => Finset.sum_eq_zero fun vA _ => Finset.sum_eq_zero fun vB _ =>
        mul_eq_zero_of_right _ (toOuterMeasure_toReal_eq_zero _ _ fun _ _ hp =>
          hne (by simpa [A, Fin.init_snoc] using hp.1))

/-- Pull `(PMF.uniformOfFintype (Query → Digest) H).toReal` out of a fixed-oracle sum. -/
private theorem fullPrefixLaw_fixed_oracle_pull (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (H : Query → Digest)
    (Q : (Fin P.rounds → Msg) → PartyRun P false P.rounds le_rfl →
      PartyRun P true P.rounds le_rfl → Prop)
    [∀ T vA vB, Decidable (Q T vA vB)] :
    (∑ T, ∑ vA, ∑ vB, if Q T vA vB then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0) =
      (PMF.uniformOfFintype (Query → Digest) H).toReal *
        ∑ T, ∑ vA, ∑ vB, if Q T vA vB then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0 := by
  simp_rw [Finset.mul_sum, fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply,
    ENNReal.toReal_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

open scoped Classical in
/-- Lift a fixed-oracle turn-`r` hitting identity to an expectation over `fullPrefixLaw`. -/
theorem fiber_hit_of_execPrefix_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (T_k : Fin r.val → Msg) (E : ROCache Query Digest)
    (Q : PartyRun P false P.rounds le_rfl → PartyRun P true P.rounds le_rfl → Prop)
    (f : PartyRun P false r.val (Nat.le_of_lt r.isLt) →
      PartyRun P true r.val (Nat.le_of_lt r.isLt) → ℝ)
    (hExec : ∀ H : Query → Digest,
      (∑ T : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
        ∑ vB : PartyRun P true P.rounds le_rfl,
          if truncateTranscript (Nat.le_of_lt r.isLt) T = T_k ∧
              ¬ HasIntersection (vA.truncate (Nat.le_of_lt r.isLt) le_rfl).queries
                (vB.truncate (Nat.le_of_lt r.isLt) le_rfl).queries (roCacheDom E) ∧ Q vA vB then
            (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
      ∑ vA : PartyRun P false r.val (Nat.le_of_lt r.isLt),
        ∑ vB : PartyRun P true r.val (Nat.le_of_lt r.isLt),
          if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
            (execPrefix P r.val (Nat.le_of_lt r.isLt) H (T_k, vA, vB)).toReal * f vA vB else 0) :
    let hk := Nat.le_of_lt r.isLt
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
          ¬ HasIntersection (vA.truncate hk le_rfl).queries
            (vB.truncate hk le_rfl).queries (roCacheDom E) ∧ Q vA vB then
        (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) =
    ∑ vA : PartyRun P false r.val hk, ∑ vB : PartyRun P true r.val hk,
      if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
        realRunWithCacheProb P r.val hk E T_k vA vB * f vA vB else 0 := by
  intro hk
  simp only [Fintype.sum_prod_type]
  have hH (H : Query → Digest) :
      (∑ T, ∑ vA, ∑ vB, if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧
          ¬ HasIntersection (vA.truncate hk le_rfl).queries
            (vB.truncate hk le_rfl).queries (roCacheDom E) ∧ Q vA vB then
        (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0) =
      ∑ vA : PartyRun P false r.val hk, ∑ vB : PartyRun P true r.val hk,
        if ¬ HasIntersection vA.queries vB.queries (roCacheDom E) then
          (if roAgreesCache H E then (PMF.uniformOfFintype (Query → Digest) H).toReal *
            (execPrefix P r.val hk H (T_k, vA, vB)).toReal else 0) * f vA vB else 0 := by
    by_cases hAg : roAgreesCache H E
    · simp only [hAg, true_and, ↓reduceIte]
      rw [fullPrefixLaw_fixed_oracle_pull P H, hExec H, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring)
    · simp [hAg]
  rw [Finset.sum_congr rfl fun H _ => (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      dsimp only).trans (hH H),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun vA _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun vB _ => ?_)
  by_cases hG : HasIntersection vA.queries vB.queries (roCacheDom E)
  · simp [hG]
  · simp only [hG, not_false_eq_true, ↓reduceIte, ← Finset.sum_mul]
    congr 1
    rw [realRunWithCacheProb_eq_sum_H]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
