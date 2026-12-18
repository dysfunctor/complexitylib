/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMState

/-!
# Strict `IsQueryBounded` Realization of `bmHeavyQueryEve`

This module defines `bmTruncatedOracleComp P δ T Q_max`, an explicit
`ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest)` as an unregistered intermediate step
toward the roadmap tracked at https://github.com/cslib-community/cslib-frontier/issues/13735 that:

1. Satisfies strict worst-case query complexity `ProbOracleComp.IsQueryBounded Q_max`
   (`bmTruncatedOracleComp_isQueryBounded`).
2. Reproduces the exact untruncated cache `(bmHeavyQueryEve P δ H T).1` with probability `1`
   whenever `|(bmHeavyQueryEve P δ H T).1| ≤ Q_max` (`bmTruncatedOracleComp_eq_of_card_le`).

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmTruncatedOracleComp`: budget-capped
  `ProbOracleComp` realization of `bmHeavyQueryEve`.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmTruncatedOracleComp_isQueryBounded`:
  strict `ProbOracleComp.IsQueryBounded Q_max` certification.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.bmTruncatedOracleComp_eq_of_card_le`:
  exact agreement with `(bmHeavyQueryEve P δ H T).1` when the untruncated cache fits in `Q_max`.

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

/-! ### Budget-Capped Stop-on-Red `ProbOracleComp` -/

/-- Multi-round truncated oracle computation implementing `bmPrefixState` within budget `Q_max`. -/
private noncomputable def bmTruncatedPrefixComp (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    (k : ℕ) → k ≤ P.rounds →
      ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest × Bool × ℕ)
  | 0, _ => pure (fun _ => none, false, Q_max)
  | k + 1, hk =>
      bmTruncatedPrefixComp P δ T Q_max k (Nat.le_of_succ_le hk) >>= fun (E, ab, rem) =>
        if ab then pure (E, true, rem)
        else
          evePhaseOracleComp
            (fun E' => if bmStop P ⟨k, hk⟩ (truncateTranscript hk T) E' then none
              else bmPick P δ ⟨k, hk⟩ (truncateTranscript hk T) E')
            rem E >>= fun (E', rem') =>
              pure (E', bmStop P ⟨k, hk⟩ (truncateTranscript hk T) E', rem')

/-- Final truncated oracle computation for Barak–Mahmoody's eavesdropper. -/
noncomputable def bmTruncatedOracleComp (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest) :=
  bmTruncatedPrefixComp P δ T Q_max P.rounds le_rfl >>= fun (E, _, _) => pure E

/-! ### Strict Query-Bound Certification -/

/-- `bmTruncatedPrefixComp` followed by a remaining-budget-bounded continuation is
`Q_max`-bounded. -/
private theorem bmTruncatedPrefixComp_bind_bounded (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB] {α : Type}
    (δ : ℝ) (T : Fin P.rounds → Msg) (Q_max : ℕ) (k : ℕ) (hk : k ≤ P.rounds)
    (cont : ROCache Query Digest × Bool × ℕ → ProbOracleComp (ROSpec Query Digest) α)
    (hcont : ∀ E' ab' rem, (cont (E', ab', rem)).IsQueryBounded rem) :
    (bmTruncatedPrefixComp P δ T Q_max k hk >>= cont).IsQueryBounded Q_max := by
  induction k generalizing cont with
  | zero =>
    simp only [bmTruncatedPrefixComp, pure_bind]
    exact hcont (fun _ => none) false Q_max
  | succ k ih =>
    simp only [bmTruncatedPrefixComp, bind_assoc]
    refine ih (Nat.le_of_succ_le hk) _ fun E' ab' rem => ?_
    cases ab' with
    | true =>
      simp only [↓reduceIte, pure_bind]
      exact hcont E' true rem
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
      exact evePhaseOracleComp_bind_bounded _ rem E' _ fun E'' rem' => by
        simp only [pure_bind]
        exact hcont E'' _ rem'

/-- Strict `ProbOracleComp.IsQueryBounded Q_max` certification for `bmTruncatedOracleComp`. -/
theorem bmTruncatedOracleComp_isQueryBounded (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (T : Fin P.rounds → Msg) (Q_max : ℕ) :
    (bmTruncatedOracleComp P δ T Q_max).IsQueryBounded Q_max :=
  bmTruncatedPrefixComp_bind_bounded P δ T Q_max P.rounds le_rfl _ fun _ _ _ =>
    OracleComp.IsCostBounded.pure _ _

/-! ### Exact Agreement Whenever Cache Fits in Budget -/

/-- Prefix induction step for `bmTruncatedOracleComp_eq_of_card_le`. -/
private theorem bmTruncatedPrefixComp_eval_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) (Q_max : ℕ)
    (k : ℕ) (hk : k ≤ P.rounds)
    (hfit : (roCacheDom (bmPrefixState P δ H T k hk).1).card ≤ Q_max) :
    (ProbComp.eval ((bmTruncatedPrefixComp P δ T Q_max k hk).runLog
        fun q => pure (H q))).map Prod.fst =
      PMF.pure ((bmPrefixState P δ H T k hk).1, (bmPrefixState P δ H T k hk).2,
        Q_max - (roCacheDom (bmPrefixState P δ H T k hk).1).card) := by
  induction k with
  | zero =>
    simp [bmTruncatedPrefixComp, bmPrefixState, eval_runLog_pure, roCacheDom]
  | succ k ih =>
    have hbind : ∀ {α β : Type} (c : ProbOracleComp (ROSpec Query Digest) α)
        (f : α → ProbOracleComp (ROSpec Query Digest) β),
        (ProbComp.eval ((c >>= f).runLog fun q => pure (H q))).map Prod.fst =
          ((ProbComp.eval (c.runLog fun q => pure (H q))).map Prod.fst).bind fun x =>
            (ProbComp.eval ((f x).runLog fun q => pure (H q))).map Prod.fst := by
      intro α β c f
      rw [eval_runLog_bind_map_fst, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl)
    have hcard_prev : (roCacheDom (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).1).card ≤
        (roCacheDom (bmPrefixState P δ H T (k + 1) hk).1).card :=
      Finset.card_le_card (bmPrefixState_dom_mono P δ H T (Nat.le_succ k) hk)
    simp only [bmTruncatedPrefixComp]
    rw [hbind, ih (Nat.le_of_succ_le hk) (hcard_prev.trans hfit), PMF.pure_bind]
    dsimp only
    by_cases hab : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = true
    · simp only [bmPrefixState, hab, ↓reduceIte, eval_runLog_pure, PMF.pure_map]
    · have hbf : (bmPrefixState P δ H T k (Nat.le_of_succ_le hk)).2 = false :=
        Bool.eq_false_iff.mpr hab
      simp only [bmPrefixState, hbf, Bool.false_eq_true, ↓reduceIte] at hfit hcard_prev ⊢
      rw [hbind, evePhaseOracleComp_eval_eq _ H (Fintype.card Query) _ _ (by omega)
        (Nat.sub_le _ _), PMF.pure_bind]
      simp only [eval_runLog_pure, PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (by dsimp only; omega)))

/-- When the total cache size fits within `Q_max`, `bmTruncatedOracleComp` outputs the exact
untruncated cache `(bmHeavyQueryEve P δ H T).1` with probability `1`. -/
theorem bmTruncatedOracleComp_eq_of_card_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) (Q_max : ℕ)
    (hfit : (roCacheDom (bmHeavyQueryEve P δ H T).1).card ≤ Q_max) :
    (ProbComp.eval ((bmTruncatedOracleComp P δ T Q_max).runLog
        fun q => pure (H q))).map Prod.fst =
      PMF.pure (bmHeavyQueryEve P δ H T).1 := by
  unfold bmTruncatedOracleComp
  unfold bmHeavyQueryEve at hfit ⊢
  rw [eval_runLog_bind_map_fst,
    show ((ProbComp.eval ((bmTruncatedPrefixComp P δ T Q_max P.rounds le_rfl).runLog
        fun q => pure (H q))).bind fun ((E, _, _), _) =>
          (ProbComp.eval ((pure E : ProbOracleComp (ROSpec Query Digest) _).runLog
            fun q => pure (H q))).map Prod.fst) =
        ((ProbComp.eval ((bmTruncatedPrefixComp P δ T Q_max P.rounds le_rfl).runLog
            fun q => pure (H q))).map Prod.fst).map fun (E, _, _) => E from by
      rw [PMF.map_comp]
      dsimp only [PMF.map]
      exact congrArg (PMF.bind _) (funext fun ⟨⟨_, _, _⟩, _⟩ => by simp [eval_runLog_pure]),
    bmTruncatedPrefixComp_eval_eq P δ H T Q_max P.rounds le_rfl hfit, PMF.pure_map]

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
