/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.ICSignature.CutAndChoose
public import CslibFrontier.Crypto.Protocols.MPC.WeakSecretSharing.Reveal
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible

/-!
# Concrete security of IC-vector weak secret sharing

This module packages the finite **purely information-theoretic** security theorems of the
Rabin–Ben-Or ([RabinBenOr1989]) IC-vector weak secret sharing protocol (`Verification` and
`Reveal`) into concrete `Game.SuccWithin` bounds, regime thresholds, asymptotic `Negligible`
recovery (`negligible_phase2FailBound`), multi-pair `CutChoose` IC-unforgeability reductions, and
exact tightness/break refutations.

These results are **intermediate steps** toward the full weak secret-sharing theorem of
[RabinBenOr1989] (`#10426`): corruption `H` is static (fixed per security parameter, whereas the
paper considers adaptive corruptions), and sharing-phase privacy (Lemma 3) and polynomial-time
complexity remain outside the scope of this module (`#10426`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.phase2FailBound`: non-asymptotic `ℝ≥0` Phase-2
  cut-and-choose error bound `m * (m - 1) / (2 * k).choose k`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.privateVerifFailGame`: Boolean game measuring
  failure of `PrivateVerificationConsistent` over uniform `Challenges n k`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.CorruptDealerStrategy`: dealer strategy paired
  with a Phase-2 transcript invariant (`HonestPhase2`) for honest parties `H`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.corruptDealerCheatGame`: Boolean game measuring
  whether a corrupt dealer avoids disqualification in Phase 3 without committing to the revealed
  secret.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerForgeBound`: multi-pair `CutChoose`
  forgery bound `(c * m * k : ℝ≥0) * ((q - 1 : ℕ) : ℝ≥0)⁻¹` (`0` when `q ≤ 1`).
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.PairICSecret`: per-pair raw `icBatchGen` masking
  and key randomness (`masks`, `keys`).
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.HonestDealerForgeView`: deterministic coalition
  view for an honest-dealer Phase-3 disqualification attempt under static `H` and synchronous
  Phase 2, choosing corrupt-intermediary challenges (`i ∉ H`), Phase-2 requests, Phase-3
  messages, and corrupt disqualification votes from Phase-1 signatures, corrupt-receiver check
  vectors (`j ∉ H`), effective challenges, and revealed Phase-2 check vectors.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerDisqualifyGame`: honest-dealer Phase
  1–3 experiment (with honest `.approve` Phase-2 replies) measuring `Disqualified` against an
  `HonestDealerForgeView` coalition.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.halfCheckDealer`: explicit general-`k` corrupt
  dealer passing `k` of `2 * k` check vectors on pair `(i₀, j₀)` and failing the remaining `k`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.halfCheckCorruptStrategy`: two-honest-party Phase-2
  strategy achieving single-pair probability `1 / (2 * k).choose k` in `corruptDealerCheatGame`.

## Main results

* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.phase2FailBound_lt_one_iff`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.phase2FailBound_lt_one`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.phase2FailBound_le_inv_two_pow`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.negligible_phase2FailBound`: `< 1` threshold,
  exponential `2⁻¹ ^ s` slack via `2 ^ k ≤ (2 * k).choose k`, and `Negligible` recovery under
  a linear `2 * b + sec ≤ k` schedule.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_privateVerifFailGame_le`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.privateVerifFail_succWithin`: concrete `SuccWithin`
  bound for `privateVerifFailGame` over a family `F : ℕ → Type`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_corruptDealerCheatGame_le`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.corruptDealerCheat_succWithin`: concrete
  `SuccWithin` bound for `corruptDealerCheatGame` over a field family `F : ℕ → Type`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerForgeBound_lt_one`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerForgeBound_le_inv_two_pow`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_honestDealerDisqualifyGame_le`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealerDisqualify_succWithin`: multi-pair
  `CutChoose` unforgeability reduction for `honestDealerDisqualifyGame` over `F : ℕ → Type`.
* `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_privateVerifFail_kZero`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.privateVerifFail_kZero_break`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_privateVerifFail_halfCheck`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.privateVerifFail_halfCheck_sharp`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_corruptDealerCheat_halfCheck`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.corruptDealerCheat_halfCheck_sharp`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.threshold_equivocation_break`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_honestDealer_corruptFraming`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.honestDealer_corruptFraming_break`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.succProbability_constantChallenge`,
  `Cslib.Crypto.Protocols.MPC.WeakSecretSharing.constantChallenge_break`: `k = 0` failure, exact
  single-pair `1 / (2k choose k)` probabilities (sitting a factor `|H| * (|H| - 1)` below
  `phase2FailBound`) with `SuccWithin.not_of_lt` refutations, and parameter-regime breaks
  (`|H| ≤ t`, `|Hᶜ| ≥ t + 1`, and constant challenges).

## References

* [T. Rabin, M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*][RabinBenOr1989], STOC 1989: "The Information Checking Protocol" (pp. 75–76) and
  "The Weak Secret Sharing - WSS" (pp. 77–79).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.WeakSecretSharing

open Cslib.Crypto
open Cslib.Crypto.Protocols.MPC.ICSignature
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete Phase-2 and Phase-3 security bounds -/

/-- Non-asymptotic Phase-2/3 cut-and-choose failure bound `m * (m - 1) / (2 * k).choose k` in
`ℝ≥0`, where `m = |H|` is the number of honest parties and `k` is the cut-and-choose parameter. -/
@[expose] noncomputable def phase2FailBound (m k : ℕ) : ℝ≥0 :=
  ((m * (m - 1) : ℕ) : ℝ≥0) * ((2 * k).choose k : ℝ≥0)⁻¹

private theorem coe_phase2FailBound (m k : ℕ) :
    (phase2FailBound m k : ℝ≥0∞) =
      ((m * (m - 1) : ℕ) : ℝ≥0∞) * ((2 * k).choose k : ℝ≥0∞)⁻¹ := by
  have hpos : (2 * k).choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  simp only [phase2FailBound, ENNReal.coe_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hpos),
    ENNReal.coe_natCast]

private theorem mul_inv_le_inv_two_pow {a d s : ℕ} (hd : 0 < d) (h : a * 2 ^ s ≤ d) :
    (a : ℝ≥0) * (d : ℝ≥0)⁻¹ ≤ (2 : ℝ≥0)⁻¹ ^ s := by
  have hpos : (0 : ℝ≥0) < (d : ℝ≥0) := Nat.cast_pos.mpr hd
  rw [mul_inv_le_iff₀ hpos, inv_pow, mul_comm ((2 : ℝ≥0) ^ s)⁻¹, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have hnat : ((a * 2 ^ s : ℕ) : ℝ≥0) ≤ (d : ℝ≥0) := Nat.cast_le.mpr h
  simpa [Nat.cast_mul, Nat.cast_pow, mul_comm] using hnat

/-- Equivalence characterizing `phase2FailBound m k < 1`. -/
theorem phase2FailBound_lt_one_iff {m k : ℕ} :
    phase2FailBound m k < 1 ↔ m * (m - 1) < (2 * k).choose k := by
  have hpos : (0 : ℝ≥0) < ((2 * k).choose k : ℝ≥0) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [phase2FailBound, mul_inv_lt_iff₀ hpos, one_mul, Nat.cast_lt]

/-- Non-trivial (`< 1`) concrete threshold for `phase2FailBound`. -/
theorem phase2FailBound_lt_one {m k : ℕ} (hlt : m * (m - 1) < (2 * k).choose k) :
    phase2FailBound m k < 1 :=
  phase2FailBound_lt_one_iff.mpr hlt

/-- Exponential `2⁻¹ ^ s` slack bound for `phase2FailBound` whenever `m ≤ 2 ^ b` and
`2 * b + s ≤ k`. -/
theorem phase2FailBound_le_inv_two_pow {m k b s : ℕ} (hm : m ≤ 2 ^ b) (hk : 2 * b + s ≤ k) :
    phase2FailBound m k ≤ (2 : ℝ≥0)⁻¹ ^ s := by
  refine mul_inv_le_inv_two_pow (Nat.choose_pos (by omega)) ?_
  calc
    m * (m - 1) * 2 ^ s ≤ (2 ^ b * 2 ^ b) * 2 ^ s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hm ((Nat.sub_le m 1).trans hm))
    _ = 2 ^ (2 * b + s) := by ring
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    _ ≤ (2 * k).choose k := by
      simpa using Nat.pow_mul_choose_le_choose_mul (by omega : 1 ≤ 2) k k

/-- Asymptotic `Negligible` recovery for `phase2FailBound` under a linear `2 * b + sec ≤ k`
schedule (`m ≤ 2 ^ b`). -/
theorem negligible_phase2FailBound {m k b : ℕ → ℕ}
    (hreg : ∀ᶠ sec in Filter.atTop, m sec ≤ 2 ^ b sec ∧ 2 * b sec + sec ≤ k sec) :
    Negligible (fun sec => phase2FailBound (m sec) (k sec)) := by
  have hle : ∀ᶠ sec in Filter.atTop, phase2FailBound (m sec) (k sec) ≤ (2 : ℝ≥0)⁻¹ ^ sec :=
    hreg.mono fun _ h => phase2FailBound_le_inv_two_pow h.1 h.2
  negligible eventually hle

/-- Boolean game measuring whether Phase-2 verification (`PrivateVerificationConsistent`) fails on
`H` under uniformly random `Challenges n k`. -/
@[expose] noncomputable def privateVerifFailGame {F : Type} [Add F] [Mul F] {n k : ℕ}
    (H : Finset (Fin n)) (d : DealerStrategy F n k) : Game :=
  open Classical in
  (PMF.uniformOfFintype (Challenges n k)).map fun D =>
    decide (¬ PrivateVerificationConsistent d D H)

/-- Pointwise Phase-2 failure bound in `Game.succProbability`. -/
theorem succProbability_privateVerifFailGame_le {F : Type} [Add F] [Mul F] {n k : ℕ}
    (H : Finset (Fin n)) (d : DealerStrategy F n k) :
    Game.succProbability (privateVerifFailGame H d) ≤ phase2FailBound H.card k := by
  classical
  rw [privateVerifFailGame, Game.succProbability_map_le_iff_toOuterMeasure_le, coe_phase2FailBound]
  simpa [decide_eq_true_eq] using
    toOuterMeasure_not_privateVerificationConsistent_le d H

/-- Concrete `Game.SuccWithin` security bound for Phase-2 private verification consistency over a
family `F : ℕ → Type`. -/
theorem privateVerifFail_succWithin {F : ℕ → Type} [∀ sec, Add (F sec)] [∀ sec, Mul (F sec)]
    {Res : Type*} (n k : ℕ → ℕ) (H : ∀ sec, Finset (Fin (n sec)))
    (Within : ℕ → Res → (∀ sec, DealerStrategy (F sec) (n sec) (k sec)) → Prop) :
    Game.SuccWithin (fun d sec => privateVerifFailGame (H sec) (d sec)) Within
      (fun sec _ => phase2FailBound (H sec).card (k sec)) :=
  fun sec _ d _ => succProbability_privateVerifFailGame_le (H sec) (d sec)

/-- Corrupt-dealer strategy bundled with its honest-party Phase-2 execution invariant
(`HonestPhase2`). -/
structure CorruptDealerStrategy (F : Type) [Field F] (n k : ℕ) (H : Finset (Fin n)) where
  /-- Dealer strategy fixing pieces, masks, check vectors, and Phase-2 replies. -/
  dealer : DealerStrategy F n k
  /-- Phase-2 disclosure outcome produced by parties in `H`. -/
  outcome : Challenges n k → Phase2Outcome F n
  /-- Honest parties follow Phase-2 verification before emitting disclosure requests. -/
  honestPhase2 : ∀ D, HonestPhase2 dealer D H (outcome D)

/-- Boolean game measuring whether a corrupt dealer cheats in Phase 3: avoids `Disqualified` for
some honest Phase-3 transcript whose broadcast polynomial fails `DefinesSecret` on the committed
pieces. -/
@[expose] noncomputable def corruptDealerCheatGame {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (evalPt : Fin n → F) (t : ℕ) (H : Finset (Fin n))
    (adv : CorruptDealerStrategy F n k H) : Game :=
  open Classical in
  (PMF.uniformOfFintype (Challenges n k)).map fun D =>
    decide (∃ rev : RevealInput F n k,
      HonestPhase3 adv.dealer D H (adv.outcome D) rev ∧
      ¬ Disqualified evalPt t adv.dealer D H (adv.outcome D) rev ∧
      ¬ DefinesSecret evalPt t H (committedPieceVal adv.dealer (adv.outcome D)) (rev.poly.eval 0))

/-- Pointwise Phase-3 corrupt-dealer cheating bound in `Game.succProbability` when `t + 1 ≤ |H|`
and evaluation points on `H` are distinct. -/
theorem succProbability_corruptDealerCheatGame_le {F : Type} [Field F] [DecidableEq F] {n t k : ℕ}
    (evalPt : Fin n → F) (H : Finset (Fin n)) (hH : t + 1 ≤ H.card) (hinj : Set.InjOn evalPt H)
    (adv : CorruptDealerStrategy F n k H) :
    Game.succProbability (corruptDealerCheatGame evalPt t H adv) ≤ phase2FailBound H.card k := by
  classical
  rw [corruptDealerCheatGame, Game.succProbability_map_le_iff_toOuterMeasure_le,
    coe_phase2FailBound]
  simpa [decide_eq_true_eq] using
    toOuterMeasure_corruptDealer_cheat_le evalPt adv.dealer H adv.outcome hH hinj adv.honestPhase2

/-- Concrete `Game.SuccWithin` security bound for Phase-3 corrupt-dealer non-cheating over a field
family `F : ℕ → Type`. -/
theorem corruptDealerCheat_succWithin {F : ℕ → Type} [∀ sec, Field (F sec)]
    [∀ sec, DecidableEq (F sec)] {Res : Type*} (n t k : ℕ → ℕ)
    (evalPt : ∀ sec, Fin (n sec) → F sec) (H : ∀ sec, Finset (Fin (n sec)))
    (hH : ∀ sec, t sec + 1 ≤ (H sec).card) (hinj : ∀ sec, Set.InjOn (evalPt sec) (H sec))
    (Within : ℕ → Res → (∀ sec, CorruptDealerStrategy (F sec) (n sec) (k sec) (H sec)) → Prop) :
    Game.SuccWithin (fun adv sec => corruptDealerCheatGame (evalPt sec) (t sec) (H sec) (adv sec))
      Within (fun sec _ => phase2FailBound (H sec).card (k sec)) :=
  fun sec _ adv _ =>
    succProbability_corruptDealerCheatGame_le (evalPt sec) (H sec) (hH sec) (hinj sec) (adv sec)

/-! ### 2. Multi-pair `CutChoose` unforgeability for honest-dealer Phase 1–3 -/

/-- Honest-dealer multi-pair `CutChoose` forgery bound `c * m * k / (q - 1)` in `ℝ≥0`, where
`c = |Hᶜ|`, `m = |H|`, `k` is the cut-and-choose parameter, and `q = |F|` (returns `0` on `q ≤ 1`
since `(0 : ℝ≥0)⁻¹ = 0`; meaningful for field sizes `2 ≤ q`). -/
@[expose] noncomputable def honestDealerForgeBound (c m k q : ℕ) : ℝ≥0 :=
  ((c * m * k : ℕ) : ℝ≥0) * ((q - 1 : ℕ) : ℝ≥0)⁻¹

private theorem coe_honestDealerForgeBound {F : Type} [Field F] [Fintype F] (c m k : ℕ) :
    (honestDealerForgeBound c m k (Fintype.card F) : ℝ≥0∞) =
      ((c * m * k : ℕ) : ℝ≥0∞) * ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hne : Fintype.card F - 1 ≠ 0 := by omega
  simp only [honestDealerForgeBound, ENNReal.coe_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hne),
    ENNReal.coe_natCast]

/-- Non-trivial (`< 1`) threshold for `honestDealerForgeBound`. -/
theorem honestDealerForgeBound_lt_one {c m k q : ℕ} (hlt : c * m * k < q - 1) :
    honestDealerForgeBound c m k q < 1 := by
  have hpos : (0 : ℝ≥0) < ((q - 1 : ℕ) : ℝ≥0) := Nat.cast_pos.mpr (by omega)
  rw [honestDealerForgeBound, mul_inv_lt_iff₀ hpos, one_mul]
  exact Nat.cast_lt.mpr hlt

/-- Exponential `2⁻¹ ^ s` slack bound for `honestDealerForgeBound` when `1 < q` and
`c * m * k * 2 ^ s ≤ q - 1`. -/
theorem honestDealerForgeBound_le_inv_two_pow {c m k q s : ℕ} (hq1 : 1 < q)
    (hq : c * m * k * 2 ^ s ≤ q - 1) :
    honestDealerForgeBound c m k q ≤ (2 : ℝ≥0)⁻¹ ^ s :=
  mul_inv_le_inv_two_pow (by omega) hq

/-- Per-pair raw honest-dealer `icBatchGen` randomness (`masks` and unit `keys`). -/
structure PairICSecret (F : Type) [Monoid F] (k : ℕ) where
  /-- One-time additive masks `masks r` for the `2 * k` check vectors. -/
  masks : Fin (2 * k) → F
  /-- Independent nonzero verification keys `keys r` for the `2 * k` check vectors. -/
  keys : Fin (2 * k) → Fˣ

private def equivPairICSecret (F : Type) [Monoid F] (k : ℕ) :
    (Fin (2 * k) → F) × (Fin (2 * k) → Fˣ) ≃ PairICSecret F k where
  toFun p := ⟨p.1, p.2⟩
  invFun s := (s.masks, s.keys)
  left_inv _ := rfl
  right_inv _ := rfl

instance (F : Type) [Monoid F] [Fintype F] [DecidableEq F] (k : ℕ) :
    Fintype (PairICSecret F k) :=
  Fintype.ofEquiv _
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun s => (s.masks, s.keys),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance (F : Type) [Monoid F] [Nonempty F] (k : ℕ) : Nonempty (PairICSecret F k) :=
  let ⟨a⟩ := ‹Nonempty F›
  ⟨⟨fun _ => a, fun _ => 1⟩⟩

private def mkPairChecks {F : Type} [Field F] {k : ℕ} (s : F) (mb : PairICSecret F k) :
    Fin (2 * k) → CheckVec F :=
  fun r => ⟨(mb.keys r : F), s + mb.masks r * (mb.keys r : F)⟩

/-- Deterministic coalition view for an honest-dealer Phase-3 disqualification attempt under static
honest set `H` and synchronous Phase 2: given Phase-1 batch signatures and corrupt-receiver check
vectors (`none` when the receiver is in `H`), the coalition picks challenges for corrupt
intermediaries (`i ∉ H`), and then picks Phase-2 requests, Phase-3 messages, and corrupt votes from
Phase-1 data, effective challenges, and Phase-2 revealed check vectors. -/
structure HonestDealerForgeView (F : Type) [Field F] (n t k : ℕ) where
  /-- Honest dealer's secret sharing polynomial. -/
  poly : Polynomial F
  /-- Degree bound on the honest dealer's sharing polynomial. -/
  deg_le : poly.natDegree ≤ t
  /-- Corrupt intermediaries' Phase-2 challenges given Phase-1 signatures and corrupt-receiver
  check vectors (`some` only when receiver `p.2 ∉ H`). -/
  corruptChallenge :
    (Fin n × Fin n → BatchSignature F (2 * k)) →
    (Fin n × Fin n → Option (Fin (2 * k) → CheckVec F)) →
    Fin n → Fin n → CutChoose.Challenge k
  /-- Honest Phase-2 disclosure requests as a function of Phase 1–2 transcripts. -/
  requested :
    (Fin n × Fin n → BatchSignature F (2 * k)) →
    (Fin n × Fin n → Option (Fin (2 * k) → CheckVec F)) →
    Challenges n k →
    (Fin n × Fin n → Fin (2 * k) → Option (CheckVec F)) →
    Fin n → Bool
  /-- Phase-3 messages chosen by corrupt senders given Phase 1–2 transcripts. -/
  corruptMsg :
    (Fin n × Fin n → BatchSignature F (2 * k)) →
    (Fin n × Fin n → Option (Fin (2 * k) → CheckVec F)) →
    Challenges n k →
    (Fin n × Fin n → Fin (2 * k) → Option (CheckVec F)) →
    Fin n → Fin n → RevealMsg F k
  /-- Corrupt disqualification votes outside `H` given Phase 1–2 transcripts. -/
  corruptVote :
    (Fin n × Fin n → BatchSignature F (2 * k)) →
    (Fin n × Fin n → Option (Fin (2 * k) → CheckVec F)) →
    Challenges n k →
    (Fin n × Fin n → Fin (2 * k) → Option (CheckVec F)) →
    Fin n → Bool

private noncomputable def sigsOfRaw {F : Type} [Field F] {n t k : ℕ} (evalPt : Fin n → F)
    (v : HonestDealerForgeView F n t k) (raw : Fin n × Fin n → PairICSecret F k) :
    Fin n × Fin n → BatchSignature F (2 * k) :=
  fun (i, j) => ⟨v.poly.eval (evalPt i), (raw (i, j)).masks⟩

private noncomputable def corruptChecksOfRaw {F : Type} [Field F] {n t k : ℕ}
    (evalPt : Fin n → F) (H : Finset (Fin n)) (v : HonestDealerForgeView F n t k)
    (raw : Fin n × Fin n → PairICSecret F k) :
    Fin n × Fin n → Option (Fin (2 * k) → CheckVec F) :=
  fun p => if p.2 ∈ H then none else some (mkPairChecks (v.poly.eval (evalPt p.1)) (raw p))

private def effChallengesOf {F : Type} [Field F] {n t k : ℕ}
    (H : Finset (Fin n)) (v : HonestDealerForgeView F n t k) (honestD : Challenges n k)
    (sigs : Fin n × Fin n → BatchSignature F (2 * k))
    (cc : Fin n × Fin n → Option (Fin (2 * k) → CheckVec F)) : Challenges n k :=
  fun p => if p.1 ∈ H then honestD p else v.corruptChallenge sigs cc p.1 p.2

private noncomputable def honestDealerOfRaw {F : Type} [Field F] {n t k : ℕ}
    (evalPt : Fin n → F) (v : HonestDealerForgeView F n t k)
    (raw : Fin n × Fin n → PairICSecret F k) : DealerStrategy F n k where
  piece i := v.poly.eval (evalPt i)
  masks i j := (raw (i, j)).masks
  checks i j := mkPairChecks (v.poly.eval (evalPt i)) (raw (i, j))
  reply _ _ _ := .approve

private noncomputable def revChecksOf {F : Type} [Field F] {n t k : ℕ} (evalPt : Fin n → F)
    (v : HonestDealerForgeView F n t k) (raw : Fin n × Fin n → PairICSecret F k)
    (D : Challenges n k) : Fin n × Fin n → Fin (2 * k) → Option (CheckVec F) :=
  fun p => CutChoose.revealed (mkPairChecks (v.poly.eval (evalPt p.1)) (raw p)) (D p).val

private noncomputable def honestOutcomeOfView {F : Type} [Field F] {n t k : ℕ}
    (evalPt : Fin n → F) (H : Finset (Fin n)) (v : HonestDealerForgeView F n t k)
    (honestD : Challenges n k) (raw : Fin n × Fin n → PairICSecret F k) :
    Phase2Outcome F n :=
  let s := sigsOfRaw evalPt v raw
  let cc := corruptChecksOfRaw evalPt H v raw
  let D := effChallengesOf H v honestD s cc
  { requested := v.requested s cc D (revChecksOf evalPt v raw D)
    exposed := fun i => some (v.poly.eval (evalPt i)) }

private noncomputable def honestRevealOfRaw {F : Type} [Field F] {n t k : ℕ}
    (evalPt : Fin n → F) (H : Finset (Fin n)) (v : HonestDealerForgeView F n t k)
    (honestD : Challenges n k) (raw : Fin n × Fin n → PairICSecret F k) :
    RevealInput F n k :=
  let d := honestDealerOfRaw evalPt v raw
  let s := sigsOfRaw evalPt v raw
  let cc := corruptChecksOfRaw evalPt H v raw
  let D := effChallengesOf H v honestD s cc
  let rc := revChecksOf evalPt v raw D
  { poly := v.poly
    msg := fun i j => if i ∈ H then honestRevealMsg d D i j else v.corruptMsg s cc D rc i j
    corruptVote := v.corruptVote s cc D rc }

/-- Honest-dealer Phase 1–3 experiment (with honest `.approve` Phase-2 replies): samples per-pair
`icBatchGen` keys/masks `raw` and honest-intermediary challenges `honestD`, executes `v` under
effective challenges `D` (`honestD` for `i ∈ H`, `v.corruptChallenge` for `i ∉ H`), and returns
`true` iff the honest dealer is `Disqualified`. -/
noncomputable def honestDealerDisqualifyGame {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n t k : ℕ} (evalPt : Fin n → F) (H : Finset (Fin n))
    (v : HonestDealerForgeView F n t k) : Game :=
  (PMF.uniformOfFintype (Fin n × Fin n → PairICSecret F k)).bind fun raw =>
    (PMF.uniformOfFintype (Challenges n k)).bind fun honestD =>
      let D := effChallengesOf H v honestD (sigsOfRaw evalPt v raw)
        (corruptChecksOfRaw evalPt H v raw)
      PMF.pure (decide (Disqualified evalPt t (honestDealerOfRaw evalPt v raw) D H
        (honestOutcomeOfView evalPt H v honestD raw)
        (honestRevealOfRaw evalPt H v honestD raw)))

private noncomputable def pairForgerOfView {F : Type} [Field F] {n t k : ℕ}
    (evalPt : Fin n → F) (H : Finset (Fin n)) (v : HonestDealerForgeView F n t k)
    (honestD : Challenges n k) (raw : Fin n × Fin n → PairICSecret F k) (p0 : Fin n × Fin n) :
    CutChoose.Forger F k where
  challenge sig :=
    let s' := Function.update (sigsOfRaw evalPt v raw) p0 sig
    let cc := corruptChecksOfRaw evalPt H v raw
    effChallengesOf H v honestD s' cc p0
  forge sig revC :=
    let s' := Function.update (sigsOfRaw evalPt v raw) p0 sig
    let cc := corruptChecksOfRaw evalPt H v raw
    let D' := effChallengesOf H v honestD s' cc
    let rc' := Function.update (revChecksOf evalPt v raw D') p0 revC
    let msg := v.corruptMsg s' cc D' rc' p0.1 p0.2
    ⟨msg.val, msg.masks⟩

private theorem pairForger_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n t k : ℕ} (evalPt : Fin n → F) (H : Finset (Fin n))
    (v : HonestDealerForgeView F n t k) (honestD : Challenges n k)
    (raw : Fin n × Fin n → PairICSecret F k) {p0 : Fin n × Fin n}
    (hi : p0.1 ∉ H) (hj : p0.2 ∈ H) :
    (PMF.uniformOfFintype (PairICSecret F k)).toOuterMeasure
        {mb : PairICSecret F k |
          let raw' := Function.update raw p0 mb
          let D' := effChallengesOf H v honestD (sigsOfRaw evalPt v raw')
            (corruptChecksOfRaw evalPt H v raw')
          let rev := honestRevealOfRaw evalPt H v honestD raw'
          CutChoose.RecvAccepts ⟨(rev.msg p0.1 p0.2).val, (rev.msg p0.1 p0.2).masks⟩
            ((honestDealerOfRaw evalPt v raw').checks p0.1 p0.2) (D' p0).val ∧
          (rev.msg p0.1 p0.2).val ≠ v.poly.eval (evalPt p0.1)} ≤
      (ProbComp.eval (cutChooseForgeGame (v.poly.eval (evalPt p0.1))
        (pairForgerOfView evalPt H v honestD raw p0))) true := by
  let forg := pairForgerOfView evalPt H v honestD raw p0
  let val0 := v.poly.eval (evalPt p0.1)
  have hcc (mb : PairICSecret F k) :
      corruptChecksOfRaw evalPt H v (Function.update raw p0 mb) =
        corruptChecksOfRaw evalPt H v raw := by
    funext p
    by_cases hp : p = p0 <;> simp [corruptChecksOfRaw, hp, hj]
  have hsigs (mb : PairICSecret F k) :
      sigsOfRaw evalPt v (Function.update raw p0 mb) =
        Function.update (sigsOfRaw evalPt v raw) p0 ⟨val0, mb.masks⟩ := by
    funext p
    by_cases hp : p = p0 <;> simp [sigsOfRaw, hp, val0]
  have hrev (mb : PairICSecret F k) (D' : Challenges n k) :
      revChecksOf evalPt v (Function.update raw p0 mb) D' =
        Function.update (revChecksOf evalPt v raw D') p0
          (CutChoose.revealed (mkPairChecks val0 mb) (D' p0).val) := by
    funext p
    by_cases hp : p = p0 <;> simp [revChecksOf, hp, val0]
  let P (m : Fin (2 * k) → F) (chk : Fin (2 * k) → CheckVec F) : Bool :=
    let ch := (forg.challenge ⟨val0, m⟩).val
    let f := forg.forge ⟨val0, m⟩ (CutChoose.revealed chk ch)
    decide (f.val ≠ val0 ∧ CutChoose.RecvAccepts f chk ch)
  simp only [cutChooseForgeGame, icBatchGen, bind_assoc, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  have heq :
      ((PMF.uniformOfFintype (Fin (2 * k) → F)).bind fun m =>
        (PMF.uniformOfFintype (Fin (2 * k) → Fˣ)).bind fun b =>
          PMF.pure (P m fun j => ⟨(b j : F), val0 + m j * (b j : F)⟩)) =
        (PMF.uniformOfFintype (PairICSecret F k)).bind fun mb =>
          PMF.pure (P mb.masks (mkPairChecks val0 mb)) :=
    PMF.uniformOfFintype_bind_bind_equiv (equivPairICSecret F k) fun mb =>
      PMF.pure (P mb.masks (mkPairChecks val0 mb))
  rw [congrArg (fun p : PMF Bool => p true) heq]
  dsimp only [P]
  rw [PMF.bind_pure_decide_apply_true]
  refine (PMF.uniformOfFintype (PairICSecret F k)).toOuterMeasure.mono fun mb hmb => ?_
  simpa [forg, val0, pairForgerOfView, honestRevealOfRaw, honestDealerOfRaw, mkPairChecks,
    hi, hcc mb, hsigs mb, hrev mb] using And.intro hmb.2 hmb.1

private theorem outerMeasure_honestDealer_disqualify_fixedD_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n t k : ℕ} (evalPt : Fin n → F) (H : Finset (Fin n))
    (hcorrupt : Hᶜ.card ≤ t) (v : HonestDealerForgeView F n t k) (honestD : Challenges n k) :
    (PMF.uniformOfFintype (Fin n × Fin n → PairICSecret F k)).toOuterMeasure
        {raw |
          let D := effChallengesOf H v honestD (sigsOfRaw evalPt v raw)
            (corruptChecksOfRaw evalPt H v raw)
          Disqualified evalPt t (honestDealerOfRaw evalPt v raw) D H
            (honestOutcomeOfView evalPt H v honestD raw)
            (honestRevealOfRaw evalPt H v honestD raw)} ≤
      ((Hᶜ.card * H.card * k : ℕ) : ℝ≥0∞) * ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let bad (p : Fin n × Fin n) : Set (Fin n × Fin n → PairICSecret F k) :=
    {raw |
      let D := effChallengesOf H v honestD (sigsOfRaw evalPt v raw)
        (corruptChecksOfRaw evalPt H v raw)
      let rev := honestRevealOfRaw evalPt H v honestD raw
      CutChoose.RecvAccepts ⟨(rev.msg p.1 p.2).val, (rev.msg p.1 p.2).masks⟩
        ((honestDealerOfRaw evalPt v raw).checks p.1 p.2) (D p).val ∧
      (rev.msg p.1 p.2).val ≠ v.poly.eval (evalPt p.1)}
  have hsub : {raw |
      let D := effChallengesOf H v honestD (sigsOfRaw evalPt v raw)
        (corruptChecksOfRaw evalPt H v raw)
      Disqualified evalPt t (honestDealerOfRaw evalPt v raw) D H
        (honestOutcomeOfView evalPt H v honestD raw)
        (honestRevealOfRaw evalPt H v honestD raw)} ⊆ ⋃ p ∈ Hᶜ ×ˢ H, bad p := by
    intro raw hdisq; rw [Set.mem_ofPred_eq] at hdisq; by_contra hnone
    exact (honestDealer_not_disqualified_of_noForge hcorrupt v.deg_le (fun _ _ => rfl)
      (fun _ _ => rfl) (fun i hi _ j hj _ => by simp [honestRevealOfRaw, hi])
      fun j hj i hi _ hacc => by
        by_contra hne; apply hnone
        refine Set.mem_biUnion (x := (i, j))
          (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hi, hj⟩) ⟨?_, ?_⟩
        · simpa [honestDealerOfRaw, DealerReply.RecvAcceptsMsg] using hacc
        · simpa [honestRevealOfRaw] using hne) hdisq
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub).trans
    ((MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (Fin n × Fin n → PairICSecret F k)).toOuterMeasure)
      (Hᶜ ×ˢ H) bad).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ ((k : ℝ≥0∞) * ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹)
    fun p hp => ?_).trans ?_
  · obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    exact PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update p (bad p) fun raw =>
      (pairForger_le evalPt H v honestD raw (Finset.mem_compl.mp hi) hj).trans
        (eval_cutChooseForgeGame_le (v.poly.eval (evalPt p.1))
          (pairForgerOfView evalPt H v honestD raw p))
  · simp [Finset.card_product, Nat.cast_mul, mul_assoc]

/-- Pointwise multi-pair `CutChoose` unforgeability reduction for `honestDealerDisqualifyGame`:
an honest dealer is disqualified with probability at most `|Hᶜ| * |H| * k / (|F| - 1)`. -/
theorem succProbability_honestDealerDisqualifyGame_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n t k : ℕ} (evalPt : Fin n → F) (H : Finset (Fin n))
    (hcorrupt : Hᶜ.card ≤ t) (v : HonestDealerForgeView F n t k) :
    Game.succProbability (honestDealerDisqualifyGame evalPt H v) ≤
      honestDealerForgeBound Hᶜ.card H.card k (Fintype.card F) := by
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    coe_honestDealerForgeBound, honestDealerDisqualifyGame, PMF.bind_comm]
  refine PMF.bind_apply_le_on_support _ fun honestD _ => ?_
  rw [PMF.bind_pure_decide_apply_true]
  exact outerMeasure_honestDealer_disqualify_fixedD_le evalPt H hcorrupt v honestD

/-- Concrete `Game.SuccWithin` unforgeability reduction for honest-dealer non-disqualification
over a finite field family `F : ℕ → Type`. -/
theorem honestDealerDisqualify_succWithin {F : ℕ → Type} [∀ sec, Field (F sec)]
    [∀ sec, Fintype (F sec)] [∀ sec, DecidableEq (F sec)] {Res : Type*}
    (n t k : ℕ → ℕ) (evalPt : ∀ sec, Fin (n sec) → F sec)
    (H : ∀ sec, Finset (Fin (n sec))) (hcorrupt : ∀ sec, (H sec)ᶜ.card ≤ t sec)
    (Within : ℕ → Res → (∀ sec, HonestDealerForgeView (F sec) (n sec) (t sec) (k sec)) → Prop) :
    Game.SuccWithin (fun v sec => honestDealerDisqualifyGame (evalPt sec) (H sec) (v sec)) Within
      (fun sec _ =>
        honestDealerForgeBound (H sec)ᶜ.card (H sec).card (k sec) (Fintype.card (F sec))) :=
  fun sec _ v _ => succProbability_honestDealerDisqualifyGame_le (evalPt sec) (H sec)
    (hcorrupt sec) (v sec)

/-- Concrete non-vacuity witness showing `Disqualified` has positive probability in the
`|Hᶜ| = t` honest-majority `< 1` regime (`n = 3, t = 1, H = {0, 1}, k = 1`, `3 < |F|`). -/
private example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : 3 < Fintype.card F) :
    let evalPt : Fin 3 → F := fun i => (i.val : F)
    let H : Finset (Fin 3) := {0, 1}
    let v : HonestDealerForgeView F 3 1 1 :=
      { poly := 0
        deg_le := by simp
        corruptChallenge := fun _ _ _ _ => ⟨{0}, by simp⟩
        requested := fun _ _ _ _ _ => false
        corruptMsg := fun _ _ _ _ _ _ => ⟨1, fun _ => -1, none⟩
        corruptVote := fun _ _ _ _ _ => true }
    0 < Game.succProbability (honestDealerDisqualifyGame evalPt H v) ∧
      Game.succProbability (honestDealerDisqualifyGame evalPt H v) ≤
        honestDealerForgeBound Hᶜ.card H.card 1 (Fintype.card F) ∧
      honestDealerForgeBound Hᶜ.card H.card 1 (Fintype.card F) < 1 := by
  intro evalPt H v
  have hHcard : H.card = 2 := by decide
  have hHc : Hᶜ.card = 1 := by decide
  refine ⟨?_, succProbability_honestDealerDisqualifyGame_le evalPt H (by decide) v,
    honestDealerForgeBound_lt_one (by rw [hHcard, hHc]; omega)⟩
  rw [Game.succProbability, ← ENNReal.toNNReal_zero, ENNReal.toNNReal_lt_toNNReal
    ENNReal.zero_ne_top (PMF.apply_ne_top _ _), pos_iff_ne_zero]
  intro hzero
  let raw₀ : Fin 3 × Fin 3 → PairICSecret F 1 := fun _ => ⟨fun _ => 0, fun _ => 1⟩
  let D₀ : Challenges 3 1 := fun _ => ⟨{0}, by simp⟩
  have hdisq : Disqualified evalPt 1 (honestDealerOfRaw evalPt v raw₀)
      (effChallengesOf H v D₀ (sigsOfRaw evalPt v raw₀) (corruptChecksOfRaw evalPt H v raw₀)) H
      (honestOutcomeOfView evalPt H v D₀ raw₀) (honestRevealOfRaw evalPt H v D₀ raw₀) := by
    refine le_trans (by decide : 2 ≤ ({0, 2} : Finset (Fin 3)).card) (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, revealVote,
        show (0 : Fin 3) ∈ H by decide, ↓reduceIte, honestVote, honestRevealOfRaw,
        honestOutcomeOfView, honestDealerOfRaw, v, decide_eq_true_eq]
      refine Or.inr (Or.inr (Or.inr ⟨2, by decide, ?_,
        by simp [show (2 : Fin 3) ∉ H by decide]⟩))
      simp only [show (2 : Fin 3) ∉ H by decide, ↓reduceIte, effChallengesOf,
        DealerReply.RecvAcceptsMsg, CutChoose.RecvAccepts, CheckVec.Verify, Polynomial.eval_zero,
        raw₀, mkPairChecks, Units.val_one, zero_mul, add_zero]
      exact ⟨1, by decide, by ring⟩
    · simp [Finset.mem_filter, revealVote, show (2 : Fin 3) ∉ H by decide, honestRevealOfRaw, v]
  have hle : (PMF.uniformOfFintype (Fin 3 × Fin 3 → PairICSecret F 1)) raw₀ *
      ((PMF.uniformOfFintype (Challenges 3 1)) D₀ * 1) ≤
      (honestDealerDisqualifyGame evalPt H v) true := by
    rw [honestDealerDisqualifyGame, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ raw₀)
    gcongr
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ D₀)
    simp [hdisq]
  rw [hzero, nonpos_iff_eq_zero, mul_eq_zero, mul_eq_zero] at hle
  simp [PMF.uniformOfFintype_apply, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top] at hle

/-! ### 3. Tightness witnesses and parameter-regime break refutations -/

private def halfChallenge (k : ℕ) : CutChoose.Challenge k :=
  ⟨Finset.univ.filter fun r : Fin (2 * k) => r.val < k,
    by rw [Fin.card_filter_val_lt, min_eq_right (by omega)]⟩

/-- Explicit general-`k` dealer passing on `(i₀, j₀)` only for the `k` indices `r < k` (`0` vs `1`)
while passing everywhere else, achieving single-pair probability `1 / (2 * k).choose k` in
`privateVerifFailGame`. -/
@[expose] def halfCheckDealer (F : Type) [Field F] {n k : ℕ}
    (i₀ j₀ : Fin n) : DealerStrategy F n k where
  piece i := if i = i₀ then 0 else 1
  masks _ _ _ := 0
  checks i j r :=
    if i = i₀ ∧ j = j₀ then ⟨1, if r.val < k then 0 else 1⟩
    else ⟨1, if i = i₀ then 0 else 1⟩
  reply _ _ _ := .approve

private theorem halfCheck_intAndNotRecv_iff {F : Type} [Field F] {n k : ℕ}
    {i₀ j₀ : Fin n} (D : Challenges n k) :
    CutChoose.IntAccepts ⟨(halfCheckDealer F (k := k) i₀ j₀).piece i₀,
          (halfCheckDealer F (k := k) i₀ j₀).masks i₀ j₀⟩
        ((halfCheckDealer F (k := k) i₀ j₀).checks i₀ j₀) (D (i₀, j₀)).val ∧
      ¬ CutChoose.RecvAccepts
        ⟨(halfCheckDealer F (k := k) i₀ j₀).piece i₀,
          (halfCheckDealer F (k := k) i₀ j₀).masks i₀ j₀⟩
        ((halfCheckDealer F (k := k) i₀ j₀).checks i₀ j₀) (D (i₀, j₀)).val ↔
      D (i₀, j₀) = halfChallenge k := by
  classical
  rw [CutChoose.intAccepts_and_not_recvAccepts_iff]
  have hfilt : (Finset.univ.filter fun r : Fin (2 * k) =>
      ((halfCheckDealer F (k := k) i₀ j₀).checks i₀ j₀ r).Verify
        ⟨(halfCheckDealer F (k := k) i₀ j₀).piece i₀,
          (halfCheckDealer F (k := k) i₀ j₀).masks i₀ j₀ r⟩) =
      (halfChallenge k).val := by
    ext r
    simp only [halfCheckDealer, halfChallenge, CheckVec.Verify, Finset.mem_filter,
      Finset.mem_univ, true_and, zero_mul, add_zero, ↓reduceIte]
    by_cases hlt : r.val < k <;> simp [hlt]
  rw [hfilt]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem halfCheck_consistent_iff {F : Type} [Field F] {n k : ℕ}
    {i₀ j₀ : Fin n} {H : Finset (Fin n)} (hi₀ : i₀ ∈ H) (hj₀ : j₀ ∈ H)
    (hne : i₀ ≠ j₀) (D : Challenges n k) :
    ¬ PrivateVerificationConsistent (halfCheckDealer F i₀ j₀) D H ↔
      D (i₀, j₀) = halfChallenge k := by
  by_cases hk : k = 0
  · subst hk
    have hD0 : D (i₀, j₀) = halfChallenge 0 := Subtype.ext (by ext r; exact Fin.elim0 r)
    simp only [PrivateVerificationConsistent, not_forall, hD0, iff_true]
    exact ⟨i₀, hi₀, j₀, hj₀, hne, fun r hr => False.elim (Fin.elim0 r),
      fun ⟨r, _⟩ => Fin.elim0 r⟩
  · simp only [PrivateVerificationConsistent, not_forall]
    constructor
    · rintro ⟨i, _, j, _, _, hint, hnrecv⟩
      have hij0 : i = i₀ ∧ j = j₀ := by
        by_contra hnot
        exact hnrecv (CutChoose.accepts_of_batchVerify (Nat.pos_of_ne_zero hk)
          (sig := ⟨(halfCheckDealer F (k := k) i₀ j₀).piece i,
            (halfCheckDealer F (k := k) i₀ j₀).masks i j⟩)
          (checks := (halfCheckDealer F (k := k) i₀ j₀).checks i j)
          (fun r => by simp [halfCheckDealer, CheckVec.Verify, hnot]) (D (i, j))).2
      rw [hij0.1, hij0.2] at hint hnrecv
      exact (halfCheck_intAndNotRecv_iff D).mp ⟨hint, hnrecv⟩
    · intro hD
      exact ⟨i₀, hi₀, j₀, hj₀, hne, ((halfCheck_intAndNotRecv_iff D).mpr hD).1,
        ((halfCheck_intAndNotRecv_iff D).mpr hD).2⟩

private theorem succProbability_eq_inv_choose_of_iff {n k : ℕ} (i₀ j₀ : Fin n)
    (P : Challenges n k → Prop) [DecidablePred P]
    (hiff : ∀ D : Challenges n k, P D ↔ D (i₀, j₀) = halfChallenge k) :
    Game.succProbability ((PMF.uniformOfFintype (Challenges n k)).map fun D => decide (P D)) =
      ((2 * k).choose k : ℝ≥0)⁻¹ := by
  rw [Game.succProbability_eq_iff_apply_true_eq,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))),
    ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hev : (fun D => decide (P D)) ⁻¹' {true} =
      (fun D : Challenges n k => D (i₀, j₀)) ⁻¹' {halfChallenge k} := by
    ext D; simpa using hiff D
  rw [hev, ← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_pi_map_eval,
    PMF.toOuterMeasure_apply, tsum_eq_single (halfChallenge k)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_finset_len]
  · intro x hx
    simp [hx]

/-- **`k = 0` degenerate cut-and-choose success probability:** at `k = 0` with `2 ≤ |H|`, any
dealer strategy approving `(i₀, j₀)` fails `PrivateVerificationConsistent` on EVERY challenge
(`succProbability = 1`). -/
theorem succProbability_privateVerifFail_kZero {F : Type} [Add F] [Mul F] {n : ℕ}
    {i₀ j₀ : Fin n} {H : Finset (Fin n)} (hi₀ : i₀ ∈ H) (hj₀ : j₀ ∈ H) (hne : i₀ ≠ j₀)
    {d₀ : DealerStrategy F n 0} (happ : ∀ D, d₀.reply D i₀ j₀ = .approve) :
    Game.succProbability (privateVerifFailGame H d₀) = 1 := by
  classical
  rw [privateVerifFailGame, Game.succProbability_eq_one_iff, PMF.map_eq_pure_iff]
  intro D _
  simp only [decide_eq_true_eq]
  intro hcons
  have hrecv := hcons i₀ hi₀ j₀ hj₀ hne (by rw [happ D]; intro r _; exact Fin.elim0 r)
  rw [happ D, DealerReply.RecvAccepts, CutChoose.RecvAccepts] at hrecv
  obtain ⟨r, _, _⟩ := hrecv
  exact Fin.elim0 r

/-- **`k = 0` degenerate cut-and-choose break:** refutes any `SuccWithin` bound `< 1` at `k = 0`
when `2 ≤ |H|` and `d₀` approves `(i₀, j₀)`. -/
theorem privateVerifFail_kZero_break {F : ℕ → Type} [∀ sec, Add (F sec)] [∀ sec, Mul (F sec)]
    {Res : Type*} (n : ℕ → ℕ) (H : ∀ sec, Finset (Fin (n sec))) (sec₀ : ℕ)
    (i₀ j₀ : Fin (n sec₀)) (hi₀ : i₀ ∈ H sec₀) (hj₀ : j₀ ∈ H sec₀) (hne : i₀ ≠ j₀)
    (r₀ : Res) {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < 1)
    (Within : ℕ → Res → (∀ sec, DealerStrategy (F sec) (n sec) 0) → Prop)
    (d₀ : ∀ sec, DealerStrategy (F sec) (n sec) 0)
    (happ : ∀ D, (d₀ sec₀).reply D i₀ j₀ = .approve)
    (hw : Within sec₀ r₀ d₀) :
    ¬ Game.SuccWithin (fun d sec => privateVerifFailGame (H sec) (d sec)) Within ε :=
  Game.SuccWithin.not_of_lt sec₀ r₀ _ hw
    ((succProbability_privateVerifFail_kZero hi₀ hj₀ hne happ).symm ▸ hε)

/-- Exact single-pair failure probability `1 / (2 * k).choose k` of `privateVerifFailGame` on
`halfCheckDealer` (`1 / (2 * k).choose k` sits a factor `|H| * (|H| - 1)` below `phase2FailBound`,
i.e., factor `2` when `|H| = 2`). -/
theorem succProbability_privateVerifFail_halfCheck {F : Type} [Field F] {n k : ℕ}
    {i₀ j₀ : Fin n} {H : Finset (Fin n)} (hi₀ : i₀ ∈ H) (hj₀ : j₀ ∈ H) (hne : i₀ ≠ j₀) :
    Game.succProbability (privateVerifFailGame H (halfCheckDealer F (k := k) i₀ j₀)) =
      ((2 * k).choose k : ℝ≥0)⁻¹ := by
  classical
  rw [privateVerifFailGame]
  exact succProbability_eq_inv_choose_of_iff i₀ j₀ _ (halfCheck_consistent_iff hi₀ hj₀ hne)

/-- Single-pair `1 / (2 * k).choose k` lower-bound refutation for `privateVerifFailGame` on
`halfCheckDealer` (sitting a factor `|H| * (|H| - 1)` below `phase2FailBound`). -/
theorem privateVerifFail_halfCheck_sharp {F : ℕ → Type} [∀ sec, Field (F sec)] {Res : Type*}
    (n k : ℕ → ℕ) (i₀ j₀ : ∀ sec, Fin (n sec)) (H : ∀ sec, Finset (Fin (n sec)))
    (sec₀ : ℕ) (hi₀ : i₀ sec₀ ∈ H sec₀) (hj₀ : j₀ sec₀ ∈ H sec₀)
    (hne : i₀ sec₀ ≠ j₀ sec₀) (r₀ : Res)
    {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < ((2 * k sec₀).choose (k sec₀) : ℝ≥0)⁻¹)
    (Within : ℕ → Res → (∀ sec, DealerStrategy (F sec) (n sec) (k sec)) → Prop)
    (hw : Within sec₀ r₀ fun sec => halfCheckDealer (F sec) (i₀ sec) (j₀ sec)) :
    ¬ Game.SuccWithin (fun d sec => privateVerifFailGame (H sec) (d sec)) Within ε :=
  Game.SuccWithin.not_of_lt sec₀ r₀ _ hw
    (by simpa [succProbability_privateVerifFail_halfCheck hi₀ hj₀ hne] using hε)

/-- Two-honest-party `halfCheckDealer` strategy achieving single-pair probability
`1 / (2 * k).choose k` in `corruptDealerCheatGame` when `i₀ ≠ j₀` and `evalPt j₀ ≠ 0`. -/
noncomputable def halfCheckCorruptStrategy (F : Type) [Field F]
    {n k : ℕ} (i₀ j₀ : Fin n) : CorruptDealerStrategy F n k {i₀, j₀} where
  dealer := halfCheckDealer F i₀ j₀
  outcome D :=
    { requested := fun i => decide (i = i₀ ∧ D (i₀, j₀) ≠ halfChallenge k)
      exposed := fun i => some (if i = i₀ then 0 else 1) }
  honestPhase2 D i hi hreq j hj hij := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · have hD : D (i, j) = halfChallenge k := by by_contra hneD; simp [hneD] at hreq
      simp only [halfCheckDealer, DealerReply.IntSatisfied, CutChoose.IntAccepts, CheckVec.Verify,
        ↓reduceIte, zero_mul, add_zero]
      intro r hr
      have hrk : r.val < k := by
        simpa [halfChallenge] using (hD ▸ hr : r ∈ (halfChallenge k).val)
      simp [hrk]
    · simp [halfCheckDealer, DealerReply.IntSatisfied, CutChoose.IntAccepts, CheckVec.Verify, hij]
    · exact (hij rfl).elim

private theorem halfCheckCorrupt_cheat_iff {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) {evalPt : Fin n → F}
    (heval1 : evalPt j₀ ≠ 0) (D : Challenges n k) :
    (∃ rev : RevealInput F n k,
      HonestPhase3 (halfCheckCorruptStrategy F (k := k) i₀ j₀).dealer D {i₀, j₀}
        ((halfCheckCorruptStrategy F (k := k) i₀ j₀).outcome D) rev ∧
      ¬ Disqualified evalPt 1 (halfCheckCorruptStrategy F (k := k) i₀ j₀).dealer D {i₀, j₀}
        ((halfCheckCorruptStrategy F (k := k) i₀ j₀).outcome D) rev ∧
      ¬ DefinesSecret evalPt 1 {i₀, j₀}
        (committedPieceVal (halfCheckCorruptStrategy F (k := k) i₀ j₀).dealer
          ((halfCheckCorruptStrategy F (k := k) i₀ j₀).outcome D)) (rev.poly.eval 0)) ↔
      D (i₀, j₀) = halfChallenge k := by
  have hH : 1 + 1 ≤ ({i₀, j₀} : Finset (Fin n)).card := by rw [Finset.card_pair hne]
  constructor
  · rintro ⟨rev, hp3, hnd, hndef⟩; by_contra hneD
    have hcons : PrivateVerificationConsistent (halfCheckDealer F i₀ j₀) D {i₀, j₀} :=
      not_not.mp ((halfCheck_consistent_iff (Finset.mem_insert_self i₀ {j₀})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₀)) hne D).not.mpr hneD)
    by_cases heq : evalPt i₀ = evalPt j₀
    · have hcomm := (not_disqualified_imp_committed_eval hH hcons
        ((halfCheckCorruptStrategy F (k := k) i₀ j₀).honestPhase2 D) hp3 hnd).2
      have h0 := hcomm i₀ (Finset.mem_insert_self i₀ _)
      have h1 := hcomm j₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [committedPiece, halfCheckCorruptStrategy, halfCheckDealer, hneD, ne_eq,
        not_false_eq_true, and_self, decide_true, ↓reduceIte, hne.symm, ite_self,
        Option.some.injEq] at h0 h1
      rw [heq, ← h1] at h0
      exact zero_ne_one h0
    · exact hndef (not_disqualified_imp_definesSecret hH (fun a ha b hb hab => by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | rfl | exact (heq hab).elim | exact (heq hab.symm).elim) hcons
        ((halfCheckCorruptStrategy F (k := k) i₀ j₀).honestPhase2 D) hp3 hnd)
  · intro hD
    let rev : RevealInput F n k :=
      { poly := Polynomial.C 1, msg := fun i j => honestRevealMsg (halfCheckDealer F i₀ j₀) D i j
        corruptVote := fun _ => false }
    refine ⟨rev, fun _ _ _ _ _ _ => rfl, ?_, ?_⟩
    · intro hdisq
      have hsub : (Finset.univ.filter fun j => revealVote evalPt 1 (halfCheckDealer F i₀ j₀) D
          {i₀, j₀} ((halfCheckCorruptStrategy F (k := k) i₀ j₀).outcome D) rev j = true) ⊆
          {i₀} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, revealVote,
          Finset.mem_insert, Finset.mem_singleton] at hj
        split_ifs at hj with hmem
        · rcases hmem with hji | hjj
          · simp [hji]
          · exfalso; rw [hjj] at hj
            have hrk := (DealerReply.recvAcceptsMsg_honestRevealMsg (halfCheckDealer F i₀ j₀) D
              i₀ j₀).not.mpr ((halfCheck_intAndNotRecv_iff D).mpr hD).2
            simp only [honestVote, rev, halfCheckCorruptStrategy, halfCheckDealer, honestRevealMsg,
              hne.symm, ↓reduceIte, Polynomial.natDegree_C, Nat.not_lt_zero, Polynomial.eval_C,
              decide_eq_true_eq, false_or] at hj
            rcases hj with ⟨_, hneq⟩ | ⟨i, hi, _⟩ | ⟨i, _, _, hacc, hneq⟩
            · exact hneq rfl
            · exact hi.2 hD
            · have hi0 : i = i₀ := by by_contra hi_ne; exact hneq (by simp [hi_ne])
              exact hrk (by simpa [hi0, halfCheckDealer, honestRevealMsg] using hacc)
      exact Nat.not_le_of_lt (Nat.lt_succ_self 1)
        (hdisq.trans ((Finset.card_le_card hsub).trans (by simp)))
    · rw [definesSecret_iff_exists_poly]
      rintro ⟨_, _, p, hpdeg, hp0, hpi⟩
      have h0 := hpi i₀ (Finset.mem_insert_self i₀ _)
      have h1 := hpi j₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [rev, Polynomial.eval_C, committedPieceVal, committedPiece,
        halfCheckCorruptStrategy, halfCheckDealer, hD, ne_eq, not_true_eq_false, and_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, hne.symm, Option.getD_some] at hp0 h0 h1
      have hqzero : p - Polynomial.C 1 = 0 :=
        Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p - Polynomial.C 1)
          {0, evalPt j₀} (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · simp [hp0]
            · simp [Finset.mem_singleton.mp hx, h1])
          (by rw [Finset.card_pair heval1.symm]
              exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans
                (by simp [hpdeg] : max p.natDegree (Polynomial.C (1 : F)).natDegree ≤ 1))
                (by decide))
      rw [sub_eq_zero.mp hqzero, Polynomial.eval_C] at h0
      exact one_ne_zero h0

/-- Exact single-pair cheating probability `1 / (2 * k).choose k` of `corruptDealerCheatGame` on
`halfCheckCorruptStrategy` (`t = 1`, `H = {i₀, j₀}`, sitting a factor `2` below
`phase2FailBound 2 k`). -/
theorem succProbability_corruptDealerCheat_halfCheck {F : Type} [Field F] [DecidableEq F]
    {n k : ℕ} {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) {evalPt : Fin n → F} (heval1 : evalPt j₀ ≠ 0) :
    Game.succProbability (corruptDealerCheatGame evalPt 1 {i₀, j₀}
        (halfCheckCorruptStrategy F (k := k) i₀ j₀)) =
      ((2 * k).choose k : ℝ≥0)⁻¹ := by
  classical
  rw [corruptDealerCheatGame]
  exact succProbability_eq_inv_choose_of_iff i₀ j₀ _ (halfCheckCorrupt_cheat_iff hne heval1)

/-- Single-pair `1 / (2 * k).choose k` lower-bound refutation for `corruptDealerCheatGame` on
`halfCheckCorruptStrategy` (`t = 1`, `H = {i₀, j₀}`). -/
theorem corruptDealerCheat_halfCheck_sharp {F : ℕ → Type} [∀ sec, Field (F sec)]
    [∀ sec, DecidableEq (F sec)] {Res : Type*} (n k : ℕ → ℕ) (i₀ j₀ : ∀ sec, Fin (n sec))
    (evalPt : ∀ sec, Fin (n sec) → F sec) (sec₀ : ℕ) (hne₀ : i₀ sec₀ ≠ j₀ sec₀)
    (heval1 : evalPt sec₀ (j₀ sec₀) ≠ 0) (r₀ : Res)
    {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < ((2 * k sec₀).choose (k sec₀) : ℝ≥0)⁻¹)
    (Within : ℕ → Res →
      (∀ sec, CorruptDealerStrategy (F sec) (n sec) (k sec) {i₀ sec, j₀ sec}) → Prop)
    (hw : Within sec₀ r₀ fun sec => halfCheckCorruptStrategy (F sec) (i₀ sec) (j₀ sec)) :
    ¬ Game.SuccWithin (fun adv sec =>
        corruptDealerCheatGame (evalPt sec) 1 {i₀ sec, j₀ sec} (adv sec)) Within ε :=
  Game.SuccWithin.not_of_lt sec₀ r₀ _ hw
    ((succProbability_corruptDealerCheat_halfCheck hne₀ heval1).symm ▸ hε)

/-- **`|H| ≤ t` threshold-violation equivocation break:** when `H.card ≤ t` and `evalPt` is
nonzero on `H`, a dealer with zero pieces/masks and check values `(Lagrange.nodal H evalPt).eval`
outside `H` passes `PrivateVerificationConsistent` and `HonestPhase2` with probability `1`, yet
two distinct degree-`≤ t` polynomials (`0` and `Lagrange.nodal H evalPt`, where
`(Lagrange.nodal H evalPt).eval 0 ≠ 0`) both interpolate the committed pieces on `H` and both avoid
`Disqualified` for every `D`. -/
theorem threshold_equivocation_break {F : Type} [CommRing F] [IsDomain F] [DecidableEq F]
    {n t k : ℕ} (hk : 1 ≤ k) (evalPt : Fin n → F) (H : Finset (Fin n)) (hle : H.card ≤ t)
    (hzero : ∀ i ∈ H, evalPt i ≠ 0) :
    let d0 : DealerStrategy F n k :=
      { piece := fun _ => 0, masks := fun _ _ _ => 0,
        checks := fun i _ _ =>
          ⟨1, if i ∈ H then 0 else (Lagrange.nodal H evalPt).eval (evalPt i)⟩,
        reply := fun _ _ _ => .approve }
    let out0 : Phase2Outcome F n := ⟨fun _ => false, fun _ => none⟩
    (Lagrange.nodal H evalPt).eval 0 ≠ 0 ∧
      Game.succProbability (open Classical in (PMF.uniformOfFintype (Challenges n k)).map fun D =>
        decide (PrivateVerificationConsistent d0 D H ∧ HonestPhase2 d0 D H out0 ∧
          (∃ p : Polynomial F, p.natDegree ≤ t ∧ p.eval 0 = 0 ∧
            ∀ i ∈ H, p.eval (evalPt i) = committedPieceVal d0 out0 i) ∧
          (∃ p : Polynomial F, p.natDegree ≤ t ∧
            p.eval 0 = (Lagrange.nodal H evalPt).eval 0 ∧
            ∀ i ∈ H, p.eval (evalPt i) = committedPieceVal d0 out0 i) ∧
          (∃ rev₀ rev₁ : RevealInput F n k,
            HonestPhase3 d0 D H out0 rev₀ ∧ HonestPhase3 d0 D H out0 rev₁ ∧
            ¬ Disqualified evalPt t d0 D H out0 rev₀ ∧
            ¬ Disqualified evalPt t d0 D H out0 rev₁ ∧
            rev₀.poly.eval 0 ≠ rev₁.poly.eval 0))) = 1 := by
  classical
  dsimp only
  have hne0 : (Lagrange.nodal H evalPt).eval 0 ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun i hi => (hzero i hi).symm
  let d0 : DealerStrategy F n k :=
    { piece := fun _ => 0, masks := fun _ _ _ => 0,
      checks := fun i _ _ =>
        ⟨1, if i ∈ H then 0 else (Lagrange.nodal H evalPt).eval (evalPt i)⟩,
      reply := fun _ _ _ => .approve }
  let out0 : Phase2Outcome F n := ⟨fun _ => false, fun _ => none⟩
  refine ⟨hne0, Game.succProbability_eq_one_iff.mpr (PMF.map_eq_pure_iff.mpr fun D _ => ?_)⟩
  simp only [decide_eq_true_eq]
  refine ⟨?_, ?_,
    ⟨0, by simp, by simp, fun i _ => by simp [committedPieceVal, committedPiece]⟩,
    ⟨Lagrange.nodal H evalPt, (Lagrange.natDegree_nodal (s := H) (v := evalPt)).le.trans hle, rfl,
      fun i hi => by simp [committedPieceVal, committedPiece, Lagrange.eval_nodal_at_node hi]⟩, ?_⟩
  · intro i hi j _ _ _
    exact (CutChoose.accepts_of_batchVerify hk
      (sig := ⟨d0.piece i, d0.masks i j⟩) (checks := d0.checks i j)
      (fun r => by simp [d0, CheckVec.Verify, hi]) (D (i, j))).2
  · intro i hi _ j _ _
    exact (CutChoose.accepts_of_batchVerify hk
      (sig := ⟨d0.piece i, d0.masks i j⟩) (checks := d0.checks i j)
      (fun r => by simp [d0, CheckVec.Verify, hi]) (D (i, j))).1
  · let rev0 : RevealInput F n k :=
      { poly := 0, msg := fun i j => honestRevealMsg d0 D i j, corruptVote := fun _ => false }
    let rev1 : RevealInput F n k :=
      { poly := Lagrange.nodal H evalPt
        msg := fun i j => if i ∈ H then honestRevealMsg d0 D i j
          else ⟨(Lagrange.nodal H evalPt).eval (evalPt i), fun _ => 0, none⟩
        corruptVote := fun _ => false }
    refine ⟨rev0, rev1, fun _ _ _ _ _ _ => rfl, fun i hi _ _ _ _ => by simp [rev1, hi, d0],
      ?_, ?_, by simpa [rev0, rev1] using hne0.symm⟩
    · intro hdisq
      have hsub : (Finset.univ.filter fun j => revealVote evalPt t d0 D H out0 rev0 j = true) =
          ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, revealVote, rev0, honestVote, out0, d0]
        split_ifs <;> simp [honestRevealMsg]
      dsimp only [d0, out0] at hsub
      simp [Disqualified, hsub] at hdisq
    · intro hdisq
      have hsub : (Finset.univ.filter fun j => revealVote evalPt t d0 D H out0 rev1 j = true) =
          ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, revealVote, rev1, honestVote, out0, d0]
        split_ifs with hj
        · simp only [decide_eq_true_eq, not_or]
          refine ⟨Nat.not_lt.mpr
              ((Lagrange.natDegree_nodal (s := H) (v := evalPt)).le.trans hle),
            fun h => h (Lagrange.eval_nodal_at_node hj), fun ⟨_, hfalse, _⟩ => hfalse,
            fun ⟨i, hi_rest⟩ => ?_⟩
          by_cases hi : i ∈ H
          · simp [hi, honestRevealMsg, Lagrange.eval_nodal_at_node hi] at hi_rest
          · simp [hi] at hi_rest
        · simp
      dsimp only [d0, out0] at hsub
      simp [Disqualified, hsub] at hdisq

/-- **`|Hᶜ| ≥ t + 1` corrupt-framing disqualification probability:** when corrupt parties number at
least `t + 1` and all vote `true` in `v.corruptVote`, an honest dealer in
`honestDealerDisqualifyGame` is disqualified with probability `1`. -/
theorem succProbability_honestDealer_corruptFraming {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n t k : ℕ} (evalPt : Fin n → F) (H : Finset (Fin n))
    (hc : t + 1 ≤ Hᶜ.card) (v : HonestDealerForgeView F n t k)
    (hvote : ∀ s cc D rc j, j ∉ H → v.corruptVote s cc D rc j = true) :
    Game.succProbability (honestDealerDisqualifyGame evalPt H v) = 1 := by
  have hdisq : ∀ raw honestD,
      Disqualified evalPt t (honestDealerOfRaw evalPt v raw)
        (effChallengesOf H v honestD (sigsOfRaw evalPt v raw) (corruptChecksOfRaw evalPt H v raw))
        H (honestOutcomeOfView evalPt H v honestD raw)
        (honestRevealOfRaw evalPt H v honestD raw) := fun raw honestD => by
    refine hc.trans (Finset.card_le_card fun j hj => ?_)
    have hjH := Finset.mem_compl.mp hj
    simp [Finset.mem_filter, revealVote, hjH, honestRevealOfRaw, hvote]
  rw [honestDealerDisqualifyGame, Game.succProbability_eq_iff_apply_true_eq, ENNReal.coe_one]
  have hpure : ∀ raw honestD,
      PMF.pure (decide (Disqualified evalPt t (honestDealerOfRaw evalPt v raw)
        (effChallengesOf H v honestD (sigsOfRaw evalPt v raw) (corruptChecksOfRaw evalPt H v raw))
        H (honestOutcomeOfView evalPt H v honestD raw)
        (honestRevealOfRaw evalPt H v honestD raw))) = PMF.pure true := fun raw honestD => by
    simp [hdisq raw honestD]
  simp [hpure]

/-- **`|Hᶜ| ≥ t + 1` corrupt-framing completeness break:** when corrupt parties number at least
`t + 1`, they disqualify an honest dealer in `honestDealerDisqualifyGame` with probability `1`
(refuting any `SuccWithin` bound strictly below `1`). -/
theorem honestDealer_corruptFraming_break {F : ℕ → Type} [∀ sec, Field (F sec)]
    [∀ sec, Fintype (F sec)] [∀ sec, DecidableEq (F sec)] {Res : Type*}
    (n t k : ℕ → ℕ) (evalPt : ∀ sec, Fin (n sec) → F sec) (H : ∀ sec, Finset (Fin (n sec)))
    (sec₀ : ℕ) (hc : t sec₀ + 1 ≤ (H sec₀)ᶜ.card)
    (r₀ : Res) {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < 1)
    (Within : ℕ → Res → (∀ sec, HonestDealerForgeView (F sec) (n sec) (t sec) (k sec)) → Prop)
    (v₀ : ∀ sec, HonestDealerForgeView (F sec) (n sec) (t sec) (k sec))
    (hvote : ∀ s cc D rc j, j ∉ H sec₀ → (v₀ sec₀).corruptVote s cc D rc j = true)
    (hw : Within sec₀ r₀ v₀) :
    ¬ Game.SuccWithin (fun v sec => honestDealerDisqualifyGame (evalPt sec) (H sec) (v sec))
        Within ε :=
  Game.SuccWithin.not_of_lt sec₀ r₀ _ hw
    ((succProbability_honestDealer_corruptFraming (evalPt sec₀) (H sec₀) hc (v₀ sec₀) hvote).symm ▸
      hε)

/-- **Constant-challenge success probability:** if challenges are deterministic (`PMF.pure D₀`)
rather than uniformly random, the `D₀`-tailored dealer fails `PrivateVerificationConsistent` with
probability `1`. -/
theorem succProbability_constantChallenge {F : Type} [Field F] {n k : ℕ}
    (D₀ : Challenges n k) (i₀ j₀ : Fin n) (H : Finset (Fin n)) (hi₀ : i₀ ∈ H) (hj₀ : j₀ ∈ H)
    (hne : i₀ ≠ j₀) :
    let d0 : DealerStrategy F n k :=
      { piece := fun _ => 0, masks := fun _ _ _ => 0
        checks := fun i j r =>
          if i = i₀ ∧ j = j₀ then ⟨1, if r ∈ (D₀ (i₀, j₀)).val then 0 else 1⟩ else ⟨1, 0⟩
        reply := fun _ _ _ => .approve }
    Game.succProbability (open Classical in (PMF.pure D₀).map fun D =>
        decide (¬ PrivateVerificationConsistent d0 D H)) = 1 := by
  classical
  dsimp only
  let d0 : DealerStrategy F n k :=
    { piece := fun _ => 0, masks := fun _ _ _ => 0
      checks := fun i j r =>
        if i = i₀ ∧ j = j₀ then ⟨1, if r ∈ (D₀ (i₀, j₀)).val then 0 else 1⟩ else ⟨1, 0⟩
      reply := fun _ _ _ => .approve }
  have hfail : ¬ PrivateVerificationConsistent d0 D₀ H := by
    intro hcons
    have hrecv := hcons i₀ hi₀ j₀ hj₀ hne (fun r hr => by simp [d0, CheckVec.Verify, hr])
    dsimp only [d0, DealerReply.RecvAccepts, CutChoose.RecvAccepts] at hrecv
    obtain ⟨r', hr', hv⟩ := hrecv
    simp [CheckVec.Verify, hr'] at hv
  change Game.succProbability (open Classical in (PMF.pure D₀).map fun D =>
    decide (¬ PrivateVerificationConsistent d0 D H)) = 1
  rw [PMF.pure_map, Game.succProbability_eq_iff_apply_true_eq, ENNReal.coe_one, PMF.pure_apply]
  simp [hfail]

/-- **Constant-challenge break:** if challenges are deterministic (`PMF.pure D₀`) rather than
uniformly random, a corrupt dealer tailored to `D₀` fails `PrivateVerificationConsistent` with
probability `1`, refuting any `SuccWithin` bound `< 1`. -/
theorem constantChallenge_break {F : ℕ → Type} [∀ sec, Field (F sec)] {Res : Type*}
    (n k : ℕ → ℕ) (D₀ : ∀ sec, Challenges (n sec) (k sec))
    (i₀ j₀ : ∀ sec, Fin (n sec)) (H : ∀ sec, Finset (Fin (n sec)))
    (sec₀ : ℕ) (hi₀ : i₀ sec₀ ∈ H sec₀) (hj₀ : j₀ sec₀ ∈ H sec₀)
    (hne : i₀ sec₀ ≠ j₀ sec₀) (r₀ : Res)
    {ε : ℕ → Res → ℝ≥0} (hε : ε sec₀ r₀ < 1)
    (Within : ℕ → Res → (∀ sec, DealerStrategy (F sec) (n sec) (k sec)) → Prop)
    (hw : Within sec₀ r₀ fun sec =>
      { piece := fun _ => 0
        masks := fun _ _ _ => 0
        checks := fun i j r =>
          if i = i₀ sec ∧ j = j₀ sec then ⟨1, if r ∈ (D₀ sec (i₀ sec, j₀ sec)).val then 0 else 1⟩
          else ⟨1, 0⟩
        reply := fun _ _ _ => .approve }) :
    ¬ Game.SuccWithin (fun d sec =>
        open Classical in
        (PMF.pure (D₀ sec)).map fun D =>
          decide (¬ PrivateVerificationConsistent (d sec) D (H sec))) Within ε :=
  Game.SuccWithin.not_of_lt sec₀ r₀ _ hw (by
    rw [succProbability_constantChallenge (F := F sec₀) (D₀ sec₀) (i₀ sec₀) (j₀ sec₀)
      (H sec₀) hi₀ hj₀ hne]
    exact hε)

end Cslib.Crypto.Protocols.MPC.WeakSecretSharing
