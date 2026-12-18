/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.HashChainAuth
public import CslibFrontier.Crypto.Computational.OneWay.Control
public import CslibFrontier.Crypto.Computational.OneWay.IterateCounterexample
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.OneWay.LengthPreserving
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security, finite-control reductions, and separations for hash-chain authentication

Original library concrete-security infrastructure, finite-control reductions, sharpness lower
bounds, and `OneWay`-vs-`OneWayPermutation` separations built on top of the computational Lamport /
S/KEY hash-chain games in `CslibFrontier.Crypto.Computational.HashChainAuth` (which in turn builds
on the repeated one-way inversion background in [BonehShoup2023], version 0.6, Section 13.4.1 /
Exercise 14.15; S/KEY itself appears in Exercise 18.12, p. 750):

1. **Original fixed-state S/KEY finite-control reduction (`WithinHashChainStateControl`,
   `exists_withinInversionControl_hashChainStateInverter`,
   `exists_hashChainState_succWithin_of_inversionControl`):**
   adversary-independent finite-control overheads `(kGlue, sGlue, c, dGlue)` lift any
   `WithinHashChainStateControl` budget on a closed `HashChainStateForger` to
   `WithinInversionControl` (`CslibFrontier.Crypto.Computational.OneWay.Control`) on
   `hashChainStateInverter f d s adversary` at `ControlTime.keepPrepPostControlProfile`
   (`CslibFrontier.Computability.Probabilistic.ControlTime.Composition`), yielding a concrete
   factor-`1` `Game.SuccWithin` bound independent of `εInv`, `n`, `B`, and `adversary`.
2. **Original adaptive S/KEY concrete bounds (`succProbability_hashChainAuthGame_le_two_mul`,
   `exists_bound_hashChainAuthGame_of_inversionControlWithin`):** simplifies the dyadic chain-depth
   factor `dyadicSize (d n)` from `HashChainAuth` to `2 * d n` (reusing
   `succProbability_hashChainAuthGame_eq_zero_of_zero` at `d n = 0` and
   `dyadicSize (d n) ≤ 2 * d n` for `1 ≤ d n`), and extracts a fixed finite-control profile `B`
   per uniform strict oracle-PPT `HashChainForger` so that adaptive forging success is at most
   `(2 * (d n : ℝ≥0)) * εInv n B` under every `WithinInversionControl` bound `εInv`. Because `B` is
   existential per `adversary` with no explicit resource map from `adversary`'s budget, this theorem
   cannot instantiate a budget-restricted `εInv` at a single fixed `n`; direct oracle finite-control
   lifting awaits oracle `ControlTime` (`#5285`).
3. **Original universal `2⁻ⁿ` guessing floor, identity breaks, and `OneWay` collapse separations:**
   * `zeroQueryAllFalseForger`: `0`-query `IsOraclePPT` attacker succeeding with probability at
     least `((2 : ℝ≥0) ^ n)⁻¹` for **every** `f` whenever `1 ≤ d n` (and exact `1` at `n = 0`),
     refuting every `Game.SuccWithin` bound below `((2 : ℝ≥0) ^ n₀)⁻¹`.
   * `authAnchorForger` (`0`-query adaptive) and `stateCurrentForger` (non-oracle fixed-state):
     exact `= 1` breaks for `f = id`, witnessing non-vacuity of `WithinHashChainStateControl` and
     refuting security without a hard transition map.
   * `IterateCounterexample.collapse g` separations (reusing the iterated-collapse one-way function
     of [AroraBarak07], web draft 2007-01-08, Chapter 10, Exercise 4): for **every**
     fixed-output-length map `g`, `zeroQueryAllFalseForger d` wins `hashChainAuthGame` with exact
     probability `1` whenever `2 ≤ d n`, and `stateEndForger` (non-oracle, reading
     `st.limit - st.step` from `st` with `0` schedule assumptions) wins `hashChainStateGame` with
     exact probability `1` whenever `s n + 2 ≤ d n`. Assuming one-way functions exist
     (`∃ g, OneWay g`), normalizing `g` via `OneWay.exists_lengthPreserving` yields a single
     `OneWay` function `IterateCounterexample.collapse g` and schedule-independent `0`-query /
     non-oracle attackers breaking both `hashChainAuthGame` (for every schedule `d` with
     `∃ᶠ n, 2 ≤ d n`, recovering the preimage length from `|anchor| = 9 * |w| + 4` with no
     computability assumption on `d`) and `hashChainStateGame` (for every `(d, s)` with
     `∃ᶠ n, s n + 2 ≤ d n`). Because `IterateCounterexample.collapse g` is strictly
     length-expanding (`|x| + 2 * |g x| + 1`), this separation drops both `hlen` and `hfBij` of
     `OneWayPermutation` (and when `|g x| ≥ |x|`, e.g., for length-preserving `g`, anchor length
     grows at least as `3 ^ (d n)` for `n ≥ 1`, exponential in `d n` for super-logarithmic `d n`).

## Main definitions

* `Cslib.Crypto.WithinHashChainStateControl`: finite-control predicate for `HashChainStateForger`
  (reusing `Cslib.Crypto.WithinInversionControl` from `OneWay.Control` and
  `Cslib.Probability.ControlTime.keepPrepPostControlProfile` from `ControlTime.Composition`).
* `Cslib.Crypto.zeroQueryAllFalseForger`, `Cslib.Crypto.authAnchorForger`: explicit `0`-query
  adaptive sharpness, identity, and collapse adversaries.
* `Cslib.Crypto.stateCurrentForger`, `Cslib.Crypto.stateEndForger`: explicit non-oracle
  fixed-state identity and collapse adversaries.

## Main results

* `Cslib.Crypto.exists_withinInversionControl_hashChainStateInverter`,
  `Cslib.Crypto.exists_hashChainState_succWithin_of_inversionControl`: original concrete factor-`1`
  finite-control reduction for fixed-state `hashChainStateGame`.
* `Cslib.Crypto.succProbability_hashChainAuthGame_le_two_mul`,
  `Cslib.Crypto.exists_bound_hashChainAuthGame_of_inversionControlWithin`: original concrete
  `2 * d n` chain-depth adaptive bound and per-adversary finite-control profile instantiation for
  `hashChainAuthGame`.
* `Cslib.Crypto.isOraclePPT_zeroQueryAllFalseForger`,
  `Cslib.Crypto.withinAllQueries_zeroQueryAllFalseForger`,
  `Cslib.Crypto.inv_two_pow_le_succProbability_hashChainAuthGame`,
  `Cslib.Crypto.not_succWithin_hashChainAuth_of_lt_inv_two_pow`: original universal
  `((2 : ℝ≥0) ^ n)⁻¹` `0`-query guessing floor and concrete refutation.
* `Cslib.Crypto.isOraclePPT_authAnchorForger`,
  `Cslib.Crypto.succProbability_hashChainAuthGame_id_eq_one`,
  `Cslib.Crypto.not_hashChainAuth_id`,
  `Cslib.Crypto.exists_withinHashChainStateControl_stateCurrentForger`,
  `Cslib.Crypto.succProbability_hashChainStateGame_id_eq_one`,
  `Cslib.Crypto.not_succWithin_hashChainState_id_of_lt_one`: original exact `= 1` identity breaks
  and `WithinHashChainStateControl` non-vacuity.
* `Cslib.Crypto.succProbability_hashChainAuthGame_collapse_eq_one`,
  `Cslib.Crypto.not_succWithin_hashChainAuth_collapse_of_lt_one`,
  `Cslib.Crypto.exists_oneWay_not_hashChainAuth_secure`,
  `Cslib.Crypto.exists_withinHashChainStateControl_stateEndForger`,
  `Cslib.Crypto.succProbability_hashChainStateGame_collapse_eq_one`,
  `Cslib.Crypto.not_succWithin_hashChainState_collapse_of_lt_one`,
  `Cslib.Crypto.exists_oneWay_not_hashChainState_secure`: original conditional (`∃ g, OneWay g`)
  separations showing `OneWay` alone is insufficient for adaptive and fixed-state S/KEY.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6][BonehShoup2023],
  Section 13.4.1 (Attack Game 13.3, Lemma 13.5, printed p. 539 / PDF p. 555) and Exercise 14.15
  (printed p. 612 / PDF p. 628, carrying the documented `#5776` source issues inherited in
  corrected form via `CslibFrontier.Crypto.Computational.HashChainAuth` and
  `CslibFrontier.Crypto.Game.RepeatedInversion`) for repeated one-way inversion background; S/KEY
  itself appears at Exercise 18.12 (p. 750).
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07], Chapter 10, Exercise 4, printed p. 204 (PDF p. 220), for the reused
  `IterateCounterexample.collapse` construction.
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.Protocols.HashChainAuth Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Fixed-state S/KEY finite-control reduction -/

/-- A fixed-state `HashChainStateForger` runs within finite-control profile `B` on
`encHashChainStateIn (n, st)`. -/
abbrev WithinHashChainStateControl (n : ℕ) (B : ControlProfile)
    (adversary : HashChainStateForger) : Prop :=
  WithinControlProfile encHashChainStateIn encHashChainOut n B fun p => adversary p.1 p.2

private theorem computableInPolyTime_statePrep {d s : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, ⟨p.2, s p.1, d p.1⟩))
      (encProd encUnary encBits) encHashChainStateIn := by
  realize_ppt

private theorem computableInPolyTime_statePost {f : List Bool → List Bool} {d s : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length ≤ word.length)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × List Bool) =>
        if s q.1.1 < d q.1.1 then f^[q.2.1 - 1] q.2.2 else [])
      (encProd (encProd encUnary encBits) encHashChainOut) encBits := by
  have _ : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (ℕ × List Bool) => f^[q.2.1 - 1] q.2.2)
      (encProd (encProd encUnary encBits) encHashChainOut) encBits :=
    ComputableInPolyTime.iterate_of_bounded_growth (growth := 0) (by realize_ppt)
      (by realize_ppt) hf (fun w => by simpa using hlen w)
  realize_ppt

private theorem eval_stateInverter_eq_straightLine (f : List Bool → List Bool) (d s : ℕ → ℕ)
    (adversary : HashChainStateForger) (p : ℕ × List Bool) :
    ProbComp.eval (do
      let y ← adversary p.1 ⟨p.2, s p.1, d p.1⟩
      return if s p.1 < d p.1 then f^[y.1 - 1] y.2 else []) =
      ProbComp.eval (hashChainStateInverter f d s adversary p.1 p.2) := by
  by_cases hlt : s p.1 < d p.1
  · simp [hashChainStateInverter, hlt]
  · simp only [hashChainStateInverter, hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
    exact PMF.bind_const _ _

/-- **Finite-control lift of `hashChainStateInverter`.** Fixed reduction overheads
`(kGlue, sGlue, c, dGlue)` depending only on `(f, d, s)` (independent of `n`, `B`, and `adversary`)
lift any `WithinHashChainStateControl` budget on `adversary` to `WithinInversionControl` on
`hashChainStateInverter f d s adversary` at `keepPrepPostControlProfile kGlue sGlue c dGlue B`. -/
theorem exists_withinInversionControl_hashChainStateInverter {f : List Bool → List Bool}
    {d s : ℕ → ℕ} (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length ≤ word.length)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : HashChainStateForger),
        WithinHashChainStateControl n B adversary →
        WithinInversionControl n (keepPrepPostControlProfile kGlue sGlue c dGlue B)
          (hashChainStateInverter f d s adversary) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hpp⟩ :=
    exists_withinControlProfile_keepPrepPost
      (ComputableInPolyTime.id' (encIn := encProd encUnary encBits))
      (computableInPolyTime_statePrep hd hs)
      (computableInPolyTime_statePost hf hlen hd hs)
  exact ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun n B adversary hA =>
    (hpp n B (fun p => adversary p.1 p.2) hA).congr
      (eval_stateInverter_eq_straightLine f d s adversary)⟩

/-- **Concrete finite-control fixed-state S/KEY security (`loss = 1`).** Fixed overheads
`(kGlue, sGlue, c, dGlue)` depending only on `(f, d, s)` (independent of `εInv`, `n`, `B`, and
`adversary`) lift any concrete `WithinInversionControl` bound `εInv` to a `Game.SuccWithin` bound
on `hashChainStateGame f d s` with error `εInv n (keepPrepPostControlProfile kGlue sGlue c dGlue B)`
for every `WithinHashChainStateControl` forger. -/
theorem exists_hashChainState_succWithin_of_inversionControl {f : List Bool → List Bool}
    (hfBij : Function.Bijective f) (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    {d s : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {εInv : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
          WithinInversionControl εInv →
        Game.SuccWithin (fun adversary n => ProbComp.eval (hashChainStateGame f d s adversary n))
          WithinHashChainStateControl
          fun n B => εInv n (keepPrepPostControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hmap⟩ :=
    exists_withinInversionControl_hashChainStateInverter hf (fun w => (hlen w).le) hd hs
  refine ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun hinv n B adversary hA => ?_⟩
  exact (succProbability_hashChainStateGame_le hfBij hlen d s adversary n).trans
    (hinv n _ (hashChainStateInverter f d s adversary) (hmap n B adversary hA))

/-! ### 2. Adaptive S/KEY concrete bounds -/

/-- Explicit `2 * d n` chain-depth concrete reduction bound for adaptive `hashChainAuthGame` over
any length-preserving bijection `f` (eliminating `dyadicSize` via
`2 * 2 ^ Nat.log 2 (d n) ≤ 2 * d n` for `1 ≤ d n`, and returning `0` when `d n = 0`). -/
theorem succProbability_hashChainAuthGame_le_two_mul {f : List Bool → List Bool}
    (hf : Function.Bijective f) (hlen : ∀ word, (f word).length = word.length)
    (d : ℕ → ℕ) (adversary : HashChainForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) ≤
      (2 * (d n : ℝ≥0)) *
        Game.succProbability
          (ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n)) := by
  by_cases hdz : d n = 0
  · simp [succProbability_hashChainAuthGame_eq_zero_of_zero f d adversary hdz]
  · have hdy : dyadicSize (d n) ≤ 2 * d n := by
      unfold dyadicSize
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hdz)
    calc
      Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) ≤
          (dyadicSize (d n) : ℝ≥0) *
            Game.succProbability
              (ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n)) :=
        succProbability_hashChainAuthGame_le hf hlen d adversary n
      _ ≤ (2 * (d n : ℝ≥0)) *
            Game.succProbability
              (ProbComp.eval (inversionGame f (hashChainInverter f d adversary) n)) := by
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        exact_mod_cast hdy

/-- Every uniform strict oracle-PPT `HashChainForger` incurs a fixed finite-control profile `B`
(with polynomially bounded step schedule, depending only on `f`, `d`, and `adversary`) such that
under every `WithinInversionControl` bound `εInv`, adaptive `hashChainAuthGame` success at every
`n` is at most `(2 * (d n : ℝ≥0)) * εInv n B`.

Because `B` is existential per `adversary` (extracted from asymptotic `IsOraclePPT` with no
explicit resource map from `adversary`'s budget), this theorem cannot instantiate a
budget-restricted `εInv` at a single fixed `n`; direct oracle finite-control lifting awaits oracle
`ControlTime` (`#5285`). -/
theorem exists_bound_hashChainAuthGame_of_inversionControlWithin {f : List Bool → List Bool}
    (hfBij : Function.Bijective f) (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    {d : ℕ → ℕ} (hd : ComputableInPolyTime d encUnary encUnary)
    (adversary : HashChainForger) (hadversary : IsOraclePPT encHashChainOut adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εInv : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
          WithinInversionControl εInv →
        ∀ n, Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) ≤
          (2 * (d n : ℝ≥0)) * εInv n B := by
  have hPPT : IsPPT encBits (hashChainInverter f d adversary) :=
    isPPT_hashChainInverter hf hlen hd hadversary
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hPPT
  exact ⟨B, hB, fun hinv n =>
    (succProbability_hashChainAuthGame_le_two_mul hfBij hlen d adversary n).trans
      (mul_le_mul_of_nonneg_left (hinv n B (hashChainInverter f d adversary) (hw n)) zero_le)⟩

/-! ### 3. Universal guessing floor, identity breaks, and `OneWay` collapse separations -/

/-- `0`-query adaptive forger outputting `(d n, 0^n)`: succeeds whenever `seed = 0^n` (giving
`((2 : ℝ≥0) ^ n)⁻¹` for every `f`) and succeeds with probability `1` against any iterated
collapse map when `2 ≤ d n`. -/
@[expose] def zeroQueryAllFalseForger (d : ℕ → ℕ) : HashChainForger :=
  fun n _ => pure (d n, List.replicate n false)

/-- `zeroQueryAllFalseForger d` is uniform strict oracle-PPT whenever `d` is unary polytime. -/
theorem isOraclePPT_zeroQueryAllFalseForger {d : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary) :
    IsOraclePPT encHashChainOut (zeroQueryAllFalseForger d) := by
  realize_ppt [zeroQueryAllFalseForger]

/-- `zeroQueryAllFalseForger d` issues `0` oracle queries on every anchor input. -/
theorem withinAllQueries_zeroQueryAllFalseForger (d : ℕ → ℕ) (n q : ℕ) :
    Game.WithinAllQueries n q (zeroQueryAllFalseForger d) :=
  fun _ => OracleComp.IsCostBounded.pure _ q

/-- Universal `0`-query blind-guessing lower bound: for **every** `f : List Bool → List Bool`
(even a `OneWayPermutation`) and every chain length `1 ≤ d n`, `zeroQueryAllFalseForger d` wins
`hashChainAuthGame f d` with probability at least `((2 : ℝ≥0) ^ n)⁻¹`. -/
theorem inv_two_pow_le_succProbability_hashChainAuthGame (f : List Bool → List Bool)
    (d : ℕ → ℕ) {n : ℕ} (hd : 1 ≤ d n) :
    ((2 : ℝ≥0) ^ n)⁻¹ ≤
      Game.succProbability
        (ProbComp.eval (hashChainAuthGame f d (zeroQueryAllFalseForger d) n)) := by
  rw [Game.le_succProbability_iff_le_apply_true, ENNReal.coe_inv (by positivity)]
  simp only [hashChainAuthGame, zeroQueryAllFalseForger, initState, otp, Nat.sub_zero,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
    ENNReal.coe_pow, ENNReal.coe_ofNat, PMF.bind_apply]
  let z := List.replicate n false
  let term : List Bool → ENNReal := fun seed =>
    (BitString.uniformList n) seed *
      (PMF.pure (verifySkip f ⟨f^[d n] seed, 0, d n⟩ (d n) z &&
        hashChainFresh (d n) (d n) [])) true
  have hpos : 0 < d n := by omega
  have hwin :
      (verifySkip f ⟨f^[d n] z, 0, d n⟩ (d n) z && hashChainFresh (d n) (d n) []) = true := by
    simp [verifySkip, hashChainFresh, hpos]
  have hz : ((2 : ENNReal) ^ n)⁻¹ = term z := by
    simp only [term, hwin, PMF.pure_apply_self, mul_one, z, BitString.uniformList_apply,
      List.length_replicate, ↓reduceIte]
  exact hz.le.trans (le_tsum term z)

/-- Unconditional concrete refutation below `((2 : ℝ≥0) ^ n₀)⁻¹`: whenever `1 ≤ d n₀` and `Within`
admits `zeroQueryAllFalseForger d`, no `Game.SuccWithin` bound can hold with `ε n₀ r₀ <
((2 : ℝ≥0) ^ n₀)⁻¹`. In particular at `n₀ = 0`, `((2 : ℝ≥0) ^ 0)⁻¹ = 1`, so `< 1` bounds need
`1 ≤ n₀`. -/
theorem not_succWithin_hashChainAuth_of_lt_inv_two_pow {Resource : Type*}
    (f : List Bool → List Bool) (d : ℕ → ℕ)
    (Within : ℕ → Resource → HashChainForger → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (hd : 1 ≤ d n₀)
    (hWithin : Within n₀ r₀ (zeroQueryAllFalseForger d))
    (hε : ε n₀ r₀ < ((2 : ℝ≥0) ^ n₀)⁻¹) :
    ¬ Game.SuccWithin (fun adv n => ProbComp.eval (hashChainAuthGame f d adv n)) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (zeroQueryAllFalseForger d) hWithin
    (lt_of_lt_of_le hε (inv_two_pow_le_succProbability_hashChainAuthGame f d hd))

/-- `0`-query adaptive forger returning `(1, anchor)`, breaking `hashChainAuthGame id` whenever
`1 ≤ d n`. -/
@[expose] def authAnchorForger : HashChainForger :=
  fun _ anchor => pure (1, anchor)

/-- `authAnchorForger` is uniform strict oracle-PPT. -/
theorem isOraclePPT_authAnchorForger : IsOraclePPT encHashChainOut authAnchorForger := by
  realize_ppt [authAnchorForger]

/-- On `f = id` and `1 ≤ d n`, `authAnchorForger` wins `hashChainAuthGame` with probability `1`. -/
theorem succProbability_hashChainAuthGame_id_eq_one (d : ℕ → ℕ) {n : ℕ} (hd : 1 ≤ d n) :
    Game.succProbability (ProbComp.eval (hashChainAuthGame id d authAnchorForger n)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [hashChainAuthGame, authAnchorForger, initState, otp, Nat.sub_zero,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun seed _ => ?_
  simp [verifySkip, hashChainFresh, hd]

/-- Asymptotic adaptive S/KEY security fails for `f = id` whenever `1 ≤ d n` frequently. -/
theorem not_hashChainAuth_id {d : ℕ → ℕ} (hd : ∃ᶠ n in Filter.atTop, 1 ≤ d n) :
    ¬ ∀ adversary : HashChainForger, IsOraclePPT encHashChainOut adversary →
      Negligible fun n =>
        Game.succProbability (ProbComp.eval (hashChainAuthGame id d adversary n)) := by
  intro hsec
  exact not_negligible_of_frequently_ge one_ne_zero
    (hd.mono fun _ hn => (succProbability_hashChainAuthGame_id_eq_one d hn).ge)
    (hsec authAnchorForger isOraclePPT_authAnchorForger)

/-- Non-oracle fixed-state forger returning `(1, st.current)`, breaking `hashChainStateGame id`
and witnessing non-vacuity of `WithinHashChainStateControl`. -/
@[expose] def stateCurrentForger : HashChainStateForger :=
  fun _ st => pure (1, st.current)

/-- `stateCurrentForger` satisfies `WithinHashChainStateControl` with a single polynomially bounded
finite-control profile across all `n`. -/
theorem exists_withinHashChainStateControl_stateCurrentForger :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinHashChainStateControl n B stateCurrentForger :=
  exists_withinControlProfile_of_isPPTOn (by realize_ppt [stateCurrentForger])

/-- On `f = id` and `s n < d n`, `stateCurrentForger` wins `hashChainStateGame` with probability
`1`. -/
theorem succProbability_hashChainStateGame_id_eq_one (d s : ℕ → ℕ) {n : ℕ} (hs : s n < d n) :
    Game.succProbability (ProbComp.eval (hashChainStateGame id d s stateCurrentForger n)) = 1 := by
  have hle : s n + 1 ≤ d n := hs
  simp [hashChainStateGame, stateCurrentForger, hs, verifySkip, hle, Game.succProbability]

/-- No `Game.SuccWithin` bound strictly below `1` can hold for `hashChainStateGame id d s` whenever
`s n₀ < d n₀` and `Within n₀ r₀` admits `stateCurrentForger`. -/
theorem not_succWithin_hashChainState_id_of_lt_one (d s : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource → HashChainStateForger → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n₀ : ℕ} {r₀ : Resource} (hs : s n₀ < d n₀)
    (hWithin : Within n₀ r₀ stateCurrentForger) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (fun adv n => ProbComp.eval (hashChainStateGame id d s adv n)) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ stateCurrentForger hWithin
    (by simpa [succProbability_hashChainStateGame_id_eq_one d s hs] using hε)

/-- **Adaptive `OneWay` collapse break:** for any fixed-output-length map `g` and `2 ≤ d n`,
`zeroQueryAllFalseForger d` breaks `hashChainAuthGame (IterateCounterexample.collapse g) d` with
probability `1` and `0` oracle queries. -/
theorem succProbability_hashChainAuthGame_collapse_eq_one {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ input, (g input).length = length input.length)
    (d : ℕ → ℕ) {n : ℕ} (hd : 2 ≤ d n) :
    Game.succProbability
      (ProbComp.eval (hashChainAuthGame (IterateCounterexample.collapse g) d
        (zeroQueryAllFalseForger d) n)) = 1 := by
  have hpos : 0 < d n := by omega
  have hsub : d n - 2 + 2 = d n := by omega
  rw [Game.succProbability_eq_one_iff]
  simp only [hashChainAuthGame, zeroQueryAllFalseForger, initState, otp, Nat.sub_zero,
    ProbComp.eval_bind, BitString.eval_sampleList, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun seed hseed => ?_
  have hxn : (List.replicate n false).length = seed.length := by
    rw [List.length_replicate, BitString.length_of_mem_support_uniformList hseed]
  have hcol :
      (IterateCounterexample.collapse g)^[d n] (List.replicate n false) =
        (IterateCounterexample.collapse g)^[d n] seed := by
    simpa only [hsub] using IterateCounterexample.iterate_collapse_eq hlen (d n - 2) hxn
  simp [verifySkip, hashChainFresh, hpos, hcol]

/-- Concrete `OneWay` collapse refutation for adaptive S/KEY: whenever `2 ≤ d n₀` and `Within`
admits `zeroQueryAllFalseForger d`, no concrete `Game.SuccWithin` bound strictly below `1` holds
for `hashChainAuthGame (IterateCounterexample.collapse g) d`. -/
theorem not_succWithin_hashChainAuth_collapse_of_lt_one {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ input, (g input).length = length input.length)
    (d : ℕ → ℕ) {Resource : Type*} (Within : ℕ → Resource → HashChainForger → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (hd : 2 ≤ d n₀)
    (hWithin : Within n₀ r₀ (zeroQueryAllFalseForger d)) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun adv n => ProbComp.eval (hashChainAuthGame (IterateCounterexample.collapse g) d adv n))
      Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (zeroQueryAllFalseForger d) hWithin
    (by simpa [succProbability_hashChainAuthGame_collapse_eq_one hlen d hd] using hε)

/-- **Conditional `OneWay` vs `OneWayPermutation` separation for adaptive S/KEY:** assuming
one-way functions exist (`hOWF : ∃ g, OneWay g`), there exist a single length-expanding `OneWay`
function `f` (dropping both `hlen` and `hfBij` of `OneWayPermutation`) and a single `d`-independent
`0`-query uniform strict oracle-PPT forger whose `hashChainAuthGame f d` success probability is
non-negligible (exact `1` whenever `2 ≤ d n`) for **every** chain depth schedule `d` with
`2 ≤ d n` frequently, with no computability assumption on `d`. -/
theorem exists_oneWay_not_hashChainAuth_secure (hOWF : ∃ g : List Bool → List Bool, OneWay g) :
    ∃ f : List Bool → List Bool, OneWay f ∧ ∃ adversary : HashChainForger,
      IsOraclePPT encHashChainOut adversary ∧
        ∀ {d : ℕ → ℕ}, (∃ᶠ n in Filter.atTop, 2 ≤ d n) →
          ¬ Negligible fun n =>
            Game.succProbability (ProbComp.eval (hashChainAuthGame f d adversary n)) := by
  obtain ⟨g₀, hg₀⟩ := hOWF
  obtain ⟨g, hg, hlen⟩ := hg₀.exists_lengthPreserving
  let f := IterateCounterexample.collapse g
  let forger : HashChainForger :=
    fun _ anchor => pure (2, List.replicate ((anchor.length - 4) / 9) false)
  have hPPT : IsOraclePPT encHashChainOut forger := by realize_ppt [forger]
  refine ⟨f, IterateCounterexample.oneWay_collapse hg, forger, hPPT, fun {d} hd hneg => ?_⟩
  refine not_negligible_of_frequently_ge one_ne_zero (hd.mono fun n hn => ?_) hneg
  refine le_of_eq (Game.succProbability_eq_one_iff.mpr ?_).symm
  simp only [hashChainAuthGame, forger, initState, otp, Nat.sub_zero, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.runLogWith, ProbOracleComp.runState_pure,
    StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun seed _ => ?_
  let w := f^[d n - 2] seed
  have hanchor : f^[d n] seed = f^[2] w := by
    rw [show d n = 2 + (d n - 2) by omega, Function.iterate_add_apply]
  have hflen : ∀ u, (f u).length = 3 * u.length + 1 := fun u => by
    rw [IterateCounterexample.length_collapse, hlen]; omega
  have hal : (f^[d n] seed).length = 9 * w.length + 4 := by
    rw [hanchor, Function.iterate_succ_apply', Function.iterate_one, hflen, hflen]; omega
  have htok : (List.replicate (((f^[d n] seed).length - 4) / 9) false).length = w.length := by
    rw [List.length_replicate, hal]; omega
  have hcol : f^[2] (List.replicate (((f^[d n] seed).length - 4) / 9) false) = f^[d n] seed :=
    (IterateCounterexample.iterate_collapse_eq (length := id) hlen 0 htok).trans hanchor.symm
  simp [verifySkip, hashChainFresh, hn, hcol]

/-- Non-oracle fixed-state forger returning `(st.limit - st.step, 0^n)`, breaking
`hashChainStateGame` for iterated collapse functions whenever `s n + 2 ≤ d n`. -/
@[expose] def stateEndForger : HashChainStateForger :=
  fun n st => pure (st.limit - st.step, List.replicate n false)

/-- `stateEndForger` satisfies `WithinHashChainStateControl` with a single polynomially bounded
finite-control profile across all `n`. -/
theorem exists_withinHashChainStateControl_stateEndForger :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinHashChainStateControl n B stateEndForger :=
  exists_withinControlProfile_of_isPPTOn (by realize_ppt [stateEndForger])

/-- **Fixed-state `OneWay` collapse break:** for any fixed-output-length map `g` and
`s n + 2 ≤ d n`, `stateEndForger` wins `hashChainStateGame (IterateCounterexample.collapse g)` with
probability `1`. -/
theorem succProbability_hashChainStateGame_collapse_eq_one {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ input, (g input).length = length input.length)
    (d s : ℕ → ℕ) {n : ℕ} (hds : s n + 2 ≤ d n) :
    Game.succProbability
      (ProbComp.eval (hashChainStateGame (IterateCounterexample.collapse g) d s
        stateEndForger n)) = 1 := by
  have hlt : s n < d n := by omega
  have hpos : 0 < d n - s n := by omega
  have hle : s n + (d n - s n) ≤ d n := by omega
  have hsub : d n - s n - 2 + 2 = d n - s n := by omega
  rw [Game.succProbability_eq_one_iff]
  simp only [hashChainStateGame, stateEndForger, hlt, ite_true, otp, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.pure_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun seed hseed => ?_
  have hxn : (List.replicate n false).length = seed.length := by
    rw [List.length_replicate, BitString.length_of_mem_support_uniformList hseed]
  have hcol :
      (IterateCounterexample.collapse g)^[d n - s n] (List.replicate n false) =
        (IterateCounterexample.collapse g)^[d n - s n] seed := by
    simpa only [hsub] using IterateCounterexample.iterate_collapse_eq hlen (d n - s n - 2) hxn
  simp [verifySkip, hpos, hle, hcol]

/-- Concrete `OneWay` collapse refutation for fixed-state S/KEY: whenever `s n₀ + 2 ≤ d n₀` and
`Within` admits `stateEndForger`, no concrete `Game.SuccWithin` bound strictly below `1` holds for
`hashChainStateGame (IterateCounterexample.collapse g) d s`. -/
theorem not_succWithin_hashChainState_collapse_of_lt_one {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hlen : ∀ input, (g input).length = length input.length)
    (d s : ℕ → ℕ) {Resource : Type*} (Within : ℕ → Resource → HashChainStateForger → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (hds : s n₀ + 2 ≤ d n₀)
    (hWithin : Within n₀ r₀ stateEndForger) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
      (fun adv n => ProbComp.eval (hashChainStateGame (IterateCounterexample.collapse g) d s adv n))
      Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ stateEndForger hWithin
    (by simpa [succProbability_hashChainStateGame_collapse_eq_one hlen d s hds] using hε)

/-- **Conditional `OneWay` vs `OneWayPermutation` separation for fixed-state S/KEY:** assuming
one-way functions exist (`hOWF : ∃ g, OneWay g`), there exist a single length-expanding `OneWay`
function `f` (dropping both `hlen` and `hfBij` of `OneWayPermutation`) and a single
schedule-independent non-oracle finite-control `HashChainStateForger` (hence uniform strict PPT
via `ControlTime.isPPTOn_of_withinControlProfile`) whose `hashChainStateGame f d s` success
probability is non-negligible (exact `1` whenever `s n + 2 ≤ d n`) for **every** schedule pair
`(d, s)` with `s n + 2 ≤ d n` frequently, with no computability assumptions on `d` or `s`. -/
theorem exists_oneWay_not_hashChainState_secure (hOWF : ∃ g : List Bool → List Bool, OneWay g) :
    ∃ f : List Bool → List Bool, OneWay f ∧ ∃ adversary : HashChainStateForger,
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ n, WithinHashChainStateControl n B adversary) ∧
      ∀ {d s : ℕ → ℕ}, (∃ᶠ n in Filter.atTop, s n + 2 ≤ d n) →
        ¬ Negligible fun n =>
          Game.succProbability (ProbComp.eval (hashChainStateGame f d s adversary n)) := by
  obtain ⟨g₀, hg₀⟩ := hOWF
  obtain ⟨g, hg, hlen⟩ := hg₀.exists_lengthPreserving
  refine ⟨IterateCounterexample.collapse g, IterateCounterexample.oneWay_collapse hg,
    stateEndForger, exists_withinHashChainStateControl_stateEndForger, fun hds hneg => ?_⟩
  exact not_negligible_of_frequently_ge one_ne_zero
    (hds.mono fun _ hn =>
      (succProbability_hashChainStateGame_collapse_eq_one (length := id) hlen _ _ hn).ge)
    hneg

end Cslib.Crypto
