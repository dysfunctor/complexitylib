/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.Amplification
public import CslibFrontier.Crypto.Computational.OneWay.Control
public import CslibFrontier.Crypto.Computational.OneWay.WeakNotStrong
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Computational.OneWay.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.List.All
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Control Bounds and Separations for One-Way Function Amplification

Per-`IsPPT`-adversary finite-control amplification steps and exact concrete boundary separations
over `CslibFrontier/Crypto/Computational/OneWay/Amplification.lean`, reusing
`Cslib.Crypto.WithinInversionControl` (`OneWay.Control`) and `OneWay.Concrete`
(`#4088`, `#5285`):

1. **Per-adversary existential finite-control amplification steps (`OneWayAmplification`):**
   Given any uniform strict-PPT (`IsPPT encBits`) inverter `A` attacking `parallelCore` (or
   `OneWayReindex.reindex`), `exists_controlProfile_amplificationInverter`,
   `exists_controlProfile_familyInversion_parallelCore_le`, and
   `exists_controlProfile_inversionGame_reindex_parallelCore_le` certify an existential
   polynomially bounded `ControlProfile` `B` (chosen once per `(f, q, p, A)` before quantifying
   over `{εWeak}` / `hweak` and `M` so saturation cannot depend on `εWeak` or `n`; at any single
   fixed `n`, `B` is still existential per `A` with no explicit `ControlProfile → ControlProfile`
   resource map) bounding `A`'s success probability by `(1 / 2) ^ (n + 1) + 1 / (2 * p n)` whenever
   `εWeak (n + 1) B ≤ 1 - 1 / q (n + 1)`.
   *Scope limitation (`#4088`, `#5285`):* `ControlTime.Composition` has no multi-trial loop
   combinator yet, so `B` is extracted existentially via `exists_withinControlProfile_of_isPPTOn`
   for each fixed `A : IsPPT encBits` rather than produced by an explicit
   `ControlProfile → ControlProfile` resource map. For asymptotic strong one-wayness recovery,
   `oneWay_reindex_parallelCore_of_controlWithin` goes directly through
   `WeakOneWayAt` / `weakOneWayAt_of_controlWithin` and
   `familyInversionGame_parallelCore_negligible`.
2. **Quantitative boundary collapses (`OneWayAmplification`):**
   - Zero block count (`k n = 0`) and zero block width (`w n = 0`, arbitrary schedule `m`): exact
     `= 1` break via `fun _ _ => pure []`
     (`succProbability_familyInversion_parallelCore_k_zero_eq_one`,
     `succProbability_familyInversion_parallelCore_w_zero_eq_one`).
   - Constant block width (`w n = w₀`) with arbitrary growing `k n` and arbitrary `f` with
     `w₀`-bit output width `outW₀`: exact `= 1` break via the uniform strict-PPT enumerative
     solver `smallWidthBlockSolver`
     (`succProbability_familyInversion_parallelCore_constWidth_eq_one`)
     and asymptotic `IsPPT` refutation without requiring `f` or `k` to be polytime
     (`not_negligible_familyInversion_parallelCore_constWidth`).
   - Constant/bounded block count (`k n ≤ K`, arbitrary `w : ℕ → ℕ`) on `OneWayEasyHalf.easyHalf`:
     uniform strict-PPT `fun _ y => pure y` succeeds with probability at least `(2 : ℝ≥0)⁻¹ ^ k n`
     for every `f` (`inv_two_pow_le_succProbability_familyInversion_parallelCore_easyHalf`),
     refuting `Negligible` inversion probability
     (`not_negligible_familyInversion_parallelCore_constBlocks_easyHalf`).

## Main definitions

* `Cslib.Crypto.OneWayAmplification.smallWidthBlockSolver`: fixed-width enumerative block-preimage
  inverter over `BitString.enumList w₀`.

## Main results

* `Cslib.Crypto.OneWayAmplification.exists_controlProfile_amplificationInverter`,
  `Cslib.Crypto.OneWayAmplification.exists_controlProfile_familyInversion_parallelCore_le`,
  `Cslib.Crypto.OneWayAmplification.exists_controlProfile_inversionGame_reindex_parallelCore_le`,
  `Cslib.Crypto.OneWayAmplification.oneWay_reindex_parallelCore_of_controlWithin`: per-adversary
  finite-control amplification steps and asymptotic strong-OWF recovery.
* `Cslib.Crypto.OneWayAmplification.succProbability_familyInversion_parallelCore_k_zero_eq_one`,
  `Cslib.Crypto.OneWayAmplification.succProbability_familyInversion_parallelCore_w_zero_eq_one`,
  `Cslib.Crypto.OneWayAmplification.isPPT_smallWidthBlockSolver`,
  `Cslib.Crypto.OneWayAmplification.succProbability_familyInversion_parallelCore_constWidth_eq_one`,
  `Cslib.Crypto.OneWayAmplification.not_negligible_familyInversion_parallelCore_constWidth`,
  `OneWayAmplification.inv_two_pow_le_succProbability_familyInversion_parallelCore_easyHalf`,
  `OneWayAmplification.not_negligible_familyInversion_parallelCore_constBlocks_easyHalf`:
  quantitative parameter-regime collapses for `parallelCore`.

## References

* [A. C. Yao, *Theory and Application of Trapdoor Functions*][Yao1982].
* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Section 2.3,
  Theorem 2.3.2.
* [Y. Liu and R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020],
  Section 2.1, Theorem 2.3 (`arXiv:2009.11514v1`).
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2007DraftR4],
  Exercise 7.3 (`r4.pdf`).
-/

public section

namespace Cslib.Crypto.OneWayAmplification

open Filter Probability Probability.ControlTime BitString Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Per-adversary finite-control amplification steps and asymptotic recovery -/

private theorem reindex_parallelCore_certs {f : List Bool → List Bool} {q : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hq_pt : ComputableInPolyTime q encUnary encUnary) (hq_pos : ∀ n, 0 < q (n + 1)) :
    ComputableInPolyTime (fun n => (2 * q (n + 1) * (n + 1)) * (n + 1)) encUnary encUnary ∧
      (∀ n, n + 1 ≤ (2 * q (n + 1) * (n + 1)) * (n + 1)) ∧
      ComputableInPolyTime (fun z : ℕ × List Bool =>
        parallelCore (fun n => 2 * q (n + 1) * (n + 1)) (fun n => n + 1) f z.1 z.2)
        (encProd encUnary encBits) encBits := by
  refine ⟨by fun_prop, fun n => ?_, by realize_ppt [parallelCore]⟩
  exact Nat.le_mul_of_pos_left (n + 1)
    (Nat.mul_pos (Nat.mul_pos (by decide) (hq_pos n)) (Nat.succ_pos n))

/-- Per-adversary finite-control amplification step (`#4088`, `#5285`; no explicit
`ControlProfile → ControlProfile` resource map): for any fixed-output-length `f` and any uniform
strict-PPT adversary `A` attacking `parallelCore`, existentially yields an amplification inverter
`inv` and a polynomially bounded `ControlProfile` `B` admitting `inv` (`WithinInversionControl`),
forcing `A`'s inversion probability at `n` to be at most `(1 / 2) ^ (n + 1) + 1 / (2 * p n)`
whenever `inv` succeeds with probability at most `1 - 1 / q (n + 1)`. -/
theorem exists_controlProfile_amplificationInverter {f : List Bool → List Bool}
    {outLen q p : ℕ → ℕ} (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (hq_pt : ComputableInPolyTime q encUnary encUnary) (hq_pos : ∀ n, 0 < q (n + 1))
    (hp_pt : ComputableInPolyTime p encUnary encUnary) (hp_pos : ∀ n, 0 < p n)
    (A : Inverter) (hA : IsPPT encBits A) :
    ∃ (inv : Inverter) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      (∀ N, WithinInversionControl N B inv) ∧
      ∀ n : ℕ,
        (Game.succProbability (ProbComp.eval (inversionGame f inv (n + 1))) : ℝ) ≤
          1 - 1 / ((q (n + 1) : ℕ) : ℝ) →
        (Game.succProbability (ProbComp.eval
          (OneWayReindex.familyInversionGame
            (fun n => (2 * q (n + 1) * (n + 1)) * (n + 1))
            (parallelCore (fun n => 2 * q (n + 1) * (n + 1)) (fun n => n + 1) f) A n)) : ℝ) ≤
          (1 / 2 : ℝ) ^ (n + 1) + 1 / (2 * (p n : ℝ)) := by
  have houtLen := PRG.polyTime_length hf hlen
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := hA.on.exists_total_seeded_evaluator
  let inv := amplificationTrialInverter q p outLen f cA dA evalA
  have hinv_ppt : IsPPT encBits inv :=
    isPPT_amplificationTrialInverter hf houtLen hq_pt hp_pt hevalA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hinv_ppt.on
  refine ⟨inv, B, hB, hw, fun n hn => ?_⟩
  exact familyInversion_parallelCore_of_reduction_le hlen n (hq_pos n) (hp_pos n)
    (fun a coinsLen hb => hlawA a coinsLen hb) hn

/-- Per-adversary existential-profile direct-product amplification step (after `[LiuPass2020]`,
Theorem 2.3; `[Goldreich2001]`, Theorem 2.3.2; `#4088`, `#5285`): for each uniform strict-PPT
inverter `A` against `parallelCore`, yields a polynomially bounded `ControlProfile` `B` (fixed
independently of `εWeak` and `hweak`) such that for every finite-control weak one-wayness bound
`(WithinInversionControl, εWeak)` on `f`, `εWeak (n + 1) B ≤ 1 - 1 / q (n + 1)` forces `A`'s
success probability at `n` to be at most `(1 / 2) ^ (n + 1) + 1 / (2 * p n)`. -/
theorem exists_controlProfile_familyInversion_parallelCore_le {f : List Bool → List Bool}
    {outLen q p : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (hq_pt : ComputableInPolyTime q encUnary encUnary) (hq_pos : ∀ n, 0 < q (n + 1))
    (hp_pt : ComputableInPolyTime p encUnary encUnary) (hp_pos : ∀ n, 0 < p n)
    (A : Inverter) (hA : IsPPT encBits A) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εWeak : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
          WithinInversionControl εWeak →
        ∀ n : ℕ, (εWeak (n + 1) B : ℝ) ≤ 1 - 1 / ((q (n + 1) : ℕ) : ℝ) →
          (Game.succProbability (ProbComp.eval
            (OneWayReindex.familyInversionGame
              (fun n => (2 * q (n + 1) * (n + 1)) * (n + 1))
              (parallelCore (fun n => 2 * q (n + 1) * (n + 1)) (fun n => n + 1) f) A n)) : ℝ) ≤
            (1 / 2 : ℝ) ^ (n + 1) + 1 / (2 * (p n : ℝ)) := by
  obtain ⟨inv, B, hB, hw, hbound⟩ := exists_controlProfile_amplificationInverter
    hf hlen hq_pt hq_pos hp_pt hp_pos A hA
  refine ⟨B, hB, fun {εWeak} hweak n hn => hbound n ?_⟩
  exact (NNReal.coe_le_coe.mpr (hweak (n + 1) B inv (hw (n + 1)))).trans hn

/-- Per-adversary existential-profile bound step (not the cited result) for
`OneWayReindex.reindex m (parallelCore k w f)` in `inversionGame` (after `[LiuPass2020]`,
Theorem 2.3; `[Goldreich2001]`, Theorem 2.3.2; `#4088`, `#5285`): certifies a polynomially bounded
`ControlProfile` `B` (independent of `εWeak`, `hweak`, and `M ≥ m 0`) bounding `A` at every input
length `M ≥ m 0` whenever `εWeak (param + 1) B ≤ 1 - 1 / q (param + 1)`. -/
theorem exists_controlProfile_inversionGame_reindex_parallelCore_le
    {f : List Bool → List Bool} {outLen q p : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (hq_pt : ComputableInPolyTime q encUnary encUnary) (hq_pos : ∀ n, 0 < q (n + 1))
    (hp_pt : ComputableInPolyTime p encUnary encUnary) (hp_pos : ∀ n, 0 < p n)
    (A : Inverter) (hA : IsPPT encBits A) :
    let m : ℕ → ℕ := fun n => (2 * q (n + 1) * (n + 1)) * (n + 1)
    let core := parallelCore (fun n => 2 * q (n + 1) * (n + 1)) (fun n => n + 1) f
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {εWeak : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
          WithinInversionControl εWeak →
        ∀ {M : ℕ}, m 0 ≤ M →
          let n := GeneratorReindex.parameter m M
          (εWeak (n + 1) B : ℝ) ≤ 1 - 1 / ((q (n + 1) : ℕ) : ℝ) →
          (Game.succProbability (ProbComp.eval
            (inversionGame (OneWayReindex.reindex m core) A M)) : ℝ) ≤
            (1 / 2 : ℝ) ^ (n + 1) + 1 / (2 * (p n : ℝ)) := by
  obtain ⟨hm_pt, hm_ge, hcore_pt⟩ := reindex_parallelCore_certs hf hq_pt hq_pos
  obtain ⟨familyAdv, hfamilyPPT, hred⟩ :=
    OneWayReindex.exists_familyInverter_inversion_le hm_pt hm_ge hcore_pt A hA
  obtain ⟨B, hB, hbound⟩ := exists_controlProfile_familyInversion_parallelCore_le
    hf hlen hq_pt hq_pos hp_pt hp_pos familyAdv hfamilyPPT
  refine ⟨B, hB, fun {εWeak} hweak {M} hM0 hn => ?_⟩
  exact (NNReal.coe_le_coe.mpr (hred hM0)).trans (hbound hweak _ hn)

/-- Recover asymptotic `OneWay` on `OneWayReindex.reindex m (parallelCore k w f)` directly from
finite-control weak one-wayness of `f` against `WithinInversionControl` via
`weakOneWayAt_of_controlWithin` and `familyInversionGame_parallelCore_negligible`. -/
theorem oneWay_reindex_parallelCore_of_controlWithin {f : List Bool → List Bool}
    {outLen : ℕ → ℕ} {q : Polynomial ℕ} {εWeak : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (hq_pos : ∀ N, 0 < q.eval N)
    (hweak : Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
      WithinInversionControl εWeak)
    (hlt : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ N in atTop, (εWeak N B : ℝ) < 1 - 1 / ((q.eval N : ℕ) : ℝ)) :
    OneWay (OneWayReindex.reindex
      (fun n => (2 * q.eval (n + 1) * (n + 1)) * (n + 1))
      (parallelCore (fun n => 2 * q.eval (n + 1) * (n + 1)) (fun n => n + 1) f)) := by
  have houtLen := PRG.polyTime_length hf hlen
  obtain ⟨hm_pt, hm_ge, hcore_pt⟩ := reindex_parallelCore_certs hf
    (q := fun n => q.eval n) (by fun_prop) fun n => hq_pos (n + 1)
  have hweakAt : WeakOneWayAt f (fun N => 1 / ((q.eval N : ℕ) : ℝ)) :=
    weakOneWayAt_of_controlWithin hf hweak hlt
  exact OneWayReindex.oneWay hm_pt hm_ge hcore_pt fun A hA =>
    familyInversionGame_parallelCore_negligible houtLen hlen hq_pos hweakAt A hA

/-! ### 2. Quantitative boundary collapses for `parallelCore` -/

/-- Select the first input `x` matching `row` from a precomputed finite lookup table
`(BitString.enumList w₀).map fun z => (z, f z)`. -/
private def tableLookup (table : List (List Bool × List Bool)) (row : List Bool) : List Bool :=
  ((table.filter fun p => p.2 == row).headD ([], [])).1

/-- Deterministic exhaustive block-preimage inverter for fixed input block width `w₀` and
output block width `outW₀`: splits `y` into `y.length / outW₀` output blocks of width `outW₀`
via `BitString.listRows`, searches the static `2 ^ w₀`-entry enumeration `BitString.enumList w₀`
for an `f`-preimage of each block, and flattens the resulting `w₀`-bit candidates. -/
@[expose] def smallWidthBlockSolver (f : List Bool → List Bool) (outW₀ w₀ : ℕ) : Inverter :=
  fun _ y => pure (((BitString.listRows (y.length / outW₀) outW₀ y).map fun row =>
    pickPreimage f row (BitString.enumList w₀)).flatten)

private theorem smallWidthBlockSolver_eq_tableLookup (f : List Bool → List Bool) (outW₀ w₀ : ℕ) :
    smallWidthBlockSolver f outW₀ w₀ = fun _ y =>
      pure (((BitString.listRows (y.length / outW₀) outW₀ y).map
        (tableLookup ((BitString.enumList w₀).map fun z => (z, f z)))).flatten) := by
  unfold smallWidthBlockSolver
  funext _ y
  congr 2
  refine List.map_congr_left fun row _ => ?_
  unfold pickPreimage tableLookup
  induction BitString.enumList w₀ with
  | nil => simp [List.headD]
  | cons z zs ih =>
    by_cases h : f z == row
    · simp [h, List.headD]
    · simp only [List.map_cons, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, ih]

/-- For every fixed `(outW₀, w₀)` and arbitrary `f : List Bool → List Bool`,
`smallWidthBlockSolver f outW₀ w₀` is uniformly strict PPT (`f` is only evaluated on the fixed
constant list `BitString.enumList w₀`). -/
theorem isPPT_smallWidthBlockSolver (f : List Bool → List Bool) (outW₀ w₀ : ℕ) :
    IsPPT encBits (smallWidthBlockSolver f outW₀ w₀) := by
  let table : List (List Bool × List Bool) := (BitString.enumList w₀).map fun z => (z, f z)
  have htab : ComputableInPolyTime
      (fun _ : ℕ × List Bool => table)
      (encProd encUnary encBits) (encList (encProd encBits encBits)) :=
    ComputableInPolyTime.const _
  rw [smallWidthBlockSolver_eq_tableLookup]
  realize_ppt [tableLookup]

/-- **Zero-block collapse (`k n = 0`)**: when `k n = 0`, `parallelCore` ignores its input and maps
every string to `[]`, so `fun _ _ => pure []` succeeds with exact probability `1`. -/
theorem succProbability_familyInversion_parallelCore_k_zero_eq_one
    {k w m : ℕ → ℕ} (f : List Bool → List Bool) {n : ℕ} (hk : k n = 0) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame m (parallelCore k w f) (fun _ _ => pure []) n)) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr ?_
  simp only [OneWayReindex.familyInversionGame, parallelCore, hk, List.range_zero, List.flatMap_nil,
    beq_self_eq_true, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
    PMF.pure_bind]
  exact PMF.bind_const _ _

/-- **Zero-width collapse (`w n = 0`)**: when `w n = 0`, every `BitString.listRow 0 j _` is `[]`
for any schedule `m : ℕ → ℕ`, so `fun _ _ => pure []` wins with exact probability `1`. -/
theorem succProbability_familyInversion_parallelCore_w_zero_eq_one
    {k w : ℕ → ℕ} (m : ℕ → ℕ) (f : List Bool → List Bool) {n : ℕ} (hw : w n = 0) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame m (parallelCore k w f) (fun _ _ => pure []) n)) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr ?_
  simp only [OneWayReindex.familyInversionGame, parallelCore, hw, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.pure_bind]
  have hrow_nil : ∀ (j : ℕ) (L : List Bool), BitString.listRow 0 j L = [] := fun j L =>
    List.eq_nil_of_length_eq_zero (BitString.length_listRow 0 j L)
  simp [hrow_nil, PMF.bind_const]

private theorem length_parallelCore_constWidth {k : ℕ → ℕ} {outW₀ w₀ : ℕ}
    {f : List Bool → List Bool} (hlen : ∀ x, x.length = w₀ → (f x).length = outW₀)
    (n : ℕ) (X : List Bool) :
    (parallelCore k (fun _ => w₀) f n X).length = k n * outW₀ := by
  simp [parallelCore, List.length_flatMap, hlen _ (BitString.length_listRow _ _ _)]

private theorem listRow_parallelCore_constWidth {k : ℕ → ℕ} {outW₀ w₀ : ℕ}
    {f : List Bool → List Bool} (hlen : ∀ x, x.length = w₀ → (f x).length = outW₀)
    (n : ℕ) (X : List Bool) {j : ℕ} (hj : j < k n) :
    BitString.listRow outW₀ j (parallelCore k (fun _ => w₀) f n X) =
      f (BitString.listRow w₀ j X) := by
  have h := BitString.listRow_flatMap_append (width := outW₀)
    (fun i => f (BitString.listRow w₀ i X)) (List.range (k n))
    (fun i _ => hlen _ (BitString.length_listRow _ _ _)) [] j (by simpa using hj)
  simpa [parallelCore] using h

private theorem eval_smallWidthBlockSolver_parallelCore {f : List Bool → List Bool}
    {outW₀ w₀ : ℕ} {k : ℕ → ℕ} (n : ℕ)
    (hlen : ∀ x, x.length = w₀ → (f x).length = outW₀) (X : List Bool) :
    let cand := (((BitString.listRows (k n) outW₀
      (parallelCore k (fun _ => w₀) f n X)).map fun row =>
        pickPreimage f row (BitString.enumList w₀)).flatten)
    parallelCore k (fun _ => w₀) f n (cand.take (k n * w₀)) =
      parallelCore k (fun _ => w₀) f n X := by
  intro cand
  let blk := fun row : List Bool => pickPreimage f row (BitString.enumList w₀)
  let rows := BitString.listRows (k n) outW₀ (parallelCore k (fun _ => w₀) f n X)
  have hblk : ∀ j (hj : j < k n),
      f (blk (BitString.listRow outW₀ j (parallelCore k (fun _ => w₀) f n X))) =
        f (BitString.listRow w₀ j X) ∧
      (blk (BitString.listRow outW₀ j (parallelCore k (fun _ => w₀) f n X))).length = w₀ := by
    intro j hj
    have hxj_mem : BitString.listRow w₀ j X ∈ BitString.enumList w₀ :=
      BitString.mem_enumList.mpr (BitString.length_listRow w₀ j X)
    rw [listRow_parallelCore_constWidth hlen n X hj]
    exact ⟨eval_pickPreimage hxj_mem rfl,
      BitString.mem_enumList.mp (mem_pickPreimage_of_exists hxj_mem rfl)⟩
  have hlen_map : ∀ z ∈ rows.map blk, z.length = w₀ := by
    intro z hz
    obtain ⟨row, hrow_mem, rfl⟩ := List.mem_map.mp hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hrow_mem
    exact (hblk j (List.mem_range.mp hj)).2
  rw [parallelCore_take]
  unfold parallelCore
  refine List.flatMap_congr fun j hj => ?_
  have hj_lt : j < k n := List.mem_range.mp hj
  have hj_map : j < (rows.map blk).length := by
    dsimp [rows]; rw [List.length_map, BitString.length_listRows]; exact hj_lt
  have hrow_eq : BitString.listRow w₀ j cand =
      blk (BitString.listRow outW₀ j (parallelCore k (fun _ => w₀) f n X)) := by
    have hflat := BitString.listRow_flatten (width := w₀) (words := rows.map blk)
      hlen_map hj_map
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_map, Option.getD_some,
      List.getElem_map] at hflat
    simpa [cand, rows, BitString.listRows] using hflat
  rw [hrow_eq]
  exact (hblk j hj_lt).1

/-- **Constant-width brute-force break**: for any fixed block width `w₀ : ℕ` and any `f` mapping
`w₀`-bit inputs to `outW₀`-bit outputs, `smallWidthBlockSolver f outW₀ w₀` recovers a preimage of
every `k n`-block challenge with exact probability `1`. -/
theorem succProbability_familyInversion_parallelCore_constWidth_eq_one
    {f : List Bool → List Bool} {k : ℕ → ℕ} (outW₀ w₀ n : ℕ)
    (hlen : ∀ x, x.length = w₀ → (f x).length = outW₀) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => k idx * w₀)
        (parallelCore k (fun _ => w₀) f) (smallWidthBlockSolver f outW₀ w₀) n)) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr ?_
  unfold OneWayReindex.familyInversionGame smallWidthBlockSolver
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun X _ => ?_).trans
    (PMF.bind_const _ _)
  rcases Nat.eq_zero_or_pos outW₀ with rfl | hpos
  · have hnil : ∀ L, parallelCore k (fun _ => w₀) f n L = [] := fun L =>
      List.eq_nil_of_length_eq_zero (by simpa using length_parallelCore_constWidth hlen n L)
    simp [hnil]
  · have hdiv : (parallelCore k (fun _ => w₀) f n X).length / outW₀ = k n := by
      rw [length_parallelCore_constWidth hlen n X, Nat.mul_div_cancel _ hpos]
    simp [hdiv, eval_smallWidthBlockSolver_parallelCore (k := k) n hlen X]

/-- Asymptotic refutation for constant block width `w n = w₀`: for any `k : ℕ → ℕ` and any
`f : List Bool → List Bool` mapping `w₀`-bit inputs to fixed `outW₀`-bit outputs (`hlen`, requiring
neither `f` nor `k` to be computable), `parallelCore k (fun _ => w₀) f` never satisfies
`Negligible` inversion probability against `IsPPT` adversaries. -/
theorem not_negligible_familyInversion_parallelCore_constWidth {f : List Bool → List Bool}
    {k : ℕ → ℕ} (outW₀ w₀ : ℕ) (hlen : ∀ x, x.length = w₀ → (f x).length = outW₀) :
    ¬ (∀ adv : Inverter, IsPPT encBits adv →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame (fun idx => k idx * w₀)
          (parallelCore k (fun _ => w₀) f) adv n)))) := by
  intro hneg
  have hsucc : ∀ n, Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => k idx * w₀)
        (parallelCore k (fun _ => w₀) f) (smallWidthBlockSolver f outW₀ w₀) n)) = 1 := fun n =>
    succProbability_familyInversion_parallelCore_constWidth_eq_one outW₀ w₀ n hlen
  have hnegl := hneg (smallWidthBlockSolver f outW₀ w₀) (isPPT_smallWidthBlockSolver f outW₀ w₀)
  exact not_negligible_const one_ne_zero (by simpa [hsucc] using hnegl)

/-- **Block-count `easyHalf` direct-product separation**: for arbitrary `k w : ℕ → ℕ` and
`f : List Bool → List Bool`, returning the challenge via `fun _ y => pure y` wins
`familyInversionGame` on `parallelCore k w (OneWayEasyHalf.easyHalf f)` with probability at
least `(2 : ℝ≥0)⁻¹ ^ k n` (equal to `1` when `w n = 0`). -/
theorem inv_two_pow_le_succProbability_familyInversion_parallelCore_easyHalf
    (k w : ℕ → ℕ) (f : List Bool → List Bool) (n : ℕ) :
    ((2 : ℝ≥0)⁻¹) ^ k n ≤ Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => k idx * w idx)
        (parallelCore k w (OneWayEasyHalf.easyHalf f)) (fun _ y => pure y) n)) := by
  rcases Nat.eq_zero_or_pos (w n) with hw0 | hw
  · have h1 : Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame (fun idx => k idx * w idx)
          (parallelCore k w (OneWayEasyHalf.easyHalf f)) (fun _ y => pure y) n)) = 1 := by
      refine Game.succProbability_eq_one_iff.mpr ?_
      simp only [OneWayReindex.familyInversionGame, hw0, mul_zero, List.take_zero,
        ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.pure_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun X hX => ?_).trans (PMF.bind_const _ _)
      rw [List.eq_nil_of_length_eq_zero (BitString.length_of_mem_support_uniformList hX),
        beq_self_eq_true]
    exact (pow_le_one₀ (by positivity) (by norm_num)).trans_eq h1.symm
  · refine Game.le_succProbability_iff_le_apply_true.mpr ?_
    obtain ⟨u, hu⟩ : ∃ u, w n = u + 1 := ⟨w n - 1, by omega⟩
    have hhead : ((BitString.uniformList (w n)).map (fun x => x.headD false)) true =
        ((2 : ℝ≥0)⁻¹ : ENNReal) := by
      simp [hu, BitString.uniformList_succ, pmf_norm]
    have hall : (((BitString.uniformList (k n * w n)).map fun X =>
        (List.range (k n)).all fun j => (BitString.listRow (w n) j X).headD false) true) =
        (((2 : ℝ≥0)⁻¹ : ENNReal) ^ k n) := by
      rw [BitString.uniformList_all_listRow_true (k n) (w n) (fun x => x.headD false), hhead]
    have hle : (((BitString.uniformList (k n * w n)).map fun X =>
        (List.range (k n)).all fun j => (BitString.listRow (w n) j X).headD false) true) ≤
        (ProbComp.eval (OneWayReindex.familyInversionGame (fun idx => k idx * w idx)
          (parallelCore k w (OneWayEasyHalf.easyHalf f)) (fun _ y => pure y) n)) true := by
      simp only [OneWayReindex.familyInversionGame, ProbComp.eval_bind,
        BitString.eval_sampleList, ProbComp.eval_pure, PMF.pure_bind]
      change ((BitString.uniformList (k n * w n)).map _) true ≤
        ((BitString.uniformList (k n * w n)).map _) true
      refine Cslib.Probability.PMF.map_true_mono _ fun X hX htrue => ?_
      have hX_len : X.length = k n * w n := BitString.length_of_mem_support_uniformList hX
      have hblocks : ∀ j ∈ List.range (k n),
          OneWayEasyHalf.easyHalf f (BitString.listRow (w n) j X) =
            BitString.listRow (w n) j X := fun j hj => by
        simp only [OneWayEasyHalf.easyHalf, List.all_eq_true.mp htrue j hj, ↓reduceIte]
      have hpar_eq : parallelCore k w (OneWayEasyHalf.easyHalf f) n X = X := by
        have hflat : (List.range (k n)).flatMap (fun j => BitString.listRow (w n) j X) = X := by
          simpa [BitString.listRows, List.flatten_eq_flatMap, List.flatMap_map] using
            BitString.flatten_listRows_of_length hX_len
        calc
          parallelCore k w (OneWayEasyHalf.easyHalf f) n X
            = (List.range (k n)).flatMap (fun j =>
                OneWayEasyHalf.easyHalf f (BitString.listRow (w n) j X)) := rfl
          _ = (List.range (k n)).flatMap (fun j => BitString.listRow (w n) j X) :=
                List.flatMap_congr hblocks
          _ = X := hflat
      rw [hpar_eq, List.take_of_length_le hX_len.le, hpar_eq, beq_self_eq_true]
    rw [hall] at hle
    rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
    exact hle

/-- Asymptotic refutation for bounded block count `k n ≤ K` with arbitrary block width
`w : ℕ → ℕ` on `OneWayEasyHalf.easyHalf f`: `parallelCore k w (easyHalf f)` does not have
`Negligible` inversion probability against `IsPPT` adversaries. -/
theorem not_negligible_familyInversion_parallelCore_constBlocks_easyHalf
    (K : ℕ) {k : ℕ → ℕ} (w : ℕ → ℕ) (hk : ∀ n, k n ≤ K) (f : List Bool → List Bool) :
    ¬ (∀ adv : Inverter, IsPPT encBits adv →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame (fun idx => k idx * w idx)
          (parallelCore k w (OneWayEasyHalf.easyHalf f)) adv n)))) := by
  intro hneg
  have hge : ∀ n, ((2 : ℝ≥0)⁻¹) ^ K ≤ Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => k idx * w idx)
        (parallelCore k w (OneWayEasyHalf.easyHalf f)) (fun _ y => pure y) n)) := fun n =>
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (hk n)).trans
      (inv_two_pow_le_succProbability_familyInversion_parallelCore_easyHalf k w f n)
  have hnegl := hneg (fun _ y => pure y) (by ppt)
  exact not_negligible_const (pow_ne_zero K (by norm_num)) (negligible_of_le hnegl hge)

end Cslib.Crypto.OneWayAmplification
