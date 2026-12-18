/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `AC⁰` lower bound for `k`-clique (after Rossman 2008)

This module proves a strengthening of Rossman's constant-depth circuit lower bound for fixed
`k ≥ 3` [Rossman2008, Theorem 1.2, p. 722]. It assembles the multi-layer `SignedPairDNF`
approximation from `Approximation.lean` with:

1. **Elementary asymptotic helpers** (`eventually_mul_rpow_le`, `eventually_rpow_exp_neg_le`) and
   asymptotic parameter instantiation (`exists_paramsLayerBudget`) showing that every condition in
   `ParamsLayerBudget` holds uniformly for all sufficiently large `n` and all circuits of AND/OR
   gate count at most `n ^ ((k + 1) / 4 - η)`.
2. **Vertex-subsample weight concentration** (`weight_concentrates`, using
   `BernoulliSubset.bernProb_card_dev_ge`):
   under `U_d ~ Bernoulli(Q)` with `Q = n ^ (-d * βStep)` (`d * βStep < 1`), the normalized
   `k`-subset weight `(#U_d).choose k / (n.choose k * Q ^ k)` concentrates in `L¹` around `1`.
3. **Final `SignedPairDNF` indistinguishability and main lower bounds**:
   * `rossman_avg_distinguish_le`: average-case indistinguishability on `G(n, n ^ (-2 / (k - 1)))`
     versus `G(n, n ^ (-2 / (k - 1))) ∪ K_k` for any depth-`d` `Unbounded.signature` circuit of
     AND/OR gate count `C.program.cost Unbounded.andOrCost ≤ n ^ ((k + 1) / 4 - η)`.
   * `clique_size_lower_bound`: unconditional worst-case AND/OR gate-count lower bound
     `(n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) < (C.program.cost Unbounded.andOrCost : ℝ)` for `k ≥ 3`,
     `d : ℕ`, `η > 0`, and sufficiently large `n`.
   * `cliqueTwoCircuit` / `clique_two_depth_one_size_one`: concrete 1-gate, AND/OR-depth-1 circuit
     computing `clique n 2`, establishing sharpness of the `k ≥ 3` threshold.

## Model and conventions

Formalization after [Rossman2008]:

* **Circuit model & size**: canonical unbounded fan-in Boolean DAGs
  `Circuit Unbounded.signature (edgeCount n) 1` (`Cslib.Circuits.Boolean.Unbounded`), with size
  measured by `C.program.cost Unbounded.andOrCost` (counting AND and OR gates with `.not` gates
  free; at most total gate count `C.size`, so the lower bound is strictly stronger than an
  all-gate size bound and unaffected by input-negation layers).
* **Depth measure**: `C.depthWith Unbounded.andOrCost` counts AND/OR layers (matching the
  free-`.not` size metric), while Rossman's depth counts every gate. The weighted depth is at most
  the source's depth by `Circuit.depthWith_le_depth` and `Unbounded.andOrCost_le_one`.
* **Graph encoding & distributions**: `n`-vertex simple graphs encoded as `BitString (edgeCount n)`
  via `toBitString` / `toBitString_edgeEquiv`; `G(n, n ^ (-2 / (k - 1)))` via `bernProb univ` /
  `bernExpect univ` (`BernoulliSubset`) at `p = n ^ (-cliqueAlpha k)`, and planted `k`-clique via
  `sliceProb univ k` over `plantClique G X`.
* **Parameter schedules**: width schedules (`widthAt`, `rRaw`, `rPosMax`), subsampling/spread
  exponents (`βStep`, `ε_γ`, `ε_sh`, `δ`, `s`, `m` in `ParamSetup`), and asymptotic thresholds
  (`∀ᶠ n in Filter.atTop`) are constructed for arbitrary `k ≥ 3`, `d : ℕ`, `η > 0`, `ε > 0`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.cliqueTwoCircuit`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.rossman_avg_distinguish_le`.
* `Cslib.Circuits.Boolean.RossmanClique.clique_size_lower_bound`.
* `Cslib.Circuits.Boolean.RossmanClique.clique_two_depth_one_size_one`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Filter Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean

/-! ### Section 1: Elementary asymptotic and binomial helpers -/

/-- Lower bound on `(m.choose k : ℝ)` via `m.descFactorial k ≥ (m - k) ^ k`. -/
private theorem choose_ge_sub_pow_div_factorial {m k : ℕ} (hkm : k ≤ m) :
    ((m - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (m.choose k : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
  have hnat : (m - k) ^ k ≤ m.choose k * k.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.descFactorial_succ]
      have h1 : m - (k + 1) ≤ m - k := by omega
      exact Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h1 k).trans (ih (by omega)))
  exact_mod_cast hnat

/-- Monotonicity of `rRaw s (widthAt s ℓ)` in the layer index `ℓ ≤ d`. -/
private theorem rRaw_widthAt_le {s ℓ d : ℕ} (hs : 1 ≤ s) (hℓ : ℓ ≤ d) :
    rRaw s (widthAt s ℓ) ≤ rRaw s (widthAt s d) := by
  have hr : widthAt s ℓ ≤ widthAt s d := widthAt_mono hs hℓ
  have h1 := Nat.mul_le_mul_left s hr
  have h2 := Nat.mul_le_mul_left (s + 1) hr
  have h3 := Nat.mul_le_mul_left s
    (show (s + 1) * widthAt s ℓ + widthAt s ℓ ≤ (s + 1) * widthAt s d + widthAt s d by omega)
  unfold rRaw; omega

/-- Helper: `(n ^ 2 + 1) ^ t ≤ 2 ^ u * n ^ (2 * u)` for `n ≥ 1` and `t ≤ u`. -/
private theorem sq_add_one_pow_le {n t u : ℕ} (hn : 1 ≤ n) (htu : t ≤ u) :
    ((n ^ 2 + 1 : ℝ) ^ t) ≤ (2 : ℝ) ^ u * (n : ℝ) ^ (2 * (u : ℝ)) := by
  have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  calc (n ^ 2 + 1 : ℝ) ^ t ≤ (2 * (n : ℝ) ^ 2) ^ t :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hsq1]) _
    _ ≤ (2 * (n : ℝ) ^ 2) ^ u := pow_le_pow_right₀ (by linarith only [hsq1]) htu
    _ = (2 : ℝ) ^ u * (n : ℝ) ^ (2 * (u : ℝ)) := by
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        real_log

/-- For any `C`, `e < 0`, `t > 0`, eventually `C * n ^ e ≤ t`. -/
private theorem eventually_mul_rpow_le {C e t : ℝ} (he : e < 0) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ e ≤ t := by
  filter_upwards [Cslib.eventually_mul_rpow_le_rpow he (C / t)] with n h
  rwa [Real.rpow_zero, div_mul_eq_mul_div, div_le_one ht] at h

/-- For `c₁ > 0`, `a > 0`, `t > 0`, eventually `C * n ^ b * exp (-c₁ * n ^ a) ≤ t`. -/
private theorem eventually_rpow_exp_neg_le {C b c₁ a t : ℝ} (hc₁ : 0 < c₁)
    (ha : 0 < a) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ b * Real.exp (-c₁ * (n : ℝ) ^ a) ≤ t := by
  have hM : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have ho := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    ((isLittleO_rpow_exp_pos_mul_atTop (b / a) hc₁).bound (div_pos ht hM))
  filter_upwards [eventually_ge_atTop 1, ho] with n hn1 h
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  simp only [Function.comp_apply, ← Real.rpow_mul hn0.le, mul_div_cancel₀ _ ha.ne',
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  calc C * (n : ℝ) ^ b * Real.exp (-c₁ * (n : ℝ) ^ a)
      ≤ max C 1 * (t / max C 1 * Real.exp (c₁ * (n : ℝ) ^ a)) *
          Real.exp (-(c₁ * (n : ℝ) ^ a)) := by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_left C 1) h (Real.rpow_nonneg hn0.le _) hM.le)
          (Real.exp_pos _).le
    _ = t := by real_log

/-- Parameter-minimum helper: `a ≤ b` and `x ≤ c / (d * b)` imply `a * x ≤ c / d`. -/
private theorem mul_le_div_of_le_div_mul {a b c d x : ℝ} (hab : a ≤ b) (hb : 0 < b) (hd : 0 < d)
    (hx : 0 ≤ x) (h : x ≤ c / (d * b)) : a * x ≤ c / d := by
  rw [le_div_iff₀ hd]
  have h1 : x * (d * b) ≤ c := (le_div_iff₀ (mul_pos hd hb)).mp h
  have h2 : a * x * d ≤ b * x * d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hx) hd.le
  linarith only [h1, h2]

/-! ### Section 2: Asymptotic parameter instantiation (`exists_paramsLayerBudget`) -/

/-- Explicit parameter constructor for `n` vertices given fixed exponents and depth/moment
constants. -/
private noncomputable def mkApproxParams (k d s m : ℕ) (βStep ε_γ ε_sh δ : ℝ) (n : ℕ) :
    ApproxParams where
  k := k
  d := d
  s := s
  p := (n : ℝ) ^ (-cliqueAlpha k)
  q := (n : ℝ) ^ (-βStep)
  γ := (n : ℝ) ^ (-ε_γ)
  γShrunk := (n : ℝ) ^ (-ε_sh)
  τ := (n : ℝ) ^ (-(δ / 2))
  L := (n : ℝ) ^ δ
  βStep := βStep
  m := m

/-- Bundled fixed exponents and width/moment constants for the asymptotic `ParamsLayerBudget`
instantiation. -/
private structure ParamSetup (k d : ℕ) (η ε : ℝ) where
  s : ℕ
  m : ℕ
  η₀ : ℝ
  βStep : ℝ
  ε_γ : ℝ
  ε_sh : ℝ
  δ : ℝ
  hk : 3 ≤ k
  hε : 0 < ε
  hη₀_pos : 0 < η₀
  hη₀_le : η₀ ≤ η
  hη₀_half : η₀ ≤ 1 / 2
  hs1 : 1 ≤ s
  hβ_pos : 0 < βStep
  hβ_eta : ((d + 1 : ℕ) : ℝ) * βStep * (k : ℝ) ≤ η₀ / 16
  hβ_alpha : βStep ≤ cliqueAlpha k / 16
  hβ_quarter : ((d + 1 : ℕ) : ℝ) * βStep ≤ 1 / 8
  hεγ_eq : ε_γ = βStep / 8
  hεsh_eq : ε_sh = βStep / 2
  hs_γ : (k : ℝ) + 4 ≤ (s : ℝ) * (ε_γ / 2)
  hδ_pos : 0 < δ
  hδ_γ : ((s * rPosMax s d ^ 2 + rPosMax s d : ℕ) : ℝ) * δ ≤ ε_γ / 4
  hδ_β : ((s * rPosMax s d ^ 2 : ℕ) : ℝ) * δ ≤ βStep / 16
  hδ_η : ((s * rPosMax s d ^ 2 : ℕ) : ℝ) * δ ≤ η₀ / 16
  hm_gap : 3 * (k : ℝ) + 4 * (rRaw s (widthAt s d) : ℝ) + 4 * (rPosMax s d : ℝ) + 10 ≤
    (m : ℝ) * min (δ / 2) (βStep / 4)

private noncomputable def ParamSetup.mkP {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) (n : ℕ) :
    ApproxParams :=
  mkApproxParams k d S.s S.m S.βStep S.ε_γ S.ε_sh S.δ n

private abbrev ParamSetup.rD {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : ℕ :=
  widthAt S.s d

private abbrev ParamSetup.rPos {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : ℕ :=
  rPosMax S.s d

private abbrev ParamSetup.rRawMax {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : ℕ :=
  rRaw S.s S.rD

private abbrev ParamSetup.rNext {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : ℕ :=
  widthAt S.s (d + 1)

private noncomputable abbrev δLayer (d : ℕ) (ε : ℝ) : ℝ :=
  ε / (8 * ((d + 1 : ℕ) : ℝ))

private noncomputable def ParamSetup.C_M {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : ℝ :=
  (S.rPos : ℝ) * ((2 : ℝ) ^ (S.rPos + 4)) ^ S.rPos

private noncomputable def ParamSetup.C_sh1 {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : ℝ :=
  ((2 : ℝ) ^ (2 * S.s * S.rRawMax + 1)) ^ S.s

private theorem ParamSetup.C_M_nonneg {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : 0 ≤ S.C_M := by
  unfold ParamSetup.C_M
  positivity

private theorem ParamSetup.C_sh1_nonneg {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    0 ≤ S.C_sh1 := by
  unfold ParamSetup.C_sh1
  positivity

private theorem shrinkConst_nonneg (m r : ℕ) : 0 ≤ shrinkConst m r := by
  unfold shrinkConst
  positivity

private theorem ParamSetup.hεγ_pos {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : 0 < S.ε_γ := by
  rw [S.hεγ_eq]
  linarith [S.hβ_pos]

private theorem ParamSetup.hεsh_pos {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : 0 < S.ε_sh := by
  rw [S.hεsh_eq]
  linarith [S.hβ_pos]

private theorem ParamSetup.hδl_pos {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    0 < δLayer d ε := by
  dsimp only [δLayer]
  have := S.hε
  positivity

/-- Uniform layer-width and `n ≥ 1` monotonicity bundle for layer `ℓ < d`. -/
private structure ParamSetup.LayerBounds {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    (n ℓ : ℕ) : Prop where
  hn_pos : (0 : ℝ) < (n : ℝ)
  hn_one : (1 : ℝ) ≤ (n : ℝ)
  hr_le : widthAt S.s ℓ ≤ S.rD
  hrp_le : (S.s + 1) * widthAt S.s ℓ ≤ S.rPos
  hrraw_le : rRaw S.s (widthAt S.s ℓ) ≤ S.rRawMax
  hrnext_le : widthAt S.s (ℓ + 1) ≤ S.rNext

private theorem ParamSetup.layerBounds {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : ℓ < d) : S.LayerBounds n ℓ :=
  let hr := widthAt_mono S.hs1 hℓ.le
  ⟨Nat.cast_pos.mpr hn1, Nat.one_le_cast.mpr hn1, hr, Nat.mul_le_mul_left (S.s + 1) hr,
    rRaw_widthAt_le S.hs1 hℓ.le, widthAt_mono S.hs1 (Nat.succ_le_succ hℓ.le)⟩

private theorem ParamSetup.rPos_sq_mul_δ_le_s {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ((S.rPos ^ 2 : ℕ) : ℝ) * S.δ ≤ ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ :=
  mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_mul_of_pos_left (S.rPos ^ 2) S.hs1) S.hδ_pos.le

private theorem ParamSetup.rPos_mul_δ_half_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    (S.rPos : ℝ) * (S.δ / 2) ≤ S.ε_γ / 8 := by
  cast_nlinarith [Nat.le_add_left S.rPos (S.s * S.rPos ^ 2), S.hδ_pos, S.hδ_γ]

/-- Uniform bound on `P.τ⁻¹ ^ ((s + 1) * widthAt s ℓ)` for `ℓ < d`. -/
private theorem ParamSetup.τ_inv_pow_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : ℓ < d) :
    (S.mkP n).τ⁻¹ ^ ((S.s + 1) * widthAt S.s ℓ) ≤
      (n : ℝ) ^ ((S.rPos : ℝ) * (S.δ / 2)) := by
  have lb := S.layerBounds hn1 hℓ
  have := lb.hn_one
  have := S.hδ_pos
  have hle : (((S.s + 1) * widthAt S.s ℓ : ℕ) : ℝ) ≤ S.rPos := by exact_mod_cast lb.hrp_le
  real_log [ParamSetup.mkP, mkApproxParams, hle]

/-- Deterministic upper bound on `cleanSpreadBound` for any `n ≥ 1` and layer `ℓ < d`. -/
private theorem ParamSetup.cleanSpreadBound_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : ℓ < d) :
    cleanSpreadBound ((S.s + 1) * widthAt S.s ℓ) ((S.mkP n).thresh 0 + 1) ≤
      S.C_M * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
  have lb := S.layerBounds hn1 hℓ
  have hth0 : (S.mkP n).thresh 0 = (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) := by
    simp only [ApproxParams.thresh, ParamSetup.mkP, mkApproxParams, ParamSetup.rPos,
      Nat.sub_zero, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), mul_comm]
  have h1n : (1 : ℝ) ≤ (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) :=
    Real.one_le_rpow lb.hn_one (mul_nonneg (Nat.cast_nonneg _) S.hδ_pos.le)
  have hth1 : (S.mkP n).thresh 0 + 1 ≤ 2 * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) := by
    rw [hth0]
    linarith only [h1n]
  have hth1_nn : 0 ≤ (S.mkP n).thresh 0 + 1 := by linarith only [hth0, h1n]
  have hbase_le : (2 : ℝ) ^ ((S.s + 1) * widthAt S.s ℓ + 3) * ((S.mkP n).thresh 0 + 1) ≤
      (2 : ℝ) ^ (S.rPos + 4) * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) := by
    rw [show (2 : ℝ) ^ (S.rPos + 4) * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) =
      (2 : ℝ) ^ (S.rPos + 3) * (2 * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ)) by
        rw [pow_succ]
        ring]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right lb.hrp_le 3)) hth1
      hth1_nn (by positivity)
  have hbase1 : 1 ≤ (2 : ℝ) ^ (S.rPos + 4) * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h1n
  unfold cleanSpreadBound
  calc (((S.s + 1) * widthAt S.s ℓ : ℕ) : ℝ) *
          ((2 : ℝ) ^ ((S.s + 1) * widthAt S.s ℓ + 3) * ((S.mkP n).thresh 0 + 1)) ^
            ((S.s + 1) * widthAt S.s ℓ)
      ≤ (S.rPos : ℝ) * ((2 : ℝ) ^ (S.rPos + 4) * (n : ℝ) ^ ((S.rPos : ℝ) * S.δ)) ^ S.rPos :=
        mul_le_mul (by exact_mod_cast lb.hrp_le)
          ((pow_le_pow_left₀ (by positivity) hbase_le _).trans
            (pow_le_pow_right₀ hbase1 lb.hrp_le))
          (by positivity) (by positivity)
    _ = S.C_M * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
        have := lb.hn_pos
        have : (0 : ℝ) < S.rPos :=
          Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos S.s) (widthAt_pos S.hs1 d))
        real_log [ParamSetup.C_M]

private theorem ParamSetup.one_add_cleanSpreadBound_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : ℓ < d) :
    1 + cleanSpreadBound ((S.s + 1) * widthAt S.s ℓ) ((S.mkP n).thresh 0 + 1) ≤
      (1 + S.C_M) * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (mul_nonneg (Nat.cast_nonneg _) S.hδ_pos.le)
  linarith only [S.cleanSpreadBound_le hn1 hℓ, h1n]

private theorem ParamSetup.sh1_pow_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {rOut : ℕ} (hrraw_le : rOut ≤ S.rRawMax) :
    ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s ≤ S.C_sh1 :=
  pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by have := Nat.mul_le_mul_left (2 * S.s) hrraw_le; omega)) S.s

/-- Uniform upper bound on `(2 : ℝ) ^ rNext * γ₁` for `ℓ < d`. -/
private theorem ParamSetup.two_pow_mul_γ₁_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n ℓ : ℕ} (hn1 : 1 ≤ n) (hℓ : ℓ < d) :
    let rOut := rRaw S.s (widthAt S.s ℓ)
    (2 : ℝ) ^ widthAt S.s (ℓ + 1) * ((S.mkP n).γShrunk * ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s) ≤
      ((2 : ℝ) ^ S.rNext * S.C_sh1) * (n : ℝ) ^ (-S.ε_sh) := by
  intro rOut
  have lb := S.layerBounds hn1 hℓ
  dsimp only [ParamSetup.mkP, mkApproxParams]
  rw [mul_left_comm, mul_comm ((n : ℝ) ^ (-S.ε_sh))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) lb.hrnext_le) (S.sh1_pow_le lb.hrraw_le)
      (by positivity) (by positivity))
    (Real.rpow_nonneg lb.hn_pos.le _)

/-- Comparison `(2 : ℝ) ^ (s * rOut) * γShrunk ≤ (2 : ℝ) ^ rNext * γ₁`. -/
private theorem ParamSetup.two_pow_mul_γShrunk_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n ℓ : ℕ} (hγsh0 : 0 < (S.mkP n).γShrunk) :
    let rOut := rRaw S.s (widthAt S.s ℓ)
    (2 : ℝ) ^ (S.s * rOut) * (S.mkP n).γShrunk ≤
      (2 : ℝ) ^ widthAt S.s (ℓ + 1) *
        ((S.mkP n).γShrunk * ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s) := by
  intro rOut
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos S.s)))
    (le_mul_of_one_le_right hγsh0.le (one_le_pow₀ (one_le_pow₀ (by norm_num))))
    hγsh0.le (by positivity)

/-- Shared truncation/node-weight combination bound used in all four raw/restricted eval and small
error budgets. -/
private theorem ParamSetup.eval_budget_combine_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n g r R : ℕ} {a b c target term : ℝ} (hn1 : 1 ≤ n) (hrR : r ≤ R) (hc : 0 ≤ c)
    (hg : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η))
    (hterm : term ≤ c * (n : ℝ) ^ b)
    (hexp : ((k : ℝ) + 1) / 4 - S.η₀ + a + b ≤ target) :
    (g : ℝ) * (2 : ℝ) ^ r * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ a * term ≤
      ((2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * c) * (n : ℝ) ^ target := by
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hg_η₀ : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - S.η₀) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith only [S.hη₀_le]))
  have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hrR
  calc _ ≤ (g : ℝ) * (2 : ℝ) ^ r * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ a * (c * (n : ℝ) ^ b) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
    _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - S.η₀) * (2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ a * (c * (n : ℝ) ^ b) := by gcongr
    _ = ((2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * c) *
          ((n : ℝ) ^ (((k : ℝ) + 1) / 4 - S.η₀) * (n : ℝ) ^ a * (n : ℝ) ^ b) := by ring
    _ ≤ ((2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * c) * (n : ℝ) ^ target :=
          mul_le_mul_of_nonneg_left (by real_log [hexp]) (by positivity)

private theorem ParamSetup.pow_s_le_neg_k_add_4 {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n : ℕ} {e : ℝ} (hn1 : 1 ≤ n) (he : S.ε_γ / 2 ≤ e) :
    ((n : ℝ) ^ (-e)) ^ S.s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  real_log [S.hs_γ, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg S.s)]

/-- Core layer-uniform asymptotic facts holding for all sufficiently large `n` independently of
circuit size `g`. -/
private structure ParamSetup.AsympCore {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    (n : ℕ) : Prop where
  h2k : 2 * k ≤ n
  hStepOK : ParamsStepOK n (S.mkP n)
  hD0W : ∀ ℓ < d, 1 + (S.mkP n).γ * ((2 : ℝ) ^ (2 * S.s * widthAt S.s ℓ + 1)) ^ S.s ≤ 2
  hW : ∀ ℓ < d, let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r
    let M := cleanSpreadBound rPos ((S.mkP n).thresh 0 + 1)
    (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * (S.mkP n).γ *
      (S.mkP n).τ⁻¹ ^ rPos ≤ (n : ℝ) ^ (-(S.ε_γ / 2))
  h2γ_pos : ∀ ℓ < d, (2 : ℝ) ^ ((S.s + 1) * widthAt S.s ℓ) * (S.mkP n).γ ≤
    (n : ℝ) ^ (-(S.ε_γ / 2))
  h2γ₁ : ∀ ℓ < d, let rOut := rRaw S.s (widthAt S.s ℓ)
    (2 : ℝ) ^ widthAt S.s (ℓ + 1) *
      ((S.mkP n).γShrunk * ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s) ≤
      (n : ℝ) ^ (-(S.ε_sh / 4))

private theorem ParamSetup.AsympCore.hn1 {k d : ℕ} {η ε : ℝ} {S : ParamSetup k d η ε} {n : ℕ}
    (h : S.AsympCore n) : 1 ≤ n := by
  have := S.hk; have := h.h2k; omega

/-- Deterministic derivation of `ParamsStepOK` from the three asymptotic layer bounds. -/
private theorem ParamSetup.paramsStepOK_of_layer_bounds {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n : ℕ} (h2k : 2 * k ≤ n)
    (hW_clean : ∀ ℓ < d, let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r
      (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * (S.mkP n).γ *
        (S.mkP n).τ⁻¹ ^ rPos ≤ (n : ℝ) ^ (-(S.ε_γ / 2)))
    (h2γ₁ : ∀ ℓ < d, let rOut := rRaw S.s (widthAt S.s ℓ)
      (2 : ℝ) ^ widthAt S.s (ℓ + 1) *
        ((S.mkP n).γShrunk * ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s) ≤
        (n : ℝ) ^ (-(S.ε_sh / 4)))
    (hN_sh2 : S.C_sh1 * ((2 : ℝ) ^ (2 * S.rNext + 2)) ^ (S.s + 1) * (n : ℝ) ^ (-S.ε_sh) ≤
      (n : ℝ) ^ (-S.ε_γ)) :
    ParamsStepOK n (S.mkP n) := by
  have hα_pos : 0 < cliqueAlpha k := cliqueAlpha_pos (by have := S.hk; omega)
  have hn1 : 1 ≤ n := by
    have := S.hk
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hrpow_le1 : ∀ {x : ℝ}, x ≤ 0 → (n : ℝ) ^ x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_one
  refine ⟨S.hk, S.hs1, by change k ≤ n; omega, Real.rpow_nonneg hn_pos.le _,
    hrpow_le1 (by linarith only [hα_pos]),
    Real.rpow_nonneg hn_pos.le _, hrpow_le1 (by linarith only [S.hβ_pos]),
    Real.rpow_nonneg hn_pos.le _, hrpow_le1 (by linarith only [S.hεγ_pos]),
    Real.rpow_le_rpow_of_exponent_le hn_one (by linarith only [S.hεγ_eq, S.hβ_alpha, S.hβ_pos]),
    Real.rpow_pos_of_pos hn_pos _, Real.rpow_pos_of_pos hn_pos _,
    hrpow_le1 (by linarith only [S.hδ_pos]), Real.one_le_rpow hn_one S.hδ_pos.le, S.hβ_pos.le,
    fun ℓ hℓ => (hW_clean ℓ hℓ).trans (hrpow_le1 (by linarith only [S.hεγ_pos])),
    fun ℓ hℓ => (le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (by positivity))
      (one_le_pow₀ (by norm_num))).trans
      ((h2γ₁ ℓ hℓ).trans (hrpow_le1 (by linarith only [S.hεsh_pos]))), fun ℓ hℓ => ?_⟩
  have lb := S.layerBounds hn1 hℓ
  have h2 : ((2 : ℝ) ^ (2 * ((S.s + 1) * (S.s * rRaw S.s (widthAt S.s ℓ))) + 2)) ^ (S.s + 1) ≤
      ((2 : ℝ) ^ (2 * S.rNext + 2)) ^ (S.s + 1) :=
    pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by
        have h := lb.hrnext_le
        dsimp only [widthAt] at h
        omega)) _
  refine le_trans ?_ hN_sh2
  dsimp only [ParamSetup.mkP, mkApproxParams]
  rw [mul_assoc, mul_comm ((n : ℝ) ^ (-S.ε_sh))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (S.sh1_pow_le lb.hrraw_le) h2 (by positivity) S.C_sh1_nonneg)
    (Real.rpow_nonneg hn_pos.le _)

/-- Asymptotic instantiation of `ParamSetup.AsympCore` (including `ParamsStepOK`, `D0W`, `W`, and
layer spread bounds). -/
private theorem ParamSetup.eventually_asympCore {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∀ᶠ n : ℕ in atTop, S.AsympCore n := by
  have hexp_W : ((S.rPos ^ 2 : ℕ) : ℝ) * S.δ + (-S.ε_γ) + (S.rPos : ℝ) * (S.δ / 2) <
      -(S.ε_γ / 2) := by
    cast_nlinarith [S.rPos_sq_mul_δ_le_s, S.hδ_γ, S.hεγ_pos, S.hδ_pos]
  set C_W : ℝ := (1 + S.C_M) * (2 : ℝ) ^ (S.rRawMax + S.rPos)
  set C_sh2 : ℝ := S.C_sh1 * ((2 : ℝ) ^ (2 * S.rNext + 2)) ^ (S.s + 1)
  filter_upwards [eventually_ge_atTop (2 * k),
    eventually_mul_rpow_le (C := ((2 : ℝ) ^ (2 * S.s * S.rD + 1)) ^ S.s)
      (e := -S.ε_γ) (t := 1) (by linarith only [S.hεγ_pos]) zero_lt_one,
    Cslib.eventually_mul_rpow_le_rpow hexp_W C_W,
    Cslib.eventually_mul_rpow_le_rpow (a := -S.ε_sh) (b := -(S.ε_sh / 4))
      (by linarith only [S.hεsh_pos]) ((2 : ℝ) ^ S.rNext * S.C_sh1),
    Cslib.eventually_mul_rpow_le_rpow (a := -S.ε_sh) (b := -S.ε_γ)
      (by
        rw [S.hεsh_eq, S.hεγ_eq]
        linarith only [S.hβ_pos]) C_sh2] with
    n h2k hN_D0 hN_W hN_γ₁ hN_sh2
  have hn1 : 1 ≤ n := by
    have := S.hk
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hM0 : ∀ ℓ, 0 ≤ cleanSpreadBound ((S.s + 1) * widthAt S.s ℓ) ((S.mkP n).thresh 0 + 1) :=
    fun ℓ => cleanSpreadBound_nonneg _
      (by linarith only [(S.mkP n).thresh_nonneg (Real.one_le_rpow hn_one S.hδ_pos.le) 0])
  have hγ0 : 0 ≤ (S.mkP n).γ := Real.rpow_nonneg hn_pos.le _
  have hτi0 : 0 ≤ (S.mkP n).τ⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le _)
  have hW : ∀ ℓ < d, let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r
      let M := cleanSpreadBound rPos ((S.mkP n).thresh 0 + 1)
      (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * (S.mkP n).γ *
        (S.mkP n).τ⁻¹ ^ rPos ≤ (n : ℝ) ^ (-(S.ε_γ / 2)) := fun ℓ hℓ => by
    have lb := S.layerBounds hn1 hℓ
    have h1M := S.one_add_cleanSpreadBound_le hn1 hℓ
    have hτp := S.τ_inv_pow_le hn1 hℓ
    have h2p : (2 : ℝ) ^ (S.s * widthAt S.s ℓ + S.s * ((S.s + 1) * widthAt S.s ℓ + widthAt S.s ℓ) +
        (S.s + 1) * widthAt S.s ℓ) ≤ (2 : ℝ) ^ (S.rRawMax + S.rPos) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add lb.hrraw_le lb.hrp_le)
    have hM0ℓ := hM0 ℓ
    have hCM0 := S.C_M_nonneg
    calc _ ≤ ((1 + S.C_M) * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ)) *
            (2 : ℝ) ^ (S.rRawMax + S.rPos) * (n : ℝ) ^ (-S.ε_γ) *
            (n : ℝ) ^ ((S.rPos : ℝ) * (S.δ / 2)) := by
          change (1 + _) * (2 : ℝ) ^ _ * (n : ℝ) ^ (-S.ε_γ) * (S.mkP n).τ⁻¹ ^ _ ≤ _
          gcongr
      _ = C_W * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ + (-S.ε_γ) + (S.rPos : ℝ) * (S.δ / 2)) := by
          real_log [C_W]
      _ ≤ (n : ℝ) ^ (-(S.ε_γ / 2)) := hN_W
  have hW_clean : ∀ ℓ < d, let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r
      (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * (S.mkP n).γ *
        (S.mkP n).τ⁻¹ ^ rPos ≤ (n : ℝ) ^ (-(S.ε_γ / 2)) := fun ℓ hℓ =>
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (hM0 ℓ))).trans
      (by simpa only [mul_assoc] using hW ℓ hℓ)
  have h2γ₁ : ∀ ℓ < d, let rOut := rRaw S.s (widthAt S.s ℓ)
      (2 : ℝ) ^ widthAt S.s (ℓ + 1) *
        ((S.mkP n).γShrunk * ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s) ≤
        (n : ℝ) ^ (-(S.ε_sh / 4)) := fun ℓ hℓ => (S.two_pow_mul_γ₁_le hn1 hℓ).trans hN_γ₁
  have hStepOK := S.paramsStepOK_of_layer_bounds h2k hW_clean h2γ₁ hN_sh2
  refine ⟨h2k, hStepOK, fun ℓ hℓ => ?_, hW, fun ℓ hℓ => ?_, h2γ₁⟩
  · have h2 : (S.mkP n).γ * ((2 : ℝ) ^ (2 * S.s * widthAt S.s ℓ + 1)) ^ S.s ≤
        ((2 : ℝ) ^ (2 * S.s * S.rD + 1)) ^ S.s * (n : ℝ) ^ (-S.ε_γ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num)
          (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * S.s) (widthAt_mono S.hs1 hℓ.le)) 1)) S.s)
        hγ0
    linarith only [h2, hN_D0]
  · exact (le_mul_of_one_le_right (mul_nonneg (by positivity) hγ0)
        (one_le_pow₀ ((one_le_inv₀ hStepOK.hτ0).mpr hStepOK.hτ1))).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) hγ0) (by positivity)).trans (hW_clean ℓ hℓ))

/-- Core asymptotic bounds: `AsympCore`, vertex-size bounds, batch-parameter bounds, and final
output-DNF error bounds. -/
private theorem ParamSetup.eventually_stepOK_core {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∀ᶠ n : ℕ in atTop,
      let P := S.mkP n
      S.AsympCore n ∧
      (2 : ℝ) * (4 : ℝ) ^ d ≤ (n : ℝ) ^ S.βStep ∧
      4 * (k : ℝ) ≤ sizeThresh n S.βStep d ∧
      8 / (sizeThresh n S.βStep d * P.q) ≤ δLayer d ε / 12 ∧
      (∀ ℓ < d, let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
        (rPos : ℝ) ≤ P.τ * P.L ∧ (2 : ℝ) ^ (rOut + rPos) * P.γ * P.τ⁻¹ ^ rPos ≤ P.τ) ∧
      P.γ ≤ ε / 16 ∧
      (2 : ℝ) ^ S.rD * (2 * (k : ℝ)) ^ k *
        (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * S.βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16 := by
  have hRpos_pos : 1 ≤ S.rPos := Nat.mul_pos (Nat.succ_pos S.s) (widthAt_pos S.hs1 d)
  have hδ_half_le_γ : S.δ / 2 ≤ S.ε_γ / 4 := by
    cast_nlinarith [show 1 ≤ S.s * S.rPos ^ 2 + S.rPos by omega, S.hδ_γ, S.hδ_pos]
  set C_fin1 : ℝ := (2 : ℝ) ^ S.rD * (2 * (k : ℝ)) ^ k
  filter_upwards [S.eventually_asympCore,
    ((tendsto_rpow_atTop S.hβ_pos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((2 : ℝ) * (4 : ℝ) ^ d),
    ((tendsto_rpow_atTop
        (show 0 < 1 - (d : ℝ) * S.βStep by cast_linarith [S.hβ_pos, S.hβ_quarter])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * (k : ℝ) * (4 : ℝ) ^ d),
    eventually_mul_rpow_le (C := 8 * (4 : ℝ) ^ d)
      (e := -(1 - ((d + 1 : ℕ) : ℝ) * S.βStep)) (t := δLayer d ε / 12)
      (by linarith only [S.hβ_quarter]) (by linarith only [S.hδl_pos]),
    ((tendsto_rpow_atTop (show 0 < S.δ / 2 by linarith only [S.hδ_pos])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (S.rPos : ℝ),
    Cslib.eventually_mul_rpow_le_rpow (a := -S.ε_γ + (S.rPos : ℝ) * (S.δ / 2)) (b := -(S.δ / 2))
      (by linarith only [S.rPos_mul_δ_half_le, hδ_half_le_γ, S.hεγ_pos])
      ((2 : ℝ) ^ (S.rRawMax + S.rPos)),
    eventually_mul_rpow_le (C := 1) (e := -S.ε_γ) (t := ε / 16)
      (by linarith only [S.hεγ_pos]) (by linarith only [S.hε]),
    eventually_mul_rpow_le (C := C_fin1) (e := (((d + 1 : ℕ) : ℝ) * S.βStep) * (k : ℝ) - 1)
      (t := ε / 16) (by linarith only [S.hβ_eta, S.hη₀_half]) (by linarith only [S.hε])] with
    n hCore hN₁ hN₂ hN₃ hN₆ hN₇ hN₂₂ hN₂₃
  have hn1 := hCore.hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  refine ⟨hCore, hN₁, ?_, ?_, ?_, by simpa [ParamSetup.mkP, mkApproxParams] using hN₂₂, ?_⟩
  · unfold sizeThresh
    rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hN₂
  · refine (le_of_eq ?_).trans hN₃
    unfold sizeThresh
    real_log [ParamSetup.mkP, mkApproxParams]
  · intro ℓ hℓ
    have lb := S.layerBounds hn1 hℓ
    constructor
    · calc (((S.s + 1) * widthAt S.s ℓ : ℕ) : ℝ) ≤ (S.rPos : ℝ) := by exact_mod_cast lb.hrp_le
        _ ≤ (n : ℝ) ^ (S.δ / 2) := hN₆
        _ = (S.mkP n).τ * (S.mkP n).L := by real_log [ParamSetup.mkP, mkApproxParams]
    · have hτp := S.τ_inv_pow_le hn1 hℓ
      have h2p : (2 : ℝ) ^ (rRaw S.s (widthAt S.s ℓ) + (S.s + 1) * widthAt S.s ℓ) ≤
          (2 : ℝ) ^ (S.rRawMax + S.rPos) :=
        pow_le_pow_right₀ (by norm_num) (Nat.add_le_add lb.hrraw_le lb.hrp_le)
      have hτi0 : 0 ≤ (S.mkP n).τ⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le _)
      calc (2 : ℝ) ^ (rRaw S.s (widthAt S.s ℓ) + (S.s + 1) * widthAt S.s ℓ) * (S.mkP n).γ *
              (S.mkP n).τ⁻¹ ^ ((S.s + 1) * widthAt S.s ℓ)
          ≤ (2 : ℝ) ^ (S.rRawMax + S.rPos) * (n : ℝ) ^ (-S.ε_γ) *
              (n : ℝ) ^ ((S.rPos : ℝ) * (S.δ / 2)) := by
            change (2 : ℝ) ^ _ * (n : ℝ) ^ (-S.ε_γ) * (S.mkP n).τ⁻¹ ^ _ ≤ _
            gcongr
        _ = (2 : ℝ) ^ (S.rRawMax + S.rPos) * (n : ℝ) ^ (-S.ε_γ + (S.rPos : ℝ) * (S.δ / 2)) := by
            real_log
        _ ≤ (S.mkP n).τ := hN₇
  · exact (mul_le_of_le_one_right (by positivity) hCore.hStepOK.hγ1).trans hN₂₃

private noncomputable def ParamSetup.C_Mboth {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : ℝ :=
  let C_Mraw := ((2 : ℝ) ^ (2 * (2 * S.rRawMax) + 2) * (1 + S.C_M)) ^ S.s *
    ((2 : ℝ) ^ S.rRawMax * 2)
  max (max 1 C_Mraw) (max 1 S.C_M)

/-- Deterministic spread-parameter bound on `M_both` inside `eventually_shrink_err`. -/
private theorem ParamSetup.shrink_M_both_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n ℓ : ℕ} (hCore : S.AsympCore n) (hℓ : ℓ < d) :
    let P := S.mkP n
    let r := widthAt S.s ℓ
    let rPos := (S.s + 1) * r
    let rOut := rRaw S.s r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * r + 1)) ^ S.s
    max (max P.γ (((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ S.s * ((2 : ℝ) ^ rOut * D0W)))
      (max P.γ M) ≤ S.C_Mboth * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
  intro P r rPos rOut M D0W
  have lb := S.layerBounds hCore.hn1 hℓ
  set C_Mraw : ℝ :=
    ((2 : ℝ) ^ (2 * (2 * S.rRawMax) + 2) * (1 + S.C_M)) ^ S.s * ((2 : ℝ) ^ S.rRawMax * 2)
  have hsn : (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) ≤
      (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
    Real.rpow_le_rpow_of_exponent_le lb.hn_one S.rPos_sq_mul_δ_le_s
  have h1n_s : (1 : ℝ) ≤ (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
    Real.one_le_rpow lb.hn_one (mul_nonneg (Nat.cast_nonneg _) S.hδ_pos.le)
  have hγ_le : P.γ ≤ 1 * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
    rw [one_mul]
    exact hCore.hStepOK.hγ1.trans h1n_s
  have hdom_le : ((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ S.s * ((2 : ℝ) ^ rOut * D0W) ≤
      C_Mraw * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
    have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos
      (by linarith only [P.thresh_nonneg hCore.hStepOK.hL1 0])
    have hγ0 := hCore.hStepOK.hγ0
    have hD0_nn : 0 ≤ D0W := by
      dsimp only [D0W]
      positivity
    have h1M := S.one_add_cleanSpreadBound_le hCore.hn1 hℓ
    have hD0 := hCore.hD0W ℓ hℓ
    have hCM0 := S.C_M_nonneg
    have h2a : (2 : ℝ) ^ (2 * (2 * rOut) + 2) ≤ (2 : ℝ) ^ (2 * (2 * S.rRawMax) + 2) :=
      pow_le_pow_right₀ (by norm_num) (by
        have := lb.hrraw_le
        dsimp only [rOut, r]
        omega)
    have h2b : (2 : ℝ) ^ rOut ≤ (2 : ℝ) ^ S.rRawMax := pow_le_pow_right₀ (by norm_num) lb.hrraw_le
    calc _ ≤ ((2 : ℝ) ^ (2 * (2 * S.rRawMax) + 2) *
            ((1 + S.C_M) * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ))) ^ S.s *
            ((2 : ℝ) ^ S.rRawMax * 2) := by gcongr
      _ = C_Mraw * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
            have := lb.hn_pos
            real_log [C_Mraw]
  dsimp only [ParamSetup.C_Mboth]
  refine max_le (max_le (hγ_le.trans ?_) (hdom_le.trans ?_))
    (max_le (hγ_le.trans ?_)
      (((S.cleanSpreadBound_le hCore.hn1 hℓ).trans
        (mul_le_mul_of_nonneg_left hsn S.C_M_nonneg)).trans ?_))
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-- Per-factor shrinkage moment base bound given `hMb_le` and the asymptotic threshold `hN`. -/
private theorem ParamSetup.shrink_inner_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n rOut : ℕ} {M_both : ℝ} (hn1 : 1 ≤ n) (hrraw_le : rOut ≤ S.rRawMax)
    (hMb0 : 0 ≤ M_both)
    (hMb_le : M_both ≤ S.C_Mboth * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ))
    (hN : shrinkConst S.m S.rRawMax * (3 * S.C_Mboth) *
      (n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ + S.ε_sh) ≤
        (n : ℝ) ^ (-(S.βStep / 4))) :
    shrinkConst S.m rOut * ((S.mkP n).q * M_both + (S.mkP n).p * (1 + M_both)) /
      (S.mkP n).γShrunk ≤ (n : ℝ) ^ (-(S.βStep / 4)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  set P := S.mkP n
  have hCMb_ge1 : 1 ≤ S.C_Mboth := le_trans (le_max_left 1 _) (le_max_left _ _)
  have hsc : shrinkConst S.m rOut ≤ shrinkConst S.m S.rRawMax := by
    unfold shrinkConst
    have h1 : (2 : ℝ) ^ (S.m * rOut + rOut) ≤ (2 : ℝ) ^ (S.m * S.rRawMax + S.rRawMax) :=
      pow_le_pow_right₀ (by norm_num) (by have := Nat.mul_le_mul_left S.m hrraw_le; omega)
    have h2 : ((2 * (S.m + 1) * rOut).choose 2 : ℝ) ≤
        ((2 * (S.m + 1) * S.rRawMax).choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (Nat.mul_le_mul_left (2 * (S.m + 1)) hrraw_le)
    gcongr
  have h1n : (1 : ℝ) ≤ S.C_Mboth * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
    one_le_mul_of_one_le_of_one_le hCMb_ge1
      (Real.one_le_rpow hn_one (mul_nonneg (Nat.cast_nonneg _) S.hδ_pos.le))
  have hp_le_q : P.p ≤ P.q :=
    Real.rpow_le_rpow_of_exponent_le hn_one (by linarith only [S.hβ_alpha, S.hβ_pos])
  have hsum_le : P.q * M_both + P.p * (1 + M_both) ≤
      3 * S.C_Mboth * (n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
    calc P.q * M_both + P.p * (1 + M_both)
        ≤ P.q * M_both + P.q * (1 + M_both) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hp_le_q (by linarith only [hMb0]))
      _ = (n : ℝ) ^ (-S.βStep) * (1 + 2 * M_both) := by
          dsimp only [P, ParamSetup.mkP, mkApproxParams]; ring
      _ ≤ (n : ℝ) ^ (-S.βStep) *
            (3 * S.C_Mboth * (n : ℝ) ^ (((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hMb_le, h1n]) (Real.rpow_nonneg hn_pos.le _)
      _ = 3 * S.C_Mboth * (n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
          real_log
  have hsc0 := shrinkConst_nonneg S.m rOut
  have hscR0 := shrinkConst_nonneg S.m S.rRawMax
  have hpq0 : 0 ≤ P.q * M_both + P.p * (1 + M_both) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hMb0)
      (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (by linarith only [hMb0]))
  rw [div_eq_mul_inv, show P.γShrunk⁻¹ = (n : ℝ) ^ S.ε_sh by
    real_log [P, ParamSetup.mkP, mkApproxParams]]
  calc shrinkConst S.m rOut * (P.q * M_both + P.p * (1 + M_both)) * (n : ℝ) ^ S.ε_sh
      ≤ shrinkConst S.m S.rRawMax *
          (3 * S.C_Mboth * (n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ)) *
          (n : ℝ) ^ S.ε_sh := by gcongr
    _ = shrinkConst S.m S.rRawMax * (3 * S.C_Mboth) *
          (n : ℝ) ^ (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ + S.ε_sh) := by
        rw [Real.rpow_add hn_pos (-S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ) S.ε_sh]; ring
    _ ≤ (n : ℝ) ^ (-(S.βStep / 4)) := hN

/-- Convert a raw shrinkage-probability power bound into both the unplanted and planted layer-budget
inequalities. -/
private theorem ParamSetup.shrink_planted_of_raw_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n : ℕ} {shProb : ℝ} (h2k : 2 * k ≤ n) (hStepOK : ParamsStepOK n (S.mkP n))
    (hsh_raw : shProb ≤ (2 * (2 : ℝ) ^ S.rRawMax * (2 : ℝ) ^ S.rRawMax) *
      (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (S.rRawMax : ℝ) - (S.m : ℝ) * (S.βStep / 4)))
    (hN₁₄ : ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
      (2 * ((2 : ℝ) ^ S.rRawMax) * ((2 : ℝ) ^ S.rRawMax)) * (n : ℝ) ^ (-1 : ℝ) ≤ δLayer d ε / 12) :
    shProb ≤ δLayer d ε / 12 ∧
      (n : ℝ) ^ k * shProb ≤ (δLayer d ε / 12) * (((S.mkP n).q ^ k) ^ d * (n.choose k : ℝ)) := by
  have hn1 : 1 ≤ n := by
    have := S.hk
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  set P := S.mkP n
  have hch_lo : (n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ (n.choose k : ℝ) := by
    have hsub : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ n)]
      cast_linarith
    calc (n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))
        = ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := by rw [div_pow, div_div]
      _ ≤ ((n - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by gcongr
      _ ≤ (n.choose k : ℝ) := choose_ge_sub_pow_div_factorial (by omega)
  have hqkd : (P.q ^ k) ^ d = (n : ℝ) ^ (-((d : ℝ) * S.βStep * (k : ℝ))) := by
    real_log [P, ParamSetup.mkP, mkApproxParams]
  have hexp_sh : ((d : ℝ) * S.βStep * (k : ℝ)) + (((k : ℝ) + 1) / 4 + 4 * (S.rRawMax : ℝ) -
      (S.m : ℝ) * (S.βStep / 4)) ≤ -1 := by
    have hm1 : 3 * (k : ℝ) + 4 * (S.rRawMax : ℝ) + 4 * (S.rPos : ℝ) + 10 ≤
        (S.m : ℝ) * (S.βStep / 4) :=
      S.hm_gap.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg S.m))
    have hd1 : (d : ℝ) * S.βStep * (k : ℝ) ≤ S.η₀ / 16 :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ d) S.hβ_pos.le)
        (Nat.cast_nonneg k)).trans S.hβ_eta
    linarith only [hm1, hd1, S.hη₀_pos, S.hβ_pos, S.hη₀_half]
  set C_shFin : ℝ := ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
    (2 * ((2 : ℝ) ^ S.rRawMax) * ((2 : ℝ) ^ S.rRawMax))
  have hplanted :
      (n : ℝ) ^ k * shProb ≤ (δLayer d ε / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by
    have hrew : (C_shFin * (n : ℝ) ^ (-1 : ℝ)) * ((n : ℝ) ^ (-((d : ℝ) * S.βStep * (k : ℝ))) *
        ((n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)))) =
        (n : ℝ) ^ k * ((2 * (2 : ℝ) ^ S.rRawMax * (2 : ℝ) ^ S.rRawMax) *
          (n : ℝ) ^ (-1 - (d : ℝ) * S.βStep * (k : ℝ))) := by
      have : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      real_log [C_shFin]
    have hq0 := hStepOK.hq0
    calc _ ≤ (n : ℝ) ^ k * ((2 * (2 : ℝ) ^ S.rRawMax * (2 : ℝ) ^ S.rRawMax) *
            (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (S.rRawMax : ℝ) - (S.m : ℝ) * (S.βStep / 4))) :=
          mul_le_mul_of_nonneg_left hsh_raw (pow_nonneg hn_pos.le k)
      _ ≤ (C_shFin * (n : ℝ) ^ (-1 : ℝ)) * ((P.q ^ k) ^ d * ((n : ℝ) ^ k /
            ((2 : ℝ) ^ k * (k.factorial : ℝ)))) := by
          rw [hqkd, hrew]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith only [hexp_sh]))
            (by positivity)) (by positivity)
      _ ≤ (δLayer d ε / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) :=
          mul_le_mul hN₁₄ (mul_le_mul_of_nonneg_left hch_lo (by positivity))
            (by positivity) (by linarith only [S.hδl_pos])
  refine ⟨?_, hplanted⟩
  have hqle : (P.q ^ k) ^ d * (n.choose k : ℝ) ≤ (n : ℝ) ^ k :=
    (mul_le_mul (pow_le_one₀ (pow_nonneg hStepOK.hq0 _) (pow_le_one₀ hStepOK.hq0 hStepOK.hq1))
      ((Nat.choose_le_pow_div (α := ℝ) k n).trans
        (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)))
      (Nat.cast_nonneg _) zero_le_one).trans (one_mul _).le
  exact le_of_mul_le_mul_left
    (hplanted.trans (by rw [mul_comm ((n : ℝ) ^ k)]
                        exact mul_le_mul_of_nonneg_left hqle (by linarith only [S.hδl_pos])))
    (pow_pos hn_pos k)

/-- Asymptotic shrinkage-failure error bound (`hshrink_err`). -/
private theorem ParamSetup.eventually_shrink_err {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      S.AsympCore n →
      ∀ ℓ < d,
        let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
        let M := cleanSpreadBound rPos (P.thresh 0 + 1)
        let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * r + 1)) ^ S.s
        let M_both := max (max P.γ (((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ S.s *
          ((2 : ℝ) ^ rOut * D0W))) (max P.γ M)
        let shProb := (g : ℝ) * (1 + ((n ^ 2 + 1 : ℝ) ^ rOut)) * ((n ^ 2 + 1 : ℝ) ^ rOut) *
          (shrinkConst S.m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ S.m
        shProb ≤ δLayer d ε / 12 ∧
          (n : ℝ) ^ k * shProb ≤ (δLayer d ε / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by
  set C_shFin : ℝ := ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
    (2 * ((2 : ℝ) ^ S.rRawMax) * ((2 : ℝ) ^ S.rRawMax))
  filter_upwards [Cslib.eventually_mul_rpow_le_rpow
      (a := -S.βStep + ((S.s * S.rPos ^ 2 : ℕ) : ℝ) * S.δ + S.ε_sh) (b := -(S.βStep / 4))
      (by
        rw [S.hεsh_eq]
        linarith only [S.hδ_β, S.hβ_pos]) (shrinkConst S.m S.rRawMax * (3 * S.C_Mboth)),
    eventually_mul_rpow_le (C := C_shFin) (e := -1) (t := δLayer d ε / 12)
      (by norm_num) (by linarith only [S.hδl_pos])] with n hN₁₃ hN₁₄
  intro g hg P hCore ℓ hℓ r rPos rOut M D0W M_both shProb
  have lb := S.layerBounds hCore.hn1 hℓ
  have hMb0 : 0 ≤ M_both := hCore.hStepOK.hγ0.trans ((le_max_left P.γ M).trans (le_max_right _ _))
  have hinner := S.shrink_inner_le hCore.hn1 lb.hrraw_le hMb0 (S.shrink_M_both_le hCore hℓ) hN₁₃
  have hsq_le := sq_add_one_pow_le hCore.hn1 lb.hrraw_le
  have h1p : 1 + ((n ^ 2 + 1 : ℝ) ^ rOut) ≤
      2 * ((2 : ℝ) ^ S.rRawMax * (n : ℝ) ^ (2 * (S.rRawMax : ℝ))) := by
    have h1 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (n := S.rRawMax) (by norm_num : (1 : ℝ) ≤ 2))
      (Real.one_le_rpow lb.hn_one (by positivity : (0 : ℝ) ≤ 2 * (S.rRawMax : ℝ)))
    linarith only [hsq_le, h1]
  have hq0 := hCore.hStepOK.hq0
  have hp0 := hCore.hStepOK.hp0
  have hγsh0 := hCore.hStepOK.hγsh0
  have hsc0 := shrinkConst_nonneg S.m rOut
  have hpow_m : (shrinkConst S.m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ S.m ≤
      (n : ℝ) ^ (-((S.m : ℝ) * (S.βStep / 4))) :=
    (pow_le_pow_left₀ (by positivity) hinner S.m).trans_eq (by have := lb.hn_pos; real_log)
  have hg1 : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le lb.hn_one (by linarith only [S.hη₀_pos, S.hη₀_le]))
  have hsh_raw : shProb ≤ (2 * (2 : ℝ) ^ S.rRawMax * (2 : ℝ) ^ S.rRawMax) *
      (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (S.rRawMax : ℝ) - (S.m : ℝ) * (S.βStep / 4)) := by
    calc shProb ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) *
            (2 * ((2 : ℝ) ^ S.rRawMax * (n : ℝ) ^ (2 * (S.rRawMax : ℝ)))) *
            ((2 : ℝ) ^ S.rRawMax * (n : ℝ) ^ (2 * (S.rRawMax : ℝ))) *
            (n : ℝ) ^ (-((S.m : ℝ) * (S.βStep / 4))) := by
          dsimp only [shProb]
          gcongr
      _ = (2 * (2 : ℝ) ^ S.rRawMax * (2 : ℝ) ^ S.rRawMax) *
            (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (S.rRawMax : ℝ) - (S.m : ℝ) * (S.βStep / 4)) := by
          have := lb.hn_pos
          real_log
  exact S.shrink_planted_of_raw_le hCore.h2k hCore.hStepOK hsh_raw hN₁₄

/-- Nonnegativity of the layer-`ℓ` raw-gate weight `W` under `ParamsStepOK`. -/
private theorem ParamSetup.raw_W_nonneg {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n ℓ : ℕ} (hStepOK : ParamsStepOK n (S.mkP n)) :
    let P := S.mkP n
    let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r
    let M := cleanSpreadBound rPos (P.thresh 0 + 1)
    0 ≤ (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos := by
  intro P r rPos M
  have hγ0 : 0 ≤ P.γ := hStepOK.hγ0
  have hτ0 : 0 < P.τ := hStepOK.hτ0
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos
    (by linarith only [P.thresh_nonneg hStepOK.hL1 0])
  positivity

/-- Asymptotic raw-gate truncation-weight error bound (first part of `hraw_eval_err`). -/
private theorem ParamSetup.eventually_raw_trW_err {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      S.AsympCore n →
      ∀ ℓ < d,
        let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
        let M := cleanSpreadBound rPos (P.thresh 0 + 1)
        let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * r + 1)) ^ S.s
        let W := (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
        let β_max := ((d + 1 : ℕ) : ℝ) * S.βStep
        let trW := P.γ * ((2 : ℝ) ^ ((S.s + 1) * r) * P.γ) ^ S.s +
          ((2 : ℝ) ^ (S.s * r) * P.γ) ^ S.s + D0W * W ^ S.s
        (g : ℝ) * (2 : ℝ) ^ rOut * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β_max * (k : ℝ)) * trW ≤
          δLayer d ε / 24 := by
  filter_upwards [eventually_mul_rpow_le (C := (2 : ℝ) ^ S.rRawMax * (2 * (k : ℝ)) ^ k * 4)
      (e := -1) (t := δLayer d ε / 24) (by norm_num) (by linarith only [S.hδl_pos])] with n hN₁₅
  intro g hg P hCore ℓ hℓ r rPos rOut M D0W W β_max trW
  have hγ0 := hCore.hStepOK.hγ0
  have hW0 : 0 ≤ W := S.raw_W_nonneg hCore.hStepOK
  have h2p1 := hCore.h2γ_pos ℓ hℓ
  have h2p2 : (2 : ℝ) ^ (S.s * r) * P.γ ≤ (n : ℝ) ^ (-(S.ε_γ / 2)) :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right r (Nat.le_succ S.s))) hγ0).trans h2p1
  have hpow_s := S.pow_s_le_neg_k_add_4 hCore.hn1 le_rfl
  have htrW : trW ≤ 4 * (n : ℝ) ^ (-((k : ℝ) + 4)) := by
    have ht1 : P.γ * ((2 : ℝ) ^ ((S.s + 1) * r) * P.γ) ^ S.s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) :=
      (mul_le_of_le_one_left (by positivity) hCore.hStepOK.hγ1).trans
        ((pow_le_pow_left₀ (by positivity) h2p1 S.s).trans hpow_s)
    have ht2 : ((2 : ℝ) ^ (S.s * r) * P.γ) ^ S.s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) :=
      (pow_le_pow_left₀ (by positivity) h2p2 S.s).trans hpow_s
    have ht3 : D0W * W ^ S.s ≤ 2 * (n : ℝ) ^ (-((k : ℝ) + 4)) :=
      mul_le_mul (hCore.hD0W ℓ hℓ)
        ((pow_le_pow_left₀ hW0 (hCore.hW ℓ hℓ) S.s).trans hpow_s) (by positivity) (by norm_num)
    dsimp only [trW]; linarith only [ht1, ht2, ht3]
  exact (S.eval_budget_combine_le hCore.hn1 (rRaw_widthAt_le S.hs1 hℓ.le) (by norm_num) hg htrW
    (by dsimp only [β_max]; linarith only [S.hβ_eta, S.hη₀_pos, S.hη₀_half])).trans hN₁₅

/-- Moment-term bound inside `eventually_raw_batch_err`. -/
private theorem ParamSetup.raw_batch_moment_le {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε)
    {n g ℓ : ℕ} (lb : S.LayerBounds n ℓ) (hτ0 : 0 < (S.mkP n).τ)
    (hgbCnt : (g : ℝ) * (((n ^ 2 + 1 : ℝ) ^ rRaw S.s (widthAt S.s ℓ)) *
        ((n ^ 2 + 1 : ℝ) ^ ((S.s + 1) * widthAt S.s ℓ))) ≤
      (2 : ℝ) ^ (S.rRawMax + S.rPos) *
        (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ)))
    (hN₁₈ : (2 : ℝ) ^ (S.rRawMax + S.rPos) *
      ((2 : ℝ) ^ (2 * (S.m * (S.rPos + S.rD) + k.choose 2) + 4)) ^ S.m *
      (n : ℝ) ^ (-1 : ℝ) ≤ δLayer d ε / 72) :
    let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
    (g : ℝ) * (((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)) *
      ((2 : ℝ) ^ (2 * (S.m * (rPos + r) + k.choose 2) + 4) * (S.mkP n).τ) ^ S.m ≤
      δLayer d ε / 72 := by
  intro r rPos rOut
  set C_bCnt : ℝ := (2 : ℝ) ^ (S.rRawMax + S.rPos)
  set C_bMom : ℝ := C_bCnt * ((2 : ℝ) ^ (2 * (S.m * (S.rPos + S.rD) + k.choose 2) + 4)) ^ S.m
  have hpow_le : ((2 : ℝ) ^ (2 * (S.m * (rPos + r) + k.choose 2) + 4) * (S.mkP n).τ) ^ S.m ≤
      ((2 : ℝ) ^ (2 * (S.m * (S.rPos + S.rD) + k.choose 2) + 4)) ^ S.m *
        (n : ℝ) ^ (-((S.m : ℝ) * (S.δ / 2))) := by
    rw [mul_pow]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by
      have := Nat.mul_le_mul_left S.m (Nat.add_le_add lb.hrp_le lb.hr_le)
      dsimp only [rPos, r]; omega)) S.m)
      (le_of_eq (by have := lb.hn_pos; real_log [ParamSetup.mkP, mkApproxParams]))
      (by positivity) (by positivity)
  have hexp : ((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ) +
      (-((S.m : ℝ) * (S.δ / 2))) ≤ -1 := by
    have hm1 := S.hm_gap.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg S.m))
    linarith only [hm1]
  calc _ ≤ (C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ))) *
          (((2 : ℝ) ^ (2 * (S.m * (S.rPos + S.rD) + k.choose 2) + 4)) ^ S.m *
            (n : ℝ) ^ (-((S.m : ℝ) * (S.δ / 2)))) :=
        mul_le_mul hgbCnt hpow_le (by positivity) (by positivity)
    _ = C_bMom * ((n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ)) *
          (n : ℝ) ^ (-((S.m : ℝ) * (S.δ / 2)))) := by dsimp only [C_bMom]; ring
    _ ≤ C_bMom * (n : ℝ) ^ (-1 : ℝ) := by
        have := lb.hn_pos
        have := lb.hn_one
        real_log [C_bMom, hexp]
    _ ≤ δLayer d ε / 72 := hN₁₈

/-- Asymptotic raw-gate batch-failure error bound (second part of `hraw_eval_err`). -/
private theorem ParamSetup.eventually_raw_batch_err {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      S.AsympCore n →
      ∀ ℓ < d,
        let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
        let bCnt := ((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)
        let bErr := 2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) +
          ((2 : ℝ) ^ (2 * (S.m * (rPos + r) + k.choose 2) + 4) * P.τ) ^ S.m +
          ((n ^ 2 + 1 : ℝ) ^ r) *
            Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))
        (g : ℝ) * bCnt * bErr ≤ δLayer d ε / 24 := by
  have hRpos_pos : 1 ≤ S.rPos := Nat.mul_pos (Nat.succ_pos S.s) (widthAt_pos S.hs1 d)
  set C_bCnt : ℝ := (2 : ℝ) ^ (S.rRawMax + S.rPos)
  set c_exp : ℝ := 1 / (8 * (S.rPos : ℝ) * (1 + (2 : ℝ) ^ S.rPos))
  set C_bMom : ℝ := C_bCnt * ((2 : ℝ) ^ (2 * (S.m * (S.rPos + S.rD) + k.choose 2) + 4)) ^ S.m
  filter_upwards [eventually_rpow_exp_neg_le (C := 2 * C_bCnt)
      (b := ((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ)) (c₁ := c_exp) (a := S.δ)
      (t := δLayer d ε / 72) (by positivity) S.hδ_pos (by linarith only [S.hδl_pos]),
    eventually_rpow_exp_neg_le (C := C_bCnt * (2 : ℝ) ^ S.rD)
      (b := ((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ) + 2 * (S.rD : ℝ))
      (c₁ := c_exp) (a := S.δ / 2) (t := δLayer d ε / 72) (by positivity)
      (by linarith only [S.hδ_pos]) (by linarith only [S.hδl_pos]),
    eventually_mul_rpow_le (C := C_bMom) (e := -1) (t := δLayer d ε / 72)
      (by norm_num) (by linarith only [S.hδl_pos])] with n hN₁₆ hN₁₇ hN₁₈
  intro g hg P hCore ℓ hℓ r rPos rOut bCnt bErr
  have lb := S.layerBounds hCore.hn1 hℓ
  have hg1 : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le lb.hn_one (by linarith only [S.hη₀_pos, S.hη₀_le]))
  have hgbCnt : (g : ℝ) * (((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)) ≤
      C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ)) := by
    calc _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) *
            (((2 : ℝ) ^ S.rRawMax * (n : ℝ) ^ (2 * (S.rRawMax : ℝ))) *
             ((2 : ℝ) ^ S.rPos * (n : ℝ) ^ (2 * (S.rPos : ℝ)))) := by
          have := sq_add_one_pow_le hCore.hn1 lb.hrraw_le
          have := sq_add_one_pow_le hCore.hn1 lb.hrp_le
          gcongr
      _ = C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ)) := by
          have := lb.hn_pos
          real_log [C_bCnt]
  have hden_le : 8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos) ≤
      8 * (S.rPos : ℝ) * (1 + (2 : ℝ) ^ S.rPos) := by
    have : (rPos : ℝ) ≤ (S.rPos : ℝ) := by exact_mod_cast lb.hrp_le
    have : (2 : ℝ) ^ rPos ≤ (2 : ℝ) ^ S.rPos := pow_le_pow_right₀ (by norm_num) lb.hrp_le
    gcongr
  have hrp_pos : 0 < (rPos : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos S.s) (widthAt_pos S.hs1 ℓ))
  have hexp_mono : ∀ x : ℝ, 0 ≤ x →
      Real.exp (-x / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) ≤ Real.exp (-c_exp * x) :=
    fun x hx => Real.exp_le_exp.mpr (by
      rw [neg_div, show -c_exp * x = -(x / (8 * (S.rPos : ℝ) * (1 + (2 : ℝ) ^ S.rPos))) by
        dsimp only [c_exp]
        ring]
      exact neg_le_neg (div_le_div_of_nonneg_left hx (by positivity) hden_le))
  have hb1 : (g : ℝ) * bCnt *
      (2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))) ≤ δLayer d ε / 72 := by
    have hexp := hexp_mono P.L (Real.rpow_nonneg lb.hn_pos.le _)
    calc _ ≤ (C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ))) *
            (2 * Real.exp (-c_exp * (n : ℝ) ^ S.δ)) :=
          mul_le_mul hgbCnt (mul_le_mul_of_nonneg_left hexp (by norm_num))
            (by positivity) (by positivity)
      _ = (2 * C_bCnt) * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ)) *
            Real.exp (-c_exp * (n : ℝ) ^ S.δ) := by ring
      _ ≤ δLayer d ε / 72 := hN₁₆
  have hb2 := S.raw_batch_moment_le lb hCore.hStepOK.hτ0 hgbCnt hN₁₈
  have hb3 : (g : ℝ) * bCnt * (((n ^ 2 + 1 : ℝ) ^ r) *
      Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))) ≤ δLayer d ε / 72 := by
    have hτL : P.τ * P.L = (n : ℝ) ^ (S.δ / 2) := by
      have := lb.hn_pos
      real_log [P, ParamSetup.mkP, mkApproxParams]
    have hexp : Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) ≤
        Real.exp (-c_exp * (n : ℝ) ^ (S.δ / 2)) := by
      rw [hτL]
      exact hexp_mono _ (Real.rpow_nonneg lb.hn_pos.le _)
    calc _ ≤ (C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ))) *
            (((2 : ℝ) ^ S.rD * (n : ℝ) ^ (2 * (S.rD : ℝ))) *
              Real.exp (-c_exp * (n : ℝ) ^ (S.δ / 2))) :=
          mul_le_mul hgbCnt (mul_le_mul (sq_add_one_pow_le hCore.hn1 lb.hr_le) hexp
            (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)
      _ = (C_bCnt * (2 : ℝ) ^ S.rD) *
            (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (S.rRawMax : ℝ) + 2 * (S.rPos : ℝ) +
              2 * (S.rD : ℝ)) * Real.exp (-c_exp * (n : ℝ) ^ (S.δ / 2)) := by
          have := lb.hn_pos
          real_log [C_bCnt]
      _ ≤ δLayer d ε / 72 := hN₁₇
  dsimp only [bErr]
  linarith only [hb1, hb2, hb3]

/-- Asymptotic restriction-eval error bound (`hrestr_eval_err`). -/
private theorem ParamSetup.eventually_restr_eval_err {k d : ℕ} {η ε : ℝ}
    (S : ParamSetup k d η ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      S.AsympCore n →
      ∀ ℓ < d,
        let rOut := rRaw S.s (widthAt S.s ℓ); let rNext := widthAt S.s (ℓ + 1)
        let γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s
        let β_max := ((d + 1 : ℕ) : ℝ) * S.βStep
        let trW := P.γShrunk * ((2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s +
          ((2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s + γ₁ * ((2 : ℝ) ^ rNext * γ₁) ^ S.s
        (g : ℝ) * (2 : ℝ) ^ rNext * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β_max * (k : ℝ)) * trW ≤
          δLayer d ε / 12 := by
  filter_upwards [eventually_mul_rpow_le (C := (2 : ℝ) ^ S.rNext * (2 * (k : ℝ)) ^ k * 3)
      (e := -1) (t := δLayer d ε / 12) (by norm_num) (by linarith only [S.hδl_pos])] with n hN₁₉
  intro g hg P hCore ℓ hℓ rOut rNext γ₁ β_max trW
  have hγsh0 := hCore.hStepOK.hγsh0
  have hγsh1 : P.γShrunk ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hCore.hn1)
      (by linarith only [S.hεsh_pos])
  have h2γ₁ := hCore.h2γ₁ ℓ hℓ
  have h2γsh : (2 : ℝ) ^ (S.s * rOut) * P.γShrunk ≤ (n : ℝ) ^ (-(S.ε_sh / 4)) :=
    (S.two_pow_mul_γShrunk_le hγsh0).trans h2γ₁
  have hpow_s := S.pow_s_le_neg_k_add_4 hCore.hn1 (e := S.ε_sh / 4)
    (by rw [S.hεγ_eq, S.hεsh_eq]; linarith only [S.hβ_pos])
  have hγ₁0 : 0 ≤ γ₁ := by dsimp only [γ₁]; positivity
  have htrW : trW ≤ 3 * (n : ℝ) ^ (-((k : ℝ) + 4)) := by
    have ht1 : P.γShrunk * ((2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s ≤
        (n : ℝ) ^ (-((k : ℝ) + 4)) :=
      (mul_le_of_le_one_left (by positivity) hγsh1).trans
        ((pow_le_pow_left₀ (by positivity) h2γsh S.s).trans hpow_s)
    have ht2 : ((2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) :=
      (pow_le_pow_left₀ (by positivity) h2γsh S.s).trans hpow_s
    have ht3 : γ₁ * ((2 : ℝ) ^ rNext * γ₁) ^ S.s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) :=
      (mul_le_of_le_one_left (by positivity) (hCore.hStepOK.hγ_sh_sm ℓ hℓ)).trans
        ((pow_le_pow_left₀ (by positivity) h2γ₁ S.s).trans hpow_s)
    dsimp only [trW]; linarith only [ht1, ht2, ht3]
  exact (S.eval_budget_combine_le hCore.hn1 (widthAt_mono S.hs1 (Nat.succ_le_succ hℓ.le))
    (by norm_num) hg htrW
    (by dsimp only [β_max]; linarith only [S.hβ_eta, S.hη₀_pos, S.hη₀_half])).trans hN₁₉

/-- Asymptotic raw smallness error bound (`hraw_small_err`). -/
private theorem ParamSetup.eventually_raw_small_err {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      S.AsympCore n →
      ∀ ℓ < d,
        let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
        let M := cleanSpreadBound rPos (P.thresh 0 + 1)
        let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * r + 1)) ^ S.s
        let W := (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
        let β_max := ((d + 1 : ℕ) : ℝ) * S.βStep
        let ndW := P.γ * (1 + (2 : ℝ) ^ ((S.s + 1) * r) * P.γ) ^ S.s +
          (1 + (2 : ℝ) ^ (S.s * r) * P.γ) ^ S.s + D0W * ((1 + M) * (1 + W) ^ S.s)
        (g : ℝ) * (2 : ℝ) ^ rOut * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4) * ndW ≤ δLayer d ε / 12 := by
  set cNd : ℝ := (2 : ℝ) ^ S.s + (2 : ℝ) ^ S.s + 2 * (1 + S.C_M) * (2 : ℝ) ^ S.s
  filter_upwards [eventually_mul_rpow_le (C := (2 : ℝ) ^ S.rRawMax * (2 * (k : ℝ)) ^ k * cNd)
      (e := -(S.η₀ / 2)) (t := δLayer d ε / 12) (by linarith only [S.hη₀_pos])
      (by linarith only [S.hδl_pos])] with n hN₂₀
  intro g hg P hCore ℓ hℓ r rPos rOut M D0W W β_max ndW
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hCore.hn1
  have hγ0 := hCore.hStepOK.hγ0
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos
    (by linarith only [P.thresh_nonneg hCore.hStepOK.hL1 0])
  have hW0 : 0 ≤ W := S.raw_W_nonneg hCore.hStepOK
  have hε_le1 : (n : ℝ) ^ (-(S.ε_γ / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_one (by linarith only [S.hεγ_pos])
  have hW1 : W ≤ 1 := (hCore.hW ℓ hℓ).trans hε_le1
  have h2γ1 : (2 : ℝ) ^ ((S.s + 1) * r) * P.γ ≤ 1 := (hCore.h2γ_pos ℓ hℓ).trans hε_le1
  have h2γ2 : (2 : ℝ) ^ (S.s * r) * P.γ ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right r (Nat.le_succ S.s))) hγ0).trans h2γ1
  have h1n : (1 : ℝ) ≤ (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
    Real.one_le_rpow hn_one (mul_nonneg (Nat.cast_nonneg _) S.hδ_pos.le)
  have hndW : ndW ≤ cNd * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
    have ht1 : P.γ * (1 + (2 : ℝ) ^ ((S.s + 1) * r) * P.γ) ^ S.s ≤
        (2 : ℝ) ^ S.s * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
      (mul_le_of_le_one_left (by positivity) hCore.hStepOK.hγ1).trans
        ((pow_le_pow_left₀ (by positivity) (by linarith only [h2γ1]) S.s).trans
          (le_mul_of_one_le_right (by positivity) h1n))
    have ht2 : (1 + (2 : ℝ) ^ (S.s * r) * P.γ) ^ S.s ≤
        (2 : ℝ) ^ S.s * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) :=
      (pow_le_pow_left₀ (by positivity) (by linarith only [h2γ2]) S.s).trans
        (le_mul_of_one_le_right (by positivity) h1n)
    have h1M := S.one_add_cleanSpreadBound_le hCore.hn1 hℓ
    have hD0 := hCore.hD0W ℓ hℓ
    have h1W : (1 + W) ^ S.s ≤ (2 : ℝ) ^ S.s :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hW1]) S.s
    have ht3 : D0W * ((1 + M) * (1 + W) ^ S.s) ≤
        2 * (1 + S.C_M) * (2 : ℝ) ^ S.s * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by
      have hD0_nn : 0 ≤ D0W := by dsimp only [D0W]; positivity
      have hCM0 := S.C_M_nonneg
      calc D0W * ((1 + M) * (1 + W) ^ S.s)
          ≤ 2 * (((1 + S.C_M) * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ)) * (2 : ℝ) ^ S.s) := by
            gcongr
        _ = 2 * (1 + S.C_M) * (2 : ℝ) ^ S.s * (n : ℝ) ^ (((S.rPos ^ 2 : ℕ) : ℝ) * S.δ) := by ring
    dsimp only [ndW, cNd]; linarith only [ht1, ht2, ht3]
  have hCM0 := S.C_M_nonneg
  exact (S.eval_budget_combine_le hCore.hn1 (rRaw_widthAt_le S.hs1 hℓ.le)
    (by dsimp only [cNd]; positivity) hg hndW
    (by dsimp only [β_max]
        linarith only [S.rPos_sq_mul_δ_le_s, S.hδ_η, S.hβ_eta, S.hη₀_pos])).trans hN₂₀

/-- Asymptotic restricted smallness error bound (`hrestr_small_err`). -/
private theorem ParamSetup.eventually_restr_small_err {k d : ℕ} {η ε : ℝ}
    (S : ParamSetup k d η ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      S.AsympCore n →
      ∀ ℓ < d,
        let rOut := rRaw S.s (widthAt S.s ℓ); let rNext := widthAt S.s (ℓ + 1)
        let γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s
        let β_max := ((d + 1 : ℕ) : ℝ) * S.βStep
        let ndW := P.γShrunk * (1 + (2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s +
          (1 + (2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s +
          γ₁ * (1 + (2 : ℝ) ^ rNext * γ₁) ^ S.s
        (g : ℝ) * (2 : ℝ) ^ rNext * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4) * ndW ≤ δLayer d ε / 12 := by
  filter_upwards [eventually_mul_rpow_le
      (C := (2 : ℝ) ^ S.rNext * (2 * (k : ℝ)) ^ k * (3 * (2 : ℝ) ^ S.s))
      (e := -(S.η₀ / 2)) (t := δLayer d ε / 12) (by linarith only [S.hη₀_pos])
      (by linarith only [S.hδl_pos])] with n hN₂₁
  intro g hg P hCore ℓ hℓ rOut rNext γ₁ β_max ndW
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hCore.hn1
  have hγsh0 := hCore.hStepOK.hγsh0
  have hγsh1 : P.γShrunk ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_one (by linarith only [S.hεsh_pos])
  have h2γ₁ : (2 : ℝ) ^ rNext * γ₁ ≤ 1 :=
    (hCore.h2γ₁ ℓ hℓ).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hn_one (by linarith only [S.hεsh_pos]))
  have h2γsh : (2 : ℝ) ^ (S.s * rOut) * P.γShrunk ≤ 1 :=
    (S.two_pow_mul_γShrunk_le hγsh0).trans h2γ₁
  have hndW : ndW ≤ (3 * (2 : ℝ) ^ S.s) * (n : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    have ht1 : P.γShrunk * (1 + (2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s ≤ (2 : ℝ) ^ S.s :=
      (mul_le_of_le_one_left (by positivity) hγsh1).trans
        (pow_le_pow_left₀ (by positivity) (by linarith only [h2γsh]) S.s)
    have ht2 : (1 + (2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s ≤ (2 : ℝ) ^ S.s :=
      pow_le_pow_left₀ (by positivity) (by linarith only [h2γsh]) S.s
    have ht3 : γ₁ * (1 + (2 : ℝ) ^ rNext * γ₁) ^ S.s ≤ (2 : ℝ) ^ S.s :=
      (mul_le_of_le_one_left (by positivity) (hCore.hStepOK.hγ_sh_sm ℓ hℓ)).trans
        (pow_le_pow_left₀ (by dsimp only [γ₁]; positivity) (by linarith only [h2γ₁]) S.s)
    dsimp only [ndW]; linarith only [ht1, ht2, ht3]
  exact (S.eval_budget_combine_le hCore.hn1 (widthAt_mono S.hs1 (Nat.succ_le_succ hℓ.le))
    (by positivity) hg hndW
    (by dsimp only [β_max]; linarith only [S.hβ_eta, S.hη₀_pos])).trans hN₂₁

/-- Asymptotic instantiation of `ParamsLayerBudget` together with the final output-DNF error
bounds for all sufficiently large `n` and all gate counts `g ≤ n ^ ((k + 1) / 4 - η)`. -/
private theorem exists_paramsLayerBudget {k d : ℕ} {η ε : ℝ}
    (hk : 3 ≤ k) (hη : 0 < η) (hε : 0 < ε) :
    ∃ (s m : ℕ) (βStep ε_γ ε_sh δ : ℝ) (N : ℕ),
      0 < βStep ∧ ((d + 1 : ℕ) : ℝ) * βStep ≤ 1 / 4 ∧
      ∀ n : ℕ, N ≤ n → ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
        let P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
        ParamsLayerBudget n g P (ε / (8 * ((d + 1 : ℕ) : ℝ))) ∧
        P.γ ≤ ε / 16 ∧
        (2 : ℝ) ^ widthAt s d * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16 := by
  have hα_pos : 0 < cliqueAlpha k := cliqueAlpha_pos (by omega)
  set η₀ : ℝ := min η (1 / 2)
  have hη₀_pos : 0 < η₀ := lt_min hη (by norm_num)
  set βStep : ℝ := min (η₀ / (16 * (((d + 1 : ℕ) : ℝ) * (k : ℝ))))
    (min (cliqueAlpha k / 16) (1 / (8 * ((d + 1 : ℕ) : ℝ))))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hβ_pos : 0 < βStep := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hβ_eta : ((d + 1 : ℕ) : ℝ) * βStep * (k : ℝ) ≤ η₀ / 16 := by
    rw [mul_right_comm]
    exact mul_le_div_of_le_div_mul le_rfl (by positivity) (by norm_num) hβ_pos.le (min_le_left _ _)
  have hβ_quarter : ((d + 1 : ℕ) : ℝ) * βStep ≤ 1 / 8 :=
    mul_le_div_of_le_div_mul le_rfl (by positivity) (by norm_num) hβ_pos.le
      ((min_le_right _ _).trans (min_le_right _ _))
  set ε_γ : ℝ := βStep / 8
  set ε_sh : ℝ := βStep / 2
  set s : ℕ := Nat.ceil (((k : ℝ) + 4) / (ε_γ / 2)) + 1
  have hs1 : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le _)
  have hs_γ : (k : ℝ) + 4 ≤ (s : ℝ) * (ε_γ / 2) :=
    (div_le_iff₀ (by positivity)).mp
      ((Nat.le_ceil _).trans (by dsimp only [s]; exact_mod_cast Nat.le_succ _))
  set R_pos : ℕ := rPosMax s d
  set R_raw : ℕ := rRaw s (widthAt s d)
  set denom1 : ℝ := ((s * R_pos ^ 2 + R_pos + 1 : ℕ) : ℝ)
  set δ : ℝ := min (min (ε_γ / (4 * denom1)) (βStep / (16 * denom1))) (η₀ / (16 * denom1))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_γ : ((s * R_pos ^ 2 + R_pos : ℕ) : ℝ) * δ ≤ ε_γ / 4 :=
    mul_le_div_of_le_div_mul (by dsimp only [denom1]; exact_mod_cast Nat.le_succ _)
      (by positivity) (by norm_num) hδ_pos.le ((min_le_left _ _).trans (min_le_left _ _))
  have hle_den : ((s * R_pos ^ 2 : ℕ) : ℝ) ≤ denom1 := by
    dsimp only [denom1]; exact_mod_cast (by omega : s * R_pos ^ 2 ≤ s * R_pos ^ 2 + R_pos + 1)
  have hδ_β : ((s * R_pos ^ 2 : ℕ) : ℝ) * δ ≤ βStep / 16 :=
    mul_le_div_of_le_div_mul hle_den (by positivity) (by norm_num) hδ_pos.le
      ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_η : ((s * R_pos ^ 2 : ℕ) : ℝ) * δ ≤ η₀ / 16 :=
    mul_le_div_of_le_div_mul hle_den (by positivity) (by norm_num) hδ_pos.le (min_le_right _ _)
  set m : ℕ := Nat.ceil ((3 * (k : ℝ) + 4 * (R_raw : ℝ) + 4 * (R_pos : ℝ) + 10) /
    min (δ / 2) (βStep / 4)) + 1
  have hm_gap : 3 * (k : ℝ) + 4 * (R_raw : ℝ) + 4 * (R_pos : ℝ) + 10 ≤
      (m : ℝ) * min (δ / 2) (βStep / 4) :=
    (div_le_iff₀ (lt_min (by positivity) (by positivity))).mp
      ((Nat.le_ceil _).trans (by dsimp only [m]; exact_mod_cast Nat.le_succ _))
  let S : ParamSetup k d η ε :=
    ⟨s, m, η₀, βStep, ε_γ, ε_sh, δ, hk, hε, hη₀_pos, min_le_left _ _, min_le_right _ _,
     hs1, hβ_pos, hβ_eta, (min_le_right _ _).trans (min_le_left _ _), hβ_quarter,
     rfl, rfl, hs_γ, hδ_pos, hδ_γ, hδ_β, hδ_η, hm_gap⟩
  have hall : ∀ᶠ n : ℕ in atTop,
      ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
        let P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
        ParamsLayerBudget n g P (ε / (8 * ((d + 1 : ℕ) : ℝ))) ∧
        P.γ ≤ ε / 16 ∧
        (2 : ℝ) ^ widthAt s d * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16 := by
    filter_upwards [S.eventually_stepOK_core, S.eventually_shrink_err,
      S.eventually_raw_trW_err, S.eventually_raw_batch_err, S.eventually_restr_eval_err,
      S.eventually_raw_small_err, S.eventually_restr_small_err] with
      n hA hB hC1 hC2 hD hE1 hE2 g hg
    obtain ⟨hCore, hsz, hk_sm, htail, hbat, hγ_eps, hfin⟩ := hA
    exact ⟨⟨hCore.hStepOK, rfl, rfl, by positivity, hsz, hk_sm, htail, hbat,
      hB g hg hCore,
      fun ℓ hℓ => (add_le_add (hC1 g hg hCore ℓ hℓ) (hC2 g hg hCore ℓ hℓ)).trans
        (by linarith only),
      hD g hg hCore, hE1 g hg hCore, hE2 g hg hCore⟩, hγ_eps, hfin⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  exact ⟨s, m, βStep, ε_γ, ε_sh, δ, N, hβ_pos, by linarith only [hβ_quarter], hN⟩

/-! ### Section 3: Vertex-subsample weight concentration (`weight_concentrates`) -/

/-- On the good cardinality event `|m - n * Q| < δ * (n * Q)`, the normalized `k`-subset ratio
`m.choose k / (n.choose k * Q ^ k)` is within `ε / 8` of `1`. -/
private theorem abs_one_sub_choose_ratio_le {n m k : ℕ} {Q δ ε : ℝ}
    (hn1 : 1 ≤ n) (hkn : k ≤ n) (hQ0 : 0 < Q) (hδ0 : 0 < δ)
    (hδ_8k : 8 * (k : ℝ) * δ ≤ 1) (hδ_eps : 128 * (k : ℝ) * δ ≤ ε) (hδ_half : δ ≤ 1 / 8)
    (hk_le_half : (k : ℝ) ≤ (δ / 2) * ((n : ℝ) * Q)) (hk_le_n : (k : ℝ) ≤ δ * (n : ℝ))
    (habs_lt : |(m : ℝ) - (n : ℝ) * Q| < δ * ((n : ℝ) * Q)) :
    |1 - (m.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)| ≤ ε / 8 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1d_pos : 0 < 1 - δ := by linarith only [hδ_half]
  have h12d_pos : 0 < 1 - 2 * δ := by linarith only [hδ_half]
  have habs := abs_lt.mp habs_lt
  have hlo : (1 - δ) * ((n : ℝ) * Q) ≤ (m : ℝ) := by linarith only [habs.1]
  have hhi : (m : ℝ) ≤ (1 + δ) * ((n : ℝ) * Q) := by linarith only [habs.2]
  have hnQ_pos : 0 < (n : ℝ) * Q := mul_pos hn_pos hQ0
  have hkm : k ≤ m := by
    have h1 : (k : ℝ) ≤ (1 - δ) * ((n : ℝ) * Q) :=
      hk_le_half.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ_half]) hnQ_pos.le)
    exact_mod_cast h1.trans hlo
  have hmsub : (1 - 2 * δ) * ((n : ℝ) * Q) ≤ ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkm]; linarith only [hlo, hk_le_half, mul_pos hδ0 hnQ_pos]
  have hnsub : (1 - δ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkn]; linarith only [hk_le_n]
  set w : ℝ := (m.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)
  have hw_lo : (1 - 2 * δ) ^ k ≤ w := by
    have hnum : ((1 - 2 * δ) * ((n : ℝ) * Q)) ^ k / (k.factorial : ℝ) ≤ (m.choose k : ℝ) :=
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg h12d_pos.le hnQ_pos.le) hmsub k)
        hfac_pos.le).trans (choose_ge_sub_pow_div_factorial hkm)
    have hden : (n.choose k : ℝ) * Q ^ k ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * Q ^ k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℝ) k n) (pow_nonneg hQ0.le k)
    rw [le_div_iff₀ (mul_pos hch_pos (pow_pos hQ0 k))]
    calc (1 - 2 * δ) ^ k * ((n.choose k : ℝ) * Q ^ k)
        ≤ (1 - 2 * δ) ^ k * (((n : ℝ) ^ k / (k.factorial : ℝ)) * Q ^ k) :=
          mul_le_mul_of_nonneg_left hden (pow_nonneg h12d_pos.le k)
      _ = ((1 - 2 * δ) * ((n : ℝ) * Q)) ^ k / (k.factorial : ℝ) := by rw [mul_pow, mul_pow]; ring
      _ ≤ (m.choose k : ℝ) := hnum
  have hw_hi : w ≤ ((1 + δ) / (1 - δ)) ^ k := by
    have hnum : (m.choose k : ℝ) ≤ ((1 + δ) * ((n : ℝ) * Q)) ^ k / (k.factorial : ℝ) :=
      (Nat.choose_le_pow_div (α := ℝ) k m).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hhi k) hfac_pos.le)
    have hden : (((1 - δ) * (n : ℝ)) ^ k / (k.factorial : ℝ)) * Q ^ k ≤
        (n.choose k : ℝ) * Q ^ k :=
      mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg h1d_pos.le hn_pos.le) hnsub k) hfac_pos.le).trans
          (choose_ge_sub_pow_div_factorial hkn)) (pow_nonneg hQ0.le k)
    rw [div_le_iff₀ (mul_pos hch_pos (pow_pos hQ0 k))]
    calc (m.choose k : ℝ)
        ≤ ((1 + δ) * ((n : ℝ) * Q)) ^ k / (k.factorial : ℝ) := hnum
      _ = ((1 + δ) / (1 - δ)) ^ k * ((((1 - δ) * (n : ℝ)) ^ k / (k.factorial : ℝ)) * Q ^ k) := by
          rw [div_pow, mul_pow, mul_pow, mul_pow]
          have h1d : (1 - δ) ^ k ≠ 0 := pow_ne_zero k h1d_pos.ne'
          field_simp [h1d]
      _ ≤ ((1 + δ) / (1 - δ)) ^ k * ((n.choose k : ℝ) * Q ^ k) :=
          mul_le_mul_of_nonneg_left hden
            (pow_nonneg (div_nonneg (by linarith only [hδ0]) h1d_pos.le) k)
  have hkδ0 : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ0.le
  have hlow_eps : 1 - ε / 8 ≤ w := by
    have hb : 1 - (k : ℝ) * (2 * δ) ≤ (1 - 2 * δ) ^ k := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (a := -(2 * δ)) (by linarith only [hδ_half]) k
    linarith only [hw_lo, hb, hδ_eps, hkδ0, show (k : ℝ) * (2 * δ) = 2 * (k : ℝ) * δ by ring]
  have hhi_eps : w ≤ 1 + ε / 8 := by
    have hrat : (1 + δ) / (1 - δ) ≤ (1 - 3 * δ)⁻¹ := by
      rw [div_le_iff₀ h1d_pos, le_inv_mul_iff₀ (by linarith only [hδ_half])]
      nlinarith only [hδ0, sq_nonneg δ]
    have hpow_hi : ((1 + δ) / (1 - δ)) ^ k ≤ ((1 - 3 * δ) ^ k)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (div_nonneg (by linarith only [hδ0]) h1d_pos.le) hrat k
    have hb : 1 - (k : ℝ) * (3 * δ) ≤ (1 - 3 * δ) ^ k := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (a := -(3 * δ)) (by linarith only [hδ_half]) k
    have hinv_le : ((1 - 3 * δ) ^ k)⁻¹ ≤ 1 + 6 * (k : ℝ) * δ := by
      have hpos1 : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) * (3 * δ) := by
        linarith only [hδ_8k, show (k : ℝ) * (3 * δ) = 3 * (k : ℝ) * δ by ring]
      have hpos2 : 0 < (1 - 3 * δ) ^ k := lt_of_lt_of_le (by norm_num) (hpos1.trans hb)
      rw [inv_le_iff_one_le_mul₀ hpos2, mul_comm]
      have h1 : 1 ≤ (1 - (k : ℝ) * (3 * δ)) * (1 + 6 * (k : ℝ) * δ) := by
        have h3 : (k : ℝ) * (3 * δ) = 3 * ((k : ℝ) * δ) := by ring
        have h6 : 6 * (k : ℝ) * δ = 6 * ((k : ℝ) * δ) := by ring
        have h8 : 8 * ((k : ℝ) * δ) ≤ 1 := by linarith only [hδ_8k]
        rw [h3, h6]; nlinarith only [hkδ0, h8]
      exact h1.trans (mul_le_mul_of_nonneg_right hb (by linarith only [hkδ0]))
    linarith only [hw_hi, hpow_hi, hinv_le, hδ_eps, hkδ0]
  rw [abs_le]; constructor <;> linarith only [hlow_eps, hhi_eps]

/-- Chebyshev bound on the bad-event expectation `E[w(U') * 1_{¬Good(U')}]` inside
`weight_concentrates`. -/
private theorem bernExpect_weight_bad_le {n k : ℕ} {Q δ : ℝ}
    (hkn : k ≤ n) (hn_pos : (0 : ℝ) < (n : ℝ)) (hQ0 : 0 < Q) (hQ1 : Q ≤ 1)
    (hδ_pos : 0 < δ) (hk_le_half : (k : ℝ) ≤ (δ / 2) * ((n : ℝ) * Q)) :
    let Good : Finset (Fin n) → Prop := fun U' =>
      |(U'.card : ℝ) - (n : ℝ) * Q| < δ * ((n : ℝ) * Q)
    let w : Finset (Fin n) → ℝ := fun U' =>
      (U'.card.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)
    bernExpect (univ : Finset (Fin n)) Q (fun U' => if ¬Good U' then w U' else 0) ≤
      4 / (δ ^ 2 * ((n : ℝ) * Q)) := by
  classical
  intro Good w
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hrew : ∀ U' : Finset (Fin n), (if ¬Good U' then w U' else 0) =
      ((n.choose k : ℝ) * Q ^ k)⁻¹ *
        ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
          if X ⊆ U' then (if ¬Good U' then (1 : ℝ) else 0) else 0 := by
    intro U'
    rw [← sum_filter, powersetCard_filter_subset_eq_powersetCard (subset_univ U'), sum_const,
      card_powersetCard, nsmul_eq_mul]
    dsimp only [w]
    split_ifs <;> ring
  rw [bernExpect_congr fun U' _ => hrew U', bernExpect_mul_const, bernExpect_sum]
  calc ((n.choose k : ℝ) * Q ^ k)⁻¹ *
          ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
            bernExpect (univ : Finset (Fin n)) Q
              (fun U' => if X ⊆ U' then (if ¬Good U' then (1 : ℝ) else 0) else 0)
      ≤ ((n.choose k : ℝ) * Q ^ k)⁻¹ *
          ∑ _X ∈ (univ : Finset (Fin n)).powersetCard k,
            (Q ^ k * (4 / (δ ^ 2 * ((n : ℝ) * Q)))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun X hX => ?_) (by positivity)
          have hXk : X.card = k := (mem_powersetCard.mp hX).2
          rw [bernExpect_mul_ind_subset (subset_univ X), hXk]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hQ0.le k)
          have hcard_c : (((univ : Finset (Fin n)) \ X).card : ℝ) = (n : ℝ) - (k : ℝ) := by
            rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin, hXk,
              Nat.cast_sub hkn]
          have hmono : bernProb ((univ : Finset (Fin n)) \ X) Q (fun V' => ¬Good (X ∪ V')) ≤
              bernProb ((univ : Finset (Fin n)) \ X) Q (fun V' =>
                (δ / 2) * ((n : ℝ) * Q) ≤
                  |(V'.card : ℝ) - (((univ : Finset (Fin n)) \ X).card : ℝ) * Q|) := by
            refine bernProb_mono hQ0.le hQ1 fun V' hV' hng => ?_
            have hdisj : Disjoint X V' := disjoint_of_subset_right hV' disjoint_sdiff_self_right
            have huc : ((X ∪ V').card : ℝ) = (k : ℝ) + (V'.card : ℝ) := by
              rw [card_union_of_disjoint hdisj, hXk, Nat.cast_add]
            simp only [Good, not_lt] at hng
            rw [huc] at hng
            rw [hcard_c]
            have hdiff : ((k : ℝ) + (V'.card : ℝ)) - (n : ℝ) * Q =
                ((V'.card : ℝ) - ((n : ℝ) - (k : ℝ)) * Q) + (k : ℝ) * (1 - Q) := by ring
            have hkQ : |(k : ℝ) * (1 - Q)| ≤ (δ / 2) * ((n : ℝ) * Q) := by
              rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith only [hQ1]))]
              exact (mul_le_of_le_one_right (Nat.cast_nonneg k) (by linarith only [hQ0])).trans
                hk_le_half
            have htri := abs_add_le ((V'.card : ℝ) - ((n : ℝ) - (k : ℝ)) * Q) ((k : ℝ) * (1 - Q))
            rw [← hdiff] at htri
            linarith only [hng, hkQ, htri]
          refine (show _ = bernProb ((univ : Finset (Fin n)) \ X) Q (fun V' => ¬Good (X ∪ V')) from
            bernExpect_congr fun V' _ => by by_cases h : Good (X ∪ V') <;> simp [h]).trans_le ?_
          refine hmono.trans ((bernProb_card_dev_ge _ hQ0.le hQ1 (by positivity)).trans ?_)
          rw [hcard_c]
          have hnum : ((n : ℝ) - (k : ℝ)) * Q ≤ (n : ℝ) * Q :=
            mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) k]) hQ0.le
          calc ((n : ℝ) - (k : ℝ)) * Q / ((δ / 2) * ((n : ℝ) * Q)) ^ 2
              ≤ ((n : ℝ) * Q) / ((δ / 2) * ((n : ℝ) * Q)) ^ 2 :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = 4 / (δ ^ 2 * ((n : ℝ) * Q)) := by
                have hne : (n : ℝ) * Q ≠ 0 := (mul_pos hn_pos hQ0).ne'
                field_simp [hne, hδ_pos.ne']
                ring
    _ = 4 / (δ ^ 2 * ((n : ℝ) * Q)) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hne : (n.choose k : ℝ) * Q ^ k ≠ 0 := (mul_pos hch_pos (pow_pos hQ0 k)).ne'
          field_simp [hne]

/-- `L¹` concentration of the normalized `k`-subset weight
`w(U') = (#U').choose k / (n.choose k * Q ^ k)` around `1` under `U' ~ Bernoulli(Q)` with
`Q = n ^ (-β_tot)` (`0 ≤ β_tot < 1`). -/
private theorem weight_concentrates {k : ℕ} {β_tot ε : ℝ} (hk : 2 ≤ k) (hβ0 : 0 ≤ β_tot)
    (hβ1 : β_tot < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let Q : ℝ := (n : ℝ) ^ (-β_tot)
      bernExpect (univ : Finset (Fin n)) Q (fun U' =>
        |1 - (U'.card.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)|) ≤ ε / 4 := by
  classical
  set δ : ℝ := min (1 / (8 * (k : ℝ))) (ε / (128 * (k : ℝ)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_8k : 8 * (k : ℝ) * δ ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (k : ℝ))).mp
      (show δ ≤ 1 / (8 * (k : ℝ)) from min_le_left _ _)
    linarith only [h1]
  have hδ_eps : 128 * (k : ℝ) * δ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * (k : ℝ))).mp
      (show δ ≤ ε / (128 * (k : ℝ)) from min_le_right _ _)
    linarith only [h1]
  have hδ_half : δ ≤ 1 / 8 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by exact_mod_cast (by omega : 8 ≤ 8 * k)))
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop (2 * k),
    ((tendsto_rpow_atTop (show 0 < 1 - β_tot by linarith only [hβ1])).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * (k : ℝ) / δ),
    eventually_mul_rpow_le (C := 5 / δ ^ 2) (e := -(1 - β_tot)) (t := ε / 8)
      (by linarith only [hβ1]) (by positivity)] with n h2k hN₁ hN₂
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  set Q : ℝ := (n : ℝ) ^ (-β_tot)
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hn_pos _
  have hQ1 : Q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_one (by linarith only [hβ0])
  have hnQ_eq : (n : ℝ) * Q = (n : ℝ) ^ (1 - β_tot) := by real_log [Q]
  have hnQ_ge : 2 * (k : ℝ) / δ ≤ (n : ℝ) * Q := hnQ_eq ▸ hN₁
  have hk_le_half : (k : ℝ) ≤ (δ / 2) * ((n : ℝ) * Q) := by
    have h1 : 2 * (k : ℝ) ≤ ((n : ℝ) * Q) * δ := (div_le_iff₀ hδ_pos).mp hnQ_ge
    linarith only [h1]
  have hk_le_n : (k : ℝ) ≤ δ * (n : ℝ) :=
    hk_le_half.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hn_pos.le hQ1)
      (by linarith only [hδ_pos])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) hn_pos.le))
  let Good : Finset (Fin n) → Prop := fun U' =>
    |(U'.card : ℝ) - (n : ℝ) * Q| < δ * ((n : ℝ) * Q)
  let w : Finset (Fin n) → ℝ := fun U' =>
    (U'.card.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)
  have hpt : ∀ U', |1 - w U'| ≤ (ε / 8) + (if ¬Good U' then (1 : ℝ) else 0) +
      (if ¬Good U' then w U' else 0) := by
    intro U'
    by_cases hG : Good U'
    · simp only [hG, not_true_eq_false, ↓reduceIte, add_zero]
      exact abs_one_sub_choose_ratio_le hn1 (by omega) hQ0 hδ_pos hδ_8k hδ_eps hδ_half hk_le_half
        hk_le_n hG
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      have hw0 : 0 ≤ w U' := by
        dsimp only [w]
        positivity
      have h1 : |1 - w U'| ≤ 1 + w U' := by
        rw [abs_le]
        constructor <;> linarith only [hw0]
      linarith only [h1, hε]
  have h1 : bernExpect (univ : Finset (Fin n)) Q (fun U' => |1 - w U'|) ≤
      ε / 8 + bernProb (univ : Finset (Fin n)) Q (fun U' => ¬Good U') +
        bernExpect (univ : Finset (Fin n)) Q (fun U' => if ¬Good U' then w U' else 0) := by
    refine (bernExpect_le_bernExpect hQ0.le hQ1 fun U' _ => hpt U').trans_eq ?_
    rw [bernExpect_add, bernExpect_add, bernExpect_const]
    congr 2
    exact bernExpect_congr fun U' _ => by by_cases h : Good U' <;> simp [h]
  have hBad1 : bernProb (univ : Finset (Fin n)) Q (fun U' => ¬Good U') ≤
      1 / (δ ^ 2 * ((n : ℝ) * Q)) := by
    have hmono : bernProb (univ : Finset (Fin n)) Q (fun U' => ¬Good U') ≤
        bernProb (univ : Finset (Fin n)) Q (fun U' =>
          δ * ((n : ℝ) * Q) ≤ |(U'.card : ℝ) - ((univ : Finset (Fin n)).card : ℝ) * Q|) :=
      bernProb_mono hQ0.le hQ1 fun U' _ hng => by
        simp only [Good, not_lt] at hng
        simpa using hng
    refine hmono.trans ((bernProb_card_dev_ge univ hQ0.le hQ1 (by positivity)).trans_eq ?_)
    simp only [card_univ, Fintype.card_fin]
    have hne : (n : ℝ) * Q ≠ 0 := (mul_pos hn_pos hQ0).ne'
    field_simp [hne]
  have hBad2 := bernExpect_weight_bad_le (by omega : k ≤ n) hn_pos hQ0 hQ1 hδ_pos hk_le_half
  have htail : 1 / (δ ^ 2 * ((n : ℝ) * Q)) + 4 / (δ ^ 2 * ((n : ℝ) * Q)) ≤ ε / 8 := by
    have hrew : 1 / (δ ^ 2 * ((n : ℝ) * Q)) + 4 / (δ ^ 2 * ((n : ℝ) * Q)) =
        (5 / δ ^ 2) * (n : ℝ) ^ (-(1 - β_tot)) := by
      rw [hnQ_eq, Real.rpow_neg hn_pos.le]
      ring
    exact hrew.trans_le hN₂
  linarith only [h1, hBad1, hBad2, htail]

/-! ### Section 4: Main theorems (`rossman_avg_distinguish_le`, `clique_size_lower_bound`) -/

/-- Monotonicity of `layerExpect` restricted to states maintaining `StateValid`. -/
private theorem layerExpect_le_of_stateValid {n g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g) {P : ApproxParams}
    (hOK : ParamsStepOK n P) :
    ∀ (m : ℕ) (U : Finset (Fin n)) (G_ext : Finset (Edge n)) (st : ApproxState n g)
      (f h : Finset (Fin n) → Finset (Edge n) → ApproxState n g → ℝ),
      StateValid prog P U G_ext st → st.level + m ≤ P.d →
      (∀ U_f G_f st_f, StateValid prog P U_f G_f st_f → st_f.level = st.level + m →
        f U_f G_f st_f ≤ h U_f G_f st_f) →
      layerExpect (stepApproxState prog P) m P.p P.q U G_ext st f ≤
        layerExpect (stepApproxState prog P) m P.p P.q U G_ext st h := by
  intro m'
  induction m' with
  | zero =>
    intro U G_ext st f h hval _ hfh
    exact hfh U G_ext st hval (by simp)
  | succ m' ih =>
    intro U G_ext st f h hval hm' hfh
    refine bernExpect_le_bernExpect hOK.hq0 hOK.hq1 fun U' hU' =>
      bernExpect_le_bernExpect hOK.hp0 hOK.hp1 fun G_step hGstep => ?_
    exact ih U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st) f h
      (stepApproxState_valid prog hOK hU' hGstep hval (by omega))
      (by simp only [stepApproxState_level]; omega)
      (fun U_f G_f st_f hv hl =>
        hfh U_f G_f st_f hv (by simp only [stepApproxState_level] at hl; omega))

/-- Elementary layer-budget sum bound: `d * (ε / (8 * (d + 1)) / c) ≤ ε / 8` for `c ≥ 1`. -/
private theorem mul_layerBudget_div_le {d : ℕ} {ε c : ℝ} (hε : 0 < ε) (hc : 1 ≤ c) :
    (d : ℝ) * (ε / (8 * ((d + 1 : ℕ) : ℝ)) / c) ≤ ε / 8 := by
  have hd_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  calc (d : ℝ) * (ε / (8 * ((d + 1 : ℕ) : ℝ)) / c)
      ≤ ((d + 1 : ℕ) : ℝ) * (ε / (8 * ((d + 1 : ℕ) : ℝ)) / 1) := by gcongr
    _ = ε / 8 := by field_simp [hd1_pos.ne']

/-- Under `AllAgree`, disagreement between circuit evaluation and the output polarity forces
the output approximator body to evaluate to true. -/
private theorem output_body_eval_of_allAgree_ne_pol {n : ℕ}
    (C : Circuit Unbounded.signature (edgeCount n) 1)
    {G_ext G_in E_X : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ st_d.level)
    (ha : AllAgree C.program G_ext G_in E_X st_d)
    (hne : C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ E_X)) 0 ≠
      (st_d.wireApprox (C.outputs 0)).pol) :
    (st_d.wireApprox (C.outputs 0)).body.eval (G_in ∪ E_X) := by
  have hce : C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ E_X)) 0 =
      (st_d.wireApprox (C.outputs 0)).eval (G_in ∪ E_X) := (ha (C.outputs 0) hout_dep).symm
  rw [hce] at hne
  by_contra hnb
  exact hne (by simp [SignedPairDNF.eval, hnb])

/-- Rewriting the unplanted acceptance probability via `layerExpect`. -/
private theorem rossman_unplanted_eq {n : ℕ} (C : Circuit Unbounded.signature (edgeCount n) 1)
    (P : ApproxParams) (d : ℕ) :
    bernProb (univ : Finset (Edge n)) P.p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) =
      layerExpect (stepApproxState C.program P) d P.p P.q univ ∅ (baseApproxState C.program)
        (fun U_d G_ext _ => bernProb (cliqueEdges U_d) P.p (fun G_in =>
          C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true)) := by
  classical
  have hcl : cliqueEdges (univ : Finset (Fin n)) = univ := by
    ext e
    simp
  have h1 := layerExpect_unplanted (stepApproxState C.program P) d P.p P.q univ ∅
    (baseApproxState C.program)
    (fun G => if C.eval Unbounded.interpretation (toBitString G) 0 = true then (1 : ℝ) else 0)
  simp only [empty_union, hcl] at h1
  simp only [bernProb]
  calc bernExpect (univ : Finset (Edge n)) P.p _
      = bernExpect (univ : Finset (Edge n)) P.p
          (fun G => if C.eval Unbounded.interpretation (toBitString G) 0 = true
            then (1 : ℝ) else 0) :=
        bernExpect_congr fun _ _ => by split_ifs <;> rfl
    _ = layerExpect (stepApproxState C.program P) d P.p P.q univ ∅ (baseApproxState C.program)
          (fun U' G' _ => bernExpect (cliqueEdges U') P.p (fun G_in =>
            if C.eval Unbounded.interpretation (toBitString (G' ∪ G_in)) 0 = true
            then (1 : ℝ) else 0)) := h1.symm
    _ = _ := by
        congr 1
        funext U_d G_ext _
        exact bernExpect_congr fun _ _ => by split_ifs <;> rfl

/-- Rewriting the planted acceptance expectation via `layerExpect`. -/
private theorem rossman_planted_eq {n k d : ℕ} (C : Circuit Unbounded.signature (edgeCount n) 1)
    (P : ApproxParams) (hkn : k ≤ n) (hden_pos : 0 < (P.q ^ k) ^ d * (n.choose k : ℝ)) :
    bernExpect (univ : Finset (Edge n)) P.p (fun G =>
      sliceProb (univ : Finset (Fin n)) k
        (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)) =
      ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ *
        layerExpect (stepApproxState C.program P) d P.p P.q univ ∅ (baseApproxState C.program)
          (fun U_d G_ext _ => bernExpect (cliqueEdges U_d) P.p (fun G_in =>
            ∑ X ∈ U_d.powersetCard k,
              if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 =
                true then (1 : ℝ) else 0)) := by
  classical
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hcl : cliqueEdges (univ : Finset (Fin n)) = univ := by
    ext e
    simp
  have h1 := layerExpect_planted (stepApproxState C.program P) d k P.p P.q univ ∅
    (baseApproxState C.program)
    (fun G X => if C.eval Unbounded.interpretation
      (toBitString (G ∪ cliqueEdges X)) 0 = true then (1 : ℝ) else 0)
  simp only [empty_union, hcl] at h1
  rw [h1, eq_comm, inv_mul_eq_iff_eq_mul₀ hden_pos.ne']
  have hrew : ∀ G : Finset (Edge n), sliceProb (univ : Finset (Fin n)) k
      (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true) =
      (n.choose k : ℝ)⁻¹ * ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
        if C.eval Unbounded.interpretation (toBitString (G ∪ cliqueEdges X)) 0 = true
        then (1 : ℝ) else 0 := by
    intro G
    unfold sliceProb plantClique
    rw [card_univ, Fintype.card_fin, div_eq_inv_mul, card_filter, Nat.cast_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [bernExpect_congr fun G _ => hrew G, bernExpect_mul_const]
  field_simp [hch_pos.ne']

/-- Pointwise triangle inequality comparing the expected count of `b x = true` against a constant
Boolean polarity `pol`. -/
private theorem abs_bernExpect_sum_sub_pol_le {α β : Type*}
    (E : Finset α) (I : Finset β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Finset α → β → Bool) (pol : Bool) :
    |bernExpect E p (fun G => ∑ x ∈ I, if b G x = true then (1 : ℝ) else 0) -
        (I.card : ℝ) * (if pol then 1 else 0)| ≤
      bernExpect E p (fun G => ∑ x ∈ I, if b G x ≠ pol then (1 : ℝ) else 0) := by
  have hconst : (I.card : ℝ) * (if pol then 1 else 0) =
      bernExpect E p (fun _ => ∑ _x ∈ I, if pol then (1 : ℝ) else 0) := by
    rw [bernExpect_const, sum_const, nsmul_eq_mul]
  rw [hconst, abs_le]
  constructor
  · have h := bernExpect_le_bernExpect hp0 hp1 (s := E)
      (f := fun _ => ∑ _x ∈ I, if pol then (1 : ℝ) else 0)
      (g := fun G => (∑ x ∈ I, if b G x = true then (1 : ℝ) else 0) +
        (∑ x ∈ I, if b G x ≠ pol then (1 : ℝ) else 0))
      (fun G _ => by
        rw [← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        cases b G x <;> cases pol <;> simp)
    rw [bernExpect_add] at h
    linarith
  · have h := bernExpect_le_bernExpect hp0 hp1 (s := E)
      (f := fun G => ∑ x ∈ I, if b G x = true then (1 : ℝ) else 0)
      (g := fun G => (∑ _x ∈ I, if pol then (1 : ℝ) else 0) +
        (∑ x ∈ I, if b G x ≠ pol then (1 : ℝ) else 0))
      (fun G _ => by
        rw [← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        cases b G x <;> cases pol <;> simp)
    rw [bernExpect_add] at h
    linarith

/-- Leaf-level unplanted comparison between circuit evaluation and the polarity bit `pol st_d`. -/
private theorem rossman_unplanted_pt_le {n : ℕ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams} {ε : ℝ}
    (hOK : ParamsStepOK n P) (hγ_eps : P.γ ≤ ε / 16) (hε : 0 < ε)
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ P.d)
    {U_d : Finset (Fin n)} {G_ext : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hval : StateValid C.program P U_d G_ext st_d) (hlev : st_d.level = P.d) :
    let pol := (st_d.wireApprox (C.outputs 0)).pol
    |bernProb (cliqueEdges U_d) P.p (fun G_in =>
        C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true) -
      (if pol then 1 else 0)| ≤
      bernProb (cliqueEdges U_d) P.p (fun G_in => BadUnplanted C.program G_ext G_in st_d) +
        ε / 16 := by
  classical
  intro pol
  have htri : |bernProb (cliqueEdges U_d) P.p (fun G_in =>
        C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true) -
      (if pol then 1 else 0)| ≤
      bernProb (cliqueEdges U_d) P.p (fun G_in =>
        C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol) := by
    have h := abs_bernExpect_sum_sub_pol_le (cliqueEdges U_d) ({()} : Finset Unit)
      hOK.hp0 hOK.hp1
      (fun G_in _ => C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0) pol
    simp only [sum_singleton, card_singleton, Nat.cast_one, one_mul] at h
    have hb : ∀ (Q : Finset (Edge n) → Prop) [DecidablePred Q],
        bernExpect (cliqueEdges U_d) P.p (fun G => if Q G then (1 : ℝ) else 0) =
          bernProb (cliqueEdges U_d) P.p Q := fun _ _ =>
      bernExpect_congr fun _ _ => by split_ifs <;> rfl
    rwa [hb, hb] at h
  refine htri.trans ?_
  by_cases hgood : st_d.allGood = true
  · set F := st_d.wireApprox (C.outputs 0)
    have hwf := hval.wellFormed hgood (C.outputs 0) (hlev.symm ▸ hout_dep)
    have hcov : ∀ G_in ⊆ cliqueEdges U_d,
        C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol →
        BadUnplanted C.program G_ext G_in st_d ∨ F.body.dom.eval G_in := by
      intro G_in _ hne
      by_cases ha : AllAgree C.program G_ext G_in ∅ st_d
      · right
        have hbody := output_body_eval_of_allAgree_ne_pol C (hlev.symm ▸ hout_dep) ha
          (by simpa only [union_empty] using hne)
        simp only [union_empty] at hbody
        obtain ⟨A, hA, hAG, _⟩ := hbody
        exact ⟨A, hA, hAG⟩
      · exact Or.inl (Or.inr ha)
    have h1 := bernProb_mono hOK.hp0 hOK.hp1 hcov
    have h2 := bernProb_or_le (cliqueEdges U_d) hOK.hp0 hOK.hp1
      (fun G_in => BadUnplanted C.program G_ext G_in st_d) (fun G_in => F.body.dom.eval G_in)
    have h3 := (bernProb_posDNF_eval_le hOK.hp0 hOK.hp1 fun A hA => (hwf.1 A hA).2.2).trans
      ((weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1).trans hγ_eps)
    linarith only [h1, h2, h3]
  · have hgoodf : st_d.allGood = false := Bool.eq_false_iff.mpr hgood
    have h1 : bernProb (cliqueEdges U_d) P.p
        (fun G_in => BadUnplanted C.program G_ext G_in st_d) = 1 :=
      (bernProb_congr fun _ _ => by simp [BadUnplanted, hgoodf]).trans (bernProb_true _ _)
    rw [h1]
    linarith only [hε, bernProb_le_one (cliqueEdges U_d) hOK.hp0 hOK.hp1
      (fun G_in => C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol)]

/-- Unplanted vs. polarity-midpoint bound: `|Unplanted - Mid₁| ≤ ε / 4`. -/
private theorem rossman_unplanted_diff_le {n d : ℕ} {ε : ℝ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams}
    (hPd : P.d = d) (hε : 0 < ε)
    (hB : ParamsLayerBudget n (C.program.cost Unbounded.andOrCost) P (ε / (8 * ((d + 1 : ℕ) : ℝ))))
    (hγ_eps : P.γ ≤ ε / 16)
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ d) :
    let step := stepApproxState C.program P
    let a₀ := baseApproxState C.program
    let pol : ApproxState n C.size → Bool := fun st => (st.wireApprox (C.outputs 0)).pol
    |bernProb (univ : Finset (Edge n)) P.p
        (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) -
      layerExpect step d P.p P.q univ ∅ a₀ (fun _ _ st_d => if pol st_d then 1 else 0)| ≤
        ε / 4 := by
  classical
  intro step a₀ pol
  have hbase_val := baseApproxState_valid C.program hB.toParamsStepOK
  rw [rossman_unplanted_eq C P d]
  refine (layerExpect_abs_sub_le step d hB.hp0 hB.hp1 hB.hq0 hB.hq1 univ ∅ a₀ _ _).trans ?_
  have hle := layerExpect_le_of_stateValid C.program hB.toParamsStepOK d univ ∅ a₀ _ _
    hbase_val (by simp [a₀, hPd]) (fun U_d G_ext st_d hv hl =>
      rossman_unplanted_pt_le C hB.toParamsStepOK hγ_eps hε (hPd ▸ hout_dep) hv
        (by simpa [a₀, hPd] using hl))
  rw [layerExpect_add, layerExpect_const] at hle
  have hms := multiStep_unplanted_le C.program hB d hbase_val (by simp [hPd])
  have hbase0 : bernProb (cliqueEdges (univ : Finset (Fin n))) P.p
      (fun G_in => BadUnplanted C.program ∅ G_in a₀) = 0 :=
    (bernProb_congr fun G_in _ => iff_false_intro fun h =>
      h.elim (by simp [a₀]) (fun ha => ha (baseApproxState_allAgree C.program G_in ∅))).trans
      (bernProb_false _ _)
  rw [hbase0, zero_add] at hms
  have hd_le := mul_layerBudget_div_le (d := d) hε (show (1 : ℝ) ≤ 3 by norm_num)
  linarith

open scoped Classical in
/-- Pointwise covering inequality for `rossman_final_F_planted_le`: on good `(G_in, X)`, every
planted witness of `F.body` either witnesses `F.body.dom` on `G_in` alone or has a nonempty
small/singleton intersection with `cliqueEdges X`. -/
private theorem rossman_final_F_cov {n k : ℕ}
    (C : Circuit Unbounded.signature (edgeCount n) 1)
    {U_d : Finset (Fin n)} {G_ext : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hkUd : k ≤ U_d.card)
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ st_d.level)
    (G_in : Finset (Edge n)) :
    let F := st_d.wireApprox (C.outputs 0)
    let cond : Finset (Edge n) → Finset (Edge n) → Prop := fun A B =>
      B.Nonempty ∧ (RossmanClique.Small k B ∨ ∃ e : Edge n, A = {e})
    ∑ X ∈ U_d.powersetCard k,
      (if ¬BadPlanted C.program k G_ext G_in X st_d ∧ F.body.eval (G_in ∪ cliqueEdges X)
        then (1 : ℝ) else 0) ≤
      (U_d.card.choose k : ℝ) * (if F.body.dom.eval G_in then (1 : ℝ) else 0) +
      (U_d.card.choose k : ℝ) * ∑ A ∈ F.body.dom,
        sliceProb U_d k (fun X => A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)) := by
  classical
  intro F cond
  have hch_ne : (U_d.card.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkUd).ne'
  have hsum_eq : (U_d.card.choose k : ℝ) * ∑ A ∈ F.body.dom,
      sliceProb U_d k (fun X => A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)) =
      ∑ X ∈ U_d.powersetCard k, ∑ A ∈ F.body.dom,
        if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X) then (1 : ℝ) else 0 := by
    rw [mul_sum]
    calc ∑ A ∈ F.body.dom, (U_d.card.choose k : ℝ) * sliceProb U_d k
          (fun X => A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X))
        = ∑ A ∈ F.body.dom, ∑ X ∈ U_d.powersetCard k,
            if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X) then (1 : ℝ) else 0 := by
            refine sum_congr rfl fun A _ => ?_
            unfold sliceProb
            rw [mul_div_cancel₀ _ hch_ne, card_filter, Nat.cast_sum]
            exact sum_congr rfl fun _ _ => by split_ifs <;> simp
      _ = _ := sum_comm
  rw [hsum_eq,
    show (U_d.card.choose k : ℝ) * (if F.body.dom.eval G_in then (1 : ℝ) else 0) =
      ∑ _X ∈ U_d.powersetCard k, if F.body.dom.eval G_in then (1 : ℝ) else 0 by
      rw [sum_const, card_powersetCard, nsmul_eq_mul], ← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  have hnn : 0 ≤ ∑ A ∈ F.body.dom,
      if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X) then (1 : ℝ) else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  split_ifs with h1 h2
  · linarith
  · rw [zero_add]
    obtain ⟨A, hA, hAG, _⟩ := h1.2
    have hne : (A ∩ cliqueEdges X).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hAG' : A ⊆ G_in := fun e he => by
        rcases mem_union.mp (hAG he) with hG | hE
        · exact hG
        · exact absurd (mem_inter.mpr ⟨he, hE⟩) (by rw [hemp]; exact notMem_empty e)
      exact h2 ⟨A, hA, hAG'⟩
    have hsm_all : AllSmall C.program k G_in (cliqueEdges X) st_d := by
      by_contra hc
      exact h1.1 (Or.inr (Or.inr hc))
    have hcondA : cond A (A ∩ cliqueEdges X) := by
      refine ⟨hne, ?_⟩
      rcases hsm_all.childSmallOrLit (C.outputs 0) hout_dep with hsmF | hlit
      · exact Or.inl (hsmF.1 A hA hAG)
      · exact Or.inr (hlit A hA).1
    have hle := single_le_sum (f := fun A =>
      if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X) then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) hA
    simpa [hAG, hcondA] using hle
  · linarith
  · linarith

open scoped Classical in
/-- Expected planted-clique count where the final output body `F.body` evaluates to true on a good
pair `(G_in, X)`. -/
private theorem rossman_final_F_planted_le {n k d : ℕ} {ε : ℝ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams}
    (hn1 : 1 ≤ n) (hk : 3 ≤ k) (hPk : P.k = k) (hPd : P.d = d)
    (hPp : P.p = (n : ℝ) ^ (-cliqueAlpha k))
    (hB : ParamsLayerBudget n (C.program.cost Unbounded.andOrCost) P (ε / (8 * ((d + 1 : ℕ) : ℝ))))
    (hγ_eps : P.γ ≤ ε / 16)
    (hfin_plant : (2 : ℝ) ^ widthAt P.s d * (2 * (k : ℝ)) ^ k *
      (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * P.βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16)
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ d)
    {U_d : Finset (Fin n)} {G_ext : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hval : StateValid C.program P U_d G_ext st_d) (hlev : st_d.level = d)
    (hgood : st_d.allGood = true) :
    let F := st_d.wireApprox (C.outputs 0)
    bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
      if ¬BadPlanted C.program k G_ext G_in X st_d ∧ F.body.eval (G_in ∪ cliqueEdges X)
      then (1 : ℝ) else 0) ≤ (ε / 8) * (U_d.card.choose k : ℝ) := by
  classical
  intro F
  have hwf := hval.wellFormed hgood (C.outputs 0) (hlev.symm ▸ hout_dep)
  have hkUd : k ≤ U_d.card := hPk ▸ hval.k_le_card hgood
  have hUd_sz : sizeThresh n P.βStep d ≤ (U_d.card : ℝ) := hlev ▸ hval.size_ge hgood
  have hUd_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ((d + 1 : ℕ) : ℝ) * P.βStep) ≤ (U_d.card : ℝ) :=
    (half_rpow_le_sizeThresh hn1 hB.hβ0 le_rfl (hPd ▸ hB.hsize_beta)).trans hUd_sz
  let cond : Finset (Edge n) → Finset (Edge n) → Prop := fun A B =>
    B.Nonempty ∧ (RossmanClique.Small k B ∨ ∃ e : Edge n, A = {e})
  have hpot1 : ∀ A ∈ F.body.dom, ∀ B ⊆ A, (verts B).card ≤ k → cond A B →
      (1 : ℝ) ≤ potential k B := by
    intro A _ B hBA _ ⟨hBne, hsm⟩
    rcases hsm with hsmB | ⟨e, rfl⟩
    · exact potential_ge_one_of_nonempty_small hk hBne hsmB
    · have hBeq : B = {e} := eq_of_subset_of_card_le hBA
        (by rw [card_singleton]; exact card_pos.mpr hBne)
      rw [hBeq]
      by_cases hse : RossmanClique.Small k ({e} : Finset (Edge n))
      · exact potential_ge_one_of_nonempty_small hk (singleton_nonempty e) hse
      · have hge := potential_singleton_ge_of_not_small hk e hse
        cast_linarith [hge]
  refine (bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_in _ =>
    rossman_final_F_cov C hkUd (hlev.symm ▸ hout_dep) G_in).trans ?_
  rw [bernExpect_add, bernExpect_mul_const, bernExpect_mul_const, bernExpect_sum]
  have hT1 : bernExpect (cliqueEdges U_d) P.p
      (fun G_in => if F.body.dom.eval G_in then (1 : ℝ) else 0) ≤ ε / 16 :=
    (show _ = bernProb (cliqueEdges U_d) P.p (fun G_in => F.body.dom.eval G_in) from
      bernExpect_congr fun _ _ => by split_ifs <;> rfl).trans_le
      ((bernProb_posDNF_eval_le hB.hp0 hB.hp1 fun A hA => (hwf.1 A hA).2.2).trans
        ((weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1).trans hγ_eps))
  have hT2 : ∑ A ∈ F.body.dom, bernExpect (cliqueEdges U_d) P.p (fun G_in =>
      sliceProb U_d k fun X => A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)) ≤ ε / 16 := by
    calc _ ≤ ∑ A ∈ F.body.dom, (2 : ℝ) ^ widthAt P.s d * (2 * (k : ℝ)) ^ k *
            (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * P.βStep) * (k : ℝ) - 1) * P.p ^ A.card := by
          refine sum_le_sum fun A hA => ?_
          have h1 := prob_subset_plant_le_of_potential (V := U_d) (U := U_d) (k := k)
            (β := ((d + 1 : ℕ) : ℝ) * P.βStep) (Φ₀ := 1) hn1 (by omega)
            (mul_nonneg (Nat.cast_nonneg _) hB.hβ0) hkUd hUd_ge (hwf.1 A hA).2.2
            (cond A) (hpot1 A hA)
          rw [← hPp] at h1
          refine h1.trans ?_
          have h2p : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ widthAt P.s d :=
            pow_le_pow_right₀ (by norm_num) (hlev ▸ (hwf.1 A hA).2.1)
          have hp0 : 0 ≤ P.p := hB.hp0
          gcongr
      _ = (2 : ℝ) ^ widthAt P.s d * (2 * (k : ℝ)) ^ k *
            (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * P.βStep) * (k : ℝ) - 1) *
            weightSum P.p F.body.dom := by rw [← mul_sum, weightSum]
      _ ≤ (2 : ℝ) ^ widthAt P.s d * (2 * (k : ℝ)) ^ k *
            (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * P.βStep) * (k : ℝ) - 1) * P.γ :=
          mul_le_mul_of_nonneg_left
            (weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1) (by positivity)
      _ ≤ ε / 16 := hfin_plant
  nlinarith [Nat.cast_nonneg (α := ℝ) (U_d.card.choose k)]

open scoped Classical in
/-- Leaf-level planted comparison between circuit evaluation and the polarity bit `pol st_d`. -/
private theorem rossman_planted_pt_le {n k d : ℕ} {ε : ℝ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams}
    (hn1 : 1 ≤ n) (hk : 3 ≤ k) (hε : 0 < ε) (hPk : P.k = k) (hPd : P.d = d)
    (hPp : P.p = (n : ℝ) ^ (-cliqueAlpha k))
    (hB : ParamsLayerBudget n (C.program.cost Unbounded.andOrCost) P (ε / (8 * ((d + 1 : ℕ) : ℝ))))
    (hγ_eps : P.γ ≤ ε / 16)
    (hfin_plant : (2 : ℝ) ^ widthAt P.s d * (2 * (k : ℝ)) ^ k *
      (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * P.βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16)
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ d)
    {U_d : Finset (Fin n)} {G_ext : Finset (Edge n)} {st_d : ApproxState n C.size}
    (hval : StateValid C.program P U_d G_ext st_d) (hlev : st_d.level = d) :
    let pol := (st_d.wireApprox (C.outputs 0)).pol
    |bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
        if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 = true
        then (1 : ℝ) else 0) -
      (U_d.card.choose k : ℝ) * (if pol then 1 else 0)| ≤
      bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
        if BadPlanted C.program k G_ext G_in X st_d then (1 : ℝ) else 0) +
      (ε / 8) * (U_d.card.choose k : ℝ) := by
  classical
  intro pol
  have htri := abs_bernExpect_sum_sub_pol_le (cliqueEdges U_d) (U_d.powersetCard k)
    hB.hp0 hB.hp1
    (fun G_in X => C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0)
    pol
  rw [card_powersetCard] at htri
  refine htri.trans ?_
  by_cases hgood : st_d.allGood = true
  · set F := st_d.wireApprox (C.outputs 0)
    have hF_bound := rossman_final_F_planted_le C hn1 hk hPk hPd hPp hB hγ_eps hfin_plant
      hout_dep hval hlev hgood
    have hpt_split : bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
        if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠
          pol then (1 : ℝ) else 0) ≤
        bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
          if BadPlanted C.program k G_ext G_in X st_d then (1 : ℝ) else 0) +
        bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
          if ¬BadPlanted C.program k G_ext G_in X st_d ∧ F.body.eval (G_in ∪ cliqueEdges X)
          then (1 : ℝ) else 0) := by
      rw [← bernExpect_add]
      refine bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_in _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun X _ => ?_
      by_cases h1 : C.eval Unbounded.interpretation
          (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠ pol
      · by_cases h2 : BadPlanted C.program k G_ext G_in X st_d
        · simp only [h2, not_true_eq_false, false_and, ↓reduceIte, add_zero]
          split_ifs
          norm_num
        · have ha : AllAgree C.program G_ext G_in (cliqueEdges X) st_d := by
            by_contra hc; exact h2 (Or.inr (Or.inl hc))
          have hbody : F.body.eval (G_in ∪ cliqueEdges X) :=
            output_body_eval_of_allAgree_ne_pol C (hlev.symm ▸ hout_dep) ha h1
          simp only [h2, not_false_eq_true, hbody, and_self, ↓reduceIte, zero_add]
          split_ifs
          norm_num
      · simp only [h1, ↓reduceIte]
        split_ifs <;> norm_num
    linarith
  · have hgoodf : st_d.allGood = false := Bool.eq_false_iff.mpr hgood
    have h1 : bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
        if BadPlanted C.program k G_ext G_in X st_d then (1 : ℝ) else 0) =
        (U_d.card.choose k : ℝ) := by
      rw [bernExpect_congr (g := fun _ => (U_d.card.choose k : ℝ)) fun _ _ => by
        simp [BadPlanted, hgoodf], bernExpect_const]
    have h2 : bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
        if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠
          pol then (1 : ℝ) else 0) ≤ (U_d.card.choose k : ℝ) := by
      calc _ ≤ bernExpect (cliqueEdges U_d) P.p (fun _ => (U_d.card.choose k : ℝ)) :=
            bernExpect_le_bernExpect hB.hp0 hB.hp1 fun _ _ => by
              calc _ ≤ ∑ _X ∈ U_d.powersetCard k, (1 : ℝ) :=
                      sum_le_sum fun _ _ => by split_ifs <;> norm_num
                _ = (U_d.card.choose k : ℝ) := by
                      rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
        _ = (U_d.card.choose k : ℝ) := bernExpect_const _ _ _
    rw [h1]
    nlinarith [Nat.cast_nonneg (α := ℝ) (U_d.card.choose k)]

open scoped Classical in
/-- Planted vs. weighted polarity-midpoint bound: `|Planted - Mid₂| ≤ ε / 4`. -/
private theorem rossman_planted_diff_le {n k d : ℕ} {ε : ℝ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams}
    (hn1 : 1 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) (hε : 0 < ε)
    (hPk : P.k = k) (hPd : P.d = d) (hPp : P.p = (n : ℝ) ^ (-cliqueAlpha k))
    (hden_pos : 0 < (P.q ^ k) ^ d * (n.choose k : ℝ))
    (hB : ParamsLayerBudget n (C.program.cost Unbounded.andOrCost) P (ε / (8 * ((d + 1 : ℕ) : ℝ))))
    (hγ_eps : P.γ ≤ ε / 16)
    (hfin_plant : (2 : ℝ) ^ widthAt P.s d * (2 * (k : ℝ)) ^ k *
      (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * P.βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16)
    (hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ d) :
    let step := stepApproxState C.program P
    let a₀ := baseApproxState C.program
    let pol : ApproxState n C.size → Bool := fun st => (st.wireApprox (C.outputs 0)).pol
    |bernExpect (univ : Finset (Edge n)) P.p (fun G => sliceProb (univ : Finset (Fin n)) k
        (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)) -
      ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ *
        layerExpect step d P.p P.q univ ∅ a₀ (fun U_d _ st_d =>
          (U_d.card.choose k : ℝ) * if pol st_d then 1 else 0)| ≤ ε / 4 := by
  classical
  intro step a₀ pol
  set δ_layer : ℝ := ε / (8 * ((d + 1 : ℕ) : ℝ))
  have hbase_val := baseApproxState_valid C.program hB.toParamsStepOK
  rw [rossman_planted_eq C P hkn hden_pos, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
  refine (mul_le_mul_of_nonneg_left
    (layerExpect_abs_sub_le step d hB.hp0 hB.hp1 hB.hq0 hB.hq1 univ ∅ a₀ _ _)
    (inv_pos.mpr hden_pos).le).trans ?_
  have hle := layerExpect_le_of_stateValid C.program hB.toParamsStepOK d univ ∅ a₀ _ _
    hbase_val (by simp [a₀, hPd]) (fun U_d G_ext st_d hv hl =>
      rossman_planted_pt_le C hn1 hk hε hPk hPd hPp hB hγ_eps hfin_plant hout_dep hv
        (by simpa [a₀] using hl))
  rw [layerExpect_add, layerExpect_mul_const, layerExpect_vertexOnly] at hle
  have hch_exp : bernExpect (univ : Finset (Fin n)) (P.q ^ d)
      (fun U_d => (U_d.card.choose k : ℝ)) = (P.q ^ k) ^ d * (n.choose k : ℝ) := by
    rw [bernExpect_choose, card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm d k]
  rw [hch_exp] at hle
  have hms := multiStep_planted_le C.program hB d hbase_val (by simp [hPd])
  rw [hPk] at hms
  have hbase0 : bernExpect (cliqueEdges (univ : Finset (Fin n))) P.p (fun G_in =>
      ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
        if BadPlanted C.program k ∅ G_in X a₀ then (1 : ℝ) else 0) = 0 := by
    rw [bernExpect_congr (g := fun _ => 0) fun G_in _ => by
      refine sum_eq_zero fun X _ => ?_
      rw [ite_eq_right_iff]
      rintro (h | h | h)
      · simp [a₀] at h
      · exact absurd (baseApproxState_allAgree C.program G_in (cliqueEdges X)) h
      · exact absurd (baseApproxState_allSmall C.program k G_in (cliqueEdges X)) h,
      bernExpect_const]
  rw [hbase0, mul_zero, zero_add, card_univ, Fintype.card_fin, hPd] at hms
  have hcomb : (d : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) +
      (δ_layer / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ))) ≤
      (ε / 8) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by
    have hsum : (d : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) +
        (δ_layer / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ))) =
        ((d : ℝ) * (δ_layer / 2)) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_right
      (mul_layerBudget_div_le (d := d) hε (show (1 : ℝ) ≤ 2 by norm_num)) hden_pos.le
  have htot : layerExpect step d P.p P.q univ ∅ a₀ (fun U_d G_ext st_d =>
      |bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
          if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 = true
          then (1 : ℝ) else 0) -
        (U_d.card.choose k : ℝ) * (if pol st_d then 1 else 0)|) ≤
      (ε / 4) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by
    dsimp only [step, a₀, pol]
    linarith
  calc ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ * _
      ≤ ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ * ((ε / 4) * ((P.q ^ k) ^ d * (n.choose k : ℝ))) :=
        mul_le_mul_of_nonneg_left htot (inv_pos.mpr hden_pos).le
    _ = ε / 4 := by
        rw [← mul_assoc, mul_comm _ (ε / 4), mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one]

/-- Midpoint comparison `|Mid₁ - Mid₂| ≤ ε / 4` via `layerExpect_vertexOnly` and
`weight_concentrates`. -/
private theorem rossman_mid_diff_le {n k d : ℕ} {ε : ℝ}
    (C : Circuit Unbounded.signature (edgeCount n) 1) {P : ApproxParams}
    (hOK : ParamsStepOK n P)
    (hWeight : bernExpect (univ : Finset (Fin n)) (P.q ^ d) (fun U_d =>
      |1 - (U_d.card.choose k : ℝ) / ((n.choose k : ℝ) * (P.q ^ d) ^ k)|) ≤ ε / 4) :
    let step := stepApproxState C.program P
    let a₀ := baseApproxState C.program
    let pol : ApproxState n C.size → Bool := fun st => (st.wireApprox (C.outputs 0)).pol
    |layerExpect step d P.p P.q univ ∅ a₀ (fun _ _ st_d => if pol st_d then 1 else 0) -
      ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ *
        layerExpect step d P.p P.q univ ∅ a₀ (fun U_d _ st_d =>
          (U_d.card.choose k : ℝ) * if pol st_d then 1 else 0)| ≤ ε / 4 := by
  intro step a₀ pol
  rw [← layerExpect_mul_const]
  refine (layerExpect_abs_sub_le step d hOK.hp0 hOK.hp1 hOK.hq0 hOK.hq1 univ ∅ a₀ _ _).trans ?_
  have hle : layerExpect step d P.p P.q univ ∅ a₀ (fun U_d _ st_d =>
      |(if pol st_d then (1 : ℝ) else 0) -
        ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ *
          ((U_d.card.choose k : ℝ) * if pol st_d then 1 else 0)|) ≤
      layerExpect step d P.p P.q univ ∅ a₀ (fun U_d _ _ =>
        |1 - (U_d.card.choose k : ℝ) / ((n.choose k : ℝ) * (P.q ^ d) ^ k)|) := by
    refine layerExpect_le step d hOK.hp0 hOK.hp1 hOK.hq0 hOK.hq1 fun U_d _ st_d => ?_
    have hpow_comm : (P.q ^ k) ^ d = (P.q ^ d) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    cases pol st_d
    · simp
    · simp only [↓reduceIte, mul_one, hpow_comm]
      rw [show ((P.q ^ d) ^ k * (n.choose k : ℝ))⁻¹ * (U_d.card.choose k : ℝ) =
        (U_d.card.choose k : ℝ) / ((n.choose k : ℝ) * (P.q ^ d) ^ k) by ring]
  refine hle.trans ?_
  rw [layerExpect_vertexOnly]
  exact hWeight

/-- A fixed-density marginal bound for the clique lower bound, after
[Rossman2008, Theorem 1.1, p. 722]. For fixed clique size `k ≥ 3`, depth `d`, exponent slack
`η > 0`, and accuracy `ε > 0`, at every sufficiently large `n`, an `Unbounded.signature` circuit
of AND/OR depth at most `d` and AND/OR gate count (`C.program.cost Unbounded.andOrCost`, with
`.not` gates free) at most `n ^ ((k + 1) / 4 - η)` has acceptance probabilities within `ε` under
`G(n, n ^ (-2 / (k - 1)))` and its uniformly planted `k`-clique distribution.
The source varies the edge-density exponent and bounds disagreement under a common draw of the
graph and planted vertices. -/
theorem rossman_avg_distinguish_le {k d : ℕ} {η ε : ℝ}
    (hk : 3 ≤ k) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
        C.depthWith Unbounded.andOrCost ≤ d →
        (C.program.cost Unbounded.andOrCost : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
        |bernProb (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha k))
            (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) -
          bernExpect (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha k))
            (fun G => sliceProb (univ : Finset (Fin n)) k
              (fun X => C.eval Unbounded.interpretation
                (toBitString (plantClique G X)) 0 = true))| ≤ ε := by
  classical
  obtain ⟨s, m, βStep, ε_γ, ε_sh, δ, N₁, hβ_pos, hβ_le, hParams⟩ :=
    exists_paramsLayerBudget (d := d) hk hη hε
  have hβtot0 : 0 ≤ (d : ℝ) * βStep := mul_nonneg (Nat.cast_nonneg d) hβ_pos.le
  have hβtot1 : (d : ℝ) * βStep < 1 := by
    cast_nlinarith [Nat.le_succ d, hβ_pos, hβ_le]
  obtain ⟨N₂, hWeight⟩ := weight_concentrates (k := k) (β_tot := (d : ℝ) * βStep) (ε := ε)
    (by omega) hβtot0 hβtot1 hε
  rw [Filter.eventually_atTop]
  refine ⟨max (max N₁ N₂) (max k 1), fun n hn C hCd hCs => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
  obtain ⟨hB, hγ_eps, hfin_plant⟩ :=
    hParams n (by omega) (C.program.cost Unbounded.andOrCost) hCs
  have hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ d := by
    rw [Circuit.depthWith_le_iff] at hCd
    exact hCd 0
  have hQ_eq : P.q ^ d = (n : ℝ) ^ (-((d : ℝ) * βStep)) := by real_log [P, mkApproxParams]
  have hQ_pos : 0 < P.q ^ d := hQ_eq.symm ▸ Real.rpow_pos_of_pos hn_pos _
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hden_pos : 0 < (P.q ^ k) ^ d * (n.choose k : ℝ) := by
    rw [show (P.q ^ k) ^ d = (P.q ^ d) ^ k by rw [← pow_mul, ← pow_mul, mul_comm]]
    exact mul_pos (pow_pos hQ_pos k) hch_pos
  have hDiff1 := rossman_unplanted_diff_le (P := P) (d := d) C rfl hε hB hγ_eps hout_dep
  have hDiff2 := rossman_planted_diff_le (P := P) (k := k) (d := d) C hn1 hk hkn hε rfl rfl rfl
    hden_pos hB hγ_eps hfin_plant hout_dep
  have hDiff3 := rossman_mid_diff_le (P := P) (k := k) (d := d) C hB.toParamsStepOK
    (hQ_eq.symm ▸ hWeight n (by omega))
  dsimp only at hDiff1 hDiff2 hDiff3
  have h1 := abs_le.mp hDiff1
  have h2 := abs_le.mp hDiff2
  have h3 := abs_le.mp hDiff3
  change |bernProb (univ : Finset (Edge n)) P.p _ - bernExpect (univ : Finset (Edge n)) P.p _| ≤ ε
  rw [abs_le]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hε]

/-- Strengthening of [Rossman2008, Theorem 1.2, p. 722] for fixed `k ≥ 3`. For each depth bound `d`
and `η > 0`, at every sufficiently large `n`, an `Unbounded.signature` circuit computing
`Cslib.Circuits.clique n k` at AND/OR depth at most `d` has AND/OR gate count
(`C.program.cost Unbounded.andOrCost`, with `.not` gates free) above `n ^ ((k + 1) / 4 - η)`.
Taking `η < 1 / 4` gives the source's `ω(n ^ (k / 4))` lower bound at bounded depth, strictly
strengthening the all-gate size bound since `C.program.cost Unbounded.andOrCost ≤ C.size`.
The `k = 2` case has the one-gate counterexample `clique_two_depth_one_size_one` in this model. -/
theorem clique_size_lower_bound {k d : ℕ} {η : ℝ} (hk : 3 ≤ k) (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
        C.Computes Unbounded.interpretation (single (clique n k)) →
        C.depthWith Unbounded.andOrCost ≤ d →
        (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) < (C.program.cost Unbounded.andOrCost : ℝ) := by
  have havg := rossman_avg_distinguish_le (k := k) (d := d) (η := η) (ε := 1 / 2) hk hη
    (by norm_num)
  rw [Filter.eventually_atTop] at havg ⊢
  obtain ⟨N, hN⟩ := havg
  refine ⟨max N (max k 1), fun n hn C hComp hCd => ?_⟩
  by_contra! hle
  have hdist := hN n (by omega) C hCd hle
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  set p : ℝ := (n : ℝ) ^ (-cliqueAlpha k)
  have hUnp : bernProb (univ : Finset (Edge n)) p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) ≤ 1 / 6 := by
    have hcongr : bernProb (univ : Finset (Edge n)) p
        (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) =
        bernProb (univ : Finset (Edge n)) p (fun G => clique n k (toBitString G) = true) := by
      unfold bernProb
      exact bernExpect_congr fun G _ => by
        dsimp only
        simp only [congrFun (hComp (toBitString G)) 0, single_apply]
        split_ifs <;> rfl
    rw [hcongr]
    refine (fullBernProb_clique_le (by omega) hn1).trans ?_
    have hfac : (6 : ℝ) ≤ (k.factorial : ℝ) := by
      have : 6 ≤ k.factorial := by
        calc 6 = Nat.factorial 3 := by decide
          _ ≤ k.factorial := Nat.factorial_le hk
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) hfac
  have hPl : bernExpect (univ : Finset (Edge n)) p (fun G => sliceProb (univ : Finset (Fin n)) k
      (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)) = 1 := by
    have hinner : ∀ G : Finset (Edge n), sliceProb (univ : Finset (Fin n)) k (fun X =>
        C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true) = 1 := by
      intro G
      unfold sliceProb
      have hflt : ((univ : Finset (Fin n)).powersetCard k).filter (fun X =>
          C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true) =
          (univ : Finset (Fin n)).powersetCard k := by
        rw [filter_eq_self]
        intro X hX
        rw [congrFun (hComp (toBitString (plantClique G X))) 0, single_apply]
        exact clique_toBitString_plantClique G (mem_powersetCard.mp hX).2
      rw [hflt, card_powersetCard, card_univ, Fintype.card_fin]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')
    rw [bernExpect_congr fun G _ => hinner G, bernExpect_const]
  rw [hPl] at hdist
  have hlow : 5 / 6 ≤ |bernProb (univ : Finset (Edge n)) p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) - 1| := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  linarith

/-! ### Section 5: Sharp `k = 2` boundary witness (1-gate depth-1 circuit) -/

/-- Concrete 1-gate, AND/OR-depth-1 `Unbounded.signature` circuit computing `2`-clique on `n`
vertices (a single unbounded disjunction over all `edgeCount n` input edges). -/
@[expose] def cliqueTwoCircuit (n : ℕ) : Circuit Unbounded.signature (edgeCount n) 1 where
  size := 1
  program := Program.empty.gate ⟨.or (edgeCount n), fun j => .input j⟩
  outputs := fun _ => .gate 0

/-- `cliqueTwoCircuit n` has size `1`, AND/OR depth `1`, and computes `clique n 2` for every `n`,
witnessing that the `k ≥ 3` hypothesis of `clique_size_lower_bound` is sharp. -/
theorem clique_two_depth_one_size_one (n : ℕ) :
    (cliqueTwoCircuit n).size = 1 ∧
      (cliqueTwoCircuit n).depthWith Unbounded.andOrCost = 1 ∧
      (cliqueTwoCircuit n).Computes Unbounded.interpretation (single (clique n 2)) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [Circuit.depthWith_eq_sup, Finset.univ_unique, Finset.sup_singleton]
    change ((Program.empty (σ := Unbounded.signature)).gate
      ⟨.or (edgeCount n), fun j => .input j⟩).depthsWith
      Unbounded.andOrCost (Fin.last 0) = 1
    rw [Program.depthsWith_gate_last, Line.depthWith_eq_cost _ _ fun _ => rfl]
    rfl
  · intro x
    funext i
    rw [Fin.eq_zero i, single_apply]
    change ((Program.empty (σ := Unbounded.signature)).gate
      ⟨.or (edgeCount n), fun j => .input j⟩).eval
      Unbounded.interpretation x (Fin.last 0) = clique n 2 x
    rw [Program.eval_gate_last]
    change decide (∃ j : Fin (edgeCount n), x j = true) = clique n 2 x
    rw [Bool.eq_iff_iff, decide_eq_true_iff, clique, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      set e := (edgeEquiv n).symm j
      refine ⟨e.val.toFinset, card_toFinset_edge e, fun e' he' => ?_⟩
      have heq : e' = e := toFinset_edge_injective
        (eq_of_subset_of_card_le he' (by rw [card_toFinset_edge, card_toFinset_edge]))
      rw [heq]; simpa [e] using hj
    · rintro ⟨s, hs, hcont⟩
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hs
      refine ⟨edgeEquiv n (edge huv), hcont (edge huv) (by simp)⟩

-- Non-vacuous `d = 1` instantiation of `ParamsLayerBudget` via `exists_paramsLayerBudget`,
-- exercising `multiStep_unplanted_le` and `multiStep_planted_le` on `(cliqueTwoCircuit n).program`
-- with `δ_layer = 1 / 16`.
open scoped Classical in
example :
    ∃ (N : ℕ) (δ_layer : ℝ), 1 ≤ N ∧ 0 < δ_layer ∧ δ_layer < 1 ∧
      ∀ n : ℕ, N ≤ n → ∃ P : ApproxParams, P.k = 3 ∧ P.d = 1 ∧
        ParamsLayerBudget n 1 P δ_layer ∧
          let prog := (cliqueTwoCircuit n).program
          let st₀ := baseApproxState prog
          layerExpect (stepApproxState prog P) 1 P.p P.q univ ∅ st₀
              (fun U_f G_f st_f => bernProb (cliqueEdges U_f) P.p
                (fun G_in => BadUnplanted prog G_f G_in st_f)) ≤
            bernProb (cliqueEdges (univ : Finset (Fin n))) P.p
              (fun G_in => BadUnplanted prog ∅ G_in st₀) + δ_layer / 3 ∧
          layerExpect (stepApproxState prog P) 1 P.p P.q univ ∅ st₀
              (fun U_f G_f st_f => bernExpect (cliqueEdges U_f) P.p (fun G_in =>
                ∑ X ∈ U_f.powersetCard P.k,
                  if BadPlanted prog P.k G_f G_in X st_f then (1 : ℝ) else 0)) ≤
            P.q ^ P.k * bernExpect (cliqueEdges (univ : Finset (Fin n))) P.p (fun G_in =>
                ∑ X ∈ (univ : Finset (Fin n)).powersetCard P.k,
                  if BadPlanted prog P.k ∅ G_in X st₀ then (1 : ℝ) else 0) +
              ((5 / 12 * δ_layer) * (P.q ^ P.k * (n.choose P.k : ℝ)) +
                (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ))) := by
  obtain ⟨s, m, βStep, ε_γ, ε_sh, δ, N, _, _, hP⟩ :=
    exists_paramsLayerBudget (k := 3) (d := 1) (η := 1 / 4) (ε := 1)
      (by decide) (by norm_num) (by norm_num)
  refine ⟨max N 1, 1 / 16, le_max_right _ _, by norm_num, by norm_num, fun n hn => ?_⟩
  have hg : ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (((3 : ℝ) + 1) / 4 - 1 / 4) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (le_trans (le_max_right _ _) hn)) (by norm_num)
  obtain ⟨hB, _, _⟩ := hP n (le_trans (le_max_left _ _) hn) 1 hg
  norm_num at hB
  let P := mkApproxParams 3 1 s m βStep ε_γ ε_sh δ n
  have hval := baseApproxState_valid (cliqueTwoCircuit n).program hB.toParamsStepOK
  have hm : (baseApproxState (cliqueTwoCircuit n).program).level + 1 ≤ P.d := by
    simp [P, mkApproxParams]
  have hcost : (cliqueTwoCircuit n).program.cost Unbounded.andOrCost = 1 := by
    simp [cliqueTwoCircuit, Program.cost_gate, Program.cost_empty]
  have hB' : ParamsLayerBudget n ((cliqueTwoCircuit n).program.cost Unbounded.andOrCost) P
      (1 / 16) :=
    hcost.symm ▸ hB
  refine ⟨P, rfl, rfl, hB, ?_, ?_⟩
  · simpa only [Nat.cast_one, one_mul] using
      multiStep_unplanted_le (cliqueTwoCircuit n).program hB' 1 hval hm
  · simpa only [Nat.cast_one, one_mul, pow_one, card_univ, Fintype.card_fin] using
      multiStep_planted_le (cliqueTwoCircuit n).program hB' 1 hval hm

end Cslib.Circuits.Boolean.RossmanClique
