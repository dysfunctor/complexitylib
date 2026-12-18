/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.QaryLattice
public import CslibFrontier.Crypto.Computational.Lattice.DualAttack
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.SubsetSum.Matrix
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel

/-!
# Short dual vectors of `q`-ary lattices, `ℓ₂`-SIS, and Regev-to-LWE reduction

This module formalizes the classical steps of Part 1 of [AnthropicLattices2026P03] that connect
the quantum reductions of Corollary 5.2 and Corollary 12.1 to `DualAttack`, `InKernelLattice`,
`SIS.IsEll2Solution`, and arbitrary-modulus Regev encryption: the `q`-ary dual identity (§5.1,
p. 27), the scaling step `x = q d` of the proof of Corollary 5.2 (§12, pp. 47–48), the
guessing-game and averaging steps of the proof of Corollary 12.1(a)–(b) (§12, pp. 48–49), and the
leftover-hash bound of Remark 12.3 (p. 49).

* **The `q`-ary lattice and its dual (§5.1, p. 27; §12, pp. 47–48):** using
  `Cslib.Crypto.LWE.qSpanLattice` (`CslibFrontier.Crypto.Computational.LWE.QaryLattice`) and its
  duality characterization `Cslib.Crypto.LWE.dualSubmodule_qSpanLattice`, nonzero dual vectors of
  norm `≤ r` in `(qSpanLattice A)* = q⁻¹ Λ^⊥(A)` correspond via scaling by `q` to
  `SIS.IsEll2Solution A (q * r)` (`exists_isEll2Solution_of_mem_dualSubmodule`,
  `mem_dualSubmodule_of_isEll2Solution`). Via `dualTestMod_advantage`, every `ℓ₂`-SIS solution
  yields a dual-attack distinguisher on `ℝ^m ⧸ LWE.qSpanLattice A` with advantage
  `exp(-π (s / q)² ‖z‖²) / 2 ≥ exp(-π (s β / q)²) / 2`
  (`dualTestMod_advantage_of_isEll2Solution`). A norm bound `β` excludes every nonzero vector of
  `q ℤ^m` if and only if `β < q` (`excludes_qMultiple_iff`).
* **Arbitrary-modulus Regev reduction and conditional averaging (§12, pp. 48–49):**
  at arbitrary positive modulus `q`, single-bit Regev encryption `regevEncryptMod` hides the
  encrypted bit within statistical distance `hashErr n m q / 2` under a uniform public key
  (`dist_uniform_regevEncryptMod_le`, via `Cslib.BitString.SubsetSum.dist_mul_le`), with
  `hashErr n m q = √(q^{n + 1} / 2^m) ≤ q^{-t (n + 1) / 2}` for `m ≥ (1 + t)(n + 1) log₂ q`
  (`hashErr_le`, and `hashErr_le_one_div_pow` for `q ≥ n²`). The guessing-game reduction
  `regevGuessingTest` transfers ciphertext-distinguishing advantage to public-key distinguishing
  (`advantage_regevEncryptMod_le`), and combining with
  `Cslib.Crypto.Game.half_le_toOuterMeasure_advantage` yields fixed-matrix LWE distinguishing
  (`half_le_prob_regevGuessing_advantage`).

## Main definitions

* `Cslib.Crypto.regevEncryptMod`: single-bit Regev encryption at arbitrary positive modulus `q`.
* `Cslib.Crypto.hashErr`: the leftover-hash term `√(q^{n + 1} / 2^m)`.
* `Cslib.Crypto.regevGuessingTest`: guessing-game LWE distinguisher from a Regev distinguisher.

## Main results

* `Cslib.Crypto.exists_isEll2Solution_of_mem_dualSubmodule`,
  `Cslib.Crypto.mem_dualSubmodule_of_isEll2Solution`: scaling correspondence between short nonzero
  dual vectors of `LWE.qSpanLattice A` and `SIS.IsEll2Solution A`.
* `Cslib.Crypto.dualTestMod_advantage_of_isEll2Solution`: lower bound `exp(-π (s β / q)²) / 2` on
  the dual-attack advantage on `LWE.qSpanLattice A` induced by an `ℓ₂`-SIS solution of norm `≤ β`.
* `Cslib.Crypto.excludes_qMultiple_iff`, `Cslib.Crypto.not_qMultiple_of_isEll2Solution_lt`:
  exact threshold `β < q` excluding trivial vectors in `q ℤ^m \ {0}`.
* `Cslib.Crypto.dist_uniform_regevEncryptMod_le`, `Cslib.Crypto.hashErr_le`,
  `Cslib.Crypto.hashErr_le_one_div_pow`: arbitrary-modulus leftover-hash hiding and decay.
* `Cslib.Crypto.advantage_regevEncryptMod_le`, `Cslib.Crypto.half_le_prob_regevGuessing_advantage`:
  Regev-to-LWE guessing reduction and its fixed-matrix conditional-advantage corollary.

## Differences from the source

Corollary 5.2 (p. 27) and Corollary 12.1 (p. 48) of [AnthropicLattices2026P03] are quantum
reductions; this file formalizes only their classical, deterministic or statistical steps. Left
for follow-ups under #16720 are the quantum Theorem A applied in rank `m` in the proof of
Corollary 5.2, the grid rounding of the distinguisher and of the errors to multiples of `1 / g`,
the rounded-Gaussian LWE law, and the reductions of Corollary 12.1(a) to approximating the
filtration by minima and to CVP via Theorem 4.6. The source states Corollary 12.1(b) with the
threshold `2δ + 2ε`, where `ε = (q^{n + 1} / 2^m)^{1/2}`; `half_le_prob_regevGuessing_advantage`
assumes only `2δ + ε`, because `BitString.SubsetSum.dist_mul_le` bounds the statistical distance
by `ε / 2`. The source fixes a prime `q ∈ [n², 2n²]` and a constant `t > 0` in Remark 12.3;
`hashErr_le` holds for every modulus `q` and every real `t`, and `hashErr_le_one_div_pow` needs
only `q ≥ n²`.

## References

* [Anthropic, *A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small
  noise rates*][AnthropicLattices2026P03], §5.1 (p. 27), §12 (pp. 47–49: proof of Corollary 5.2,
  Corollary 12.1 and its proof, Remark 12.3).
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*, §5 and
  Claim 5.3][Regev2009].
* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian Measures*,
  §5.1][MicciancioRegev2007].
-/

public section

namespace Cslib.Crypto

open MeasureTheory Module Probability Probability.PMF ProbabilityTheory
open scoped _root_.Matrix ENNReal NNReal RealInnerProductSpace

/-! ### The `q`-ary lattice `Λ_q(A)` and its dual `q⁻¹ Λ^⊥(Aᵀ)` -/

section QaryDual

/-- Scaling a nonzero short dual vector `w ∈ (LWE.qSpanLattice A)*` of norm `≤ r` by `q` yields an
`ℓ₂`-SIS solution for `A` of norm `≤ q * r`: the deterministic step `x = q d` of the proof of
Corollary 5.2 ([AnthropicLattices2026P03], §5.1, p. 27, and §12, p. 48). -/
theorem exists_isEll2Solution_of_mem_dualSubmodule {m n q : ℕ} [NeZero q]
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {r : ℝ} {w : EuclideanSpace ℝ (Fin m)}
    (hw : w ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin m)))
      (LWE.qSpanLattice A))
    (hne : w ≠ 0) (hnorm : ‖w‖ ≤ r) :
    ∃ z : Fin m → ℤ, (∀ i, (z i : ℝ) = (q : ℝ) * w i) ∧
      SIS.IsEll2Solution A ((q : ℝ) * r) z := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [LWE.dualSubmodule_qSpanLattice A, Submodule.mem_smul_pointwise_iff_exists] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨z, hker, rfl⟩ := LWE.mem_kernelLattice.mp hv
  have hcoord (i : Fin m) : (z i : ℝ) = (q : ℝ) * ((q : ℝ)⁻¹ • LWE.intVec z) i := by
    simp [mul_inv_cancel_left₀ hq.ne']
  refine ⟨z, hcoord, ?_, ?_, hker⟩
  · intro hz
    apply hne
    simp [hz, LWE.intVec_zero]
  · have hzw : WithLp.toLp 2 (fun i => (z i : ℝ)) =
        (q : ℝ) • ((q : ℝ)⁻¹ • LWE.intVec z) := by
      rw [smul_inv_smul₀ hq.ne']
      rfl
    rw [hzw, norm_smul, Real.norm_of_nonneg hq.le]
    exact mul_le_mul_of_nonneg_left hnorm hq.le

/-- Conversely, every `ℓ₂`-SIS solution `z` for `A` of norm `≤ β` gives a nonzero dual vector
`q⁻¹ • z ∈ (LWE.qSpanLattice A)*` of norm `≤ β / q` ([AnthropicLattices2026P03], §5.1, p. 27). -/
theorem mem_dualSubmodule_of_isEll2Solution {m n q : ℕ} [NeZero q]
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {β : ℝ} {z : Fin m → ℤ}
    (hz : SIS.IsEll2Solution A β z) :
    let w : EuclideanSpace ℝ (Fin m) := (q : ℝ)⁻¹ • LWE.intVec z
    w ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin m)))
      (LWE.qSpanLattice A) ∧ w ≠ 0 ∧ ‖w‖ ≤ β / q := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  refine ⟨?_, ?_, ?_⟩
  · rw [LWE.dualSubmodule_qSpanLattice A]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (LWE.mem_kernelLattice.mpr ⟨z, hz.2.2, rfl⟩)
  · intro h0
    apply hz.1
    have h0' : LWE.intVec z = 0 := by
      simpa [hq.ne'] using congrArg ((q : ℝ) • ·) h0
    exact LWE.intVec_injective (h0'.trans LWE.intVec_zero.symm)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hz.2.1 (inv_nonneg.mpr hq.le)

/-- Bridge to `DualAttack`: any `ℓ₂`-SIS solution `z` of norm `≤ β` for `A` gives a dual-attack
distinguisher `dualTestMod` on `ℝ^m ⧸ LWE.qSpanLattice A` whose advantage at Gaussian width `s` is
at least `exp(-π (s * β / q)²) / 2` ([AnthropicLattices2026P03], §5.1). -/
theorem dualTestMod_advantage_of_isEll2Solution {m n q : ℕ} [NeZero q]
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {β : ℝ} {z : Fin m → ℤ}
    (hz : SIS.IsEll2Solution A β z)
    {F : Set (EuclideanSpace ℝ (Fin m))}
    (hF : IsAddFundamentalDomain (LWE.qSpanLattice A).toAddSubgroup.op F volume)
    (s : ℝ) (hs : 0 < s) :
    let d : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin m)))
        (LWE.qSpanLattice A) :=
      ⟨(q : ℝ)⁻¹ • LWE.intVec z, (mem_dualSubmodule_of_isEll2Solution hz).1⟩
    Real.exp (-Real.pi * (s * β / q) ^ 2) / 2 ≤
      ∫ y, dualTestMod (LWE.qSpanLattice A) d y
        ∂(Measure.map (QuotientAddGroup.mk :
            EuclideanSpace ℝ (Fin m) →
              EuclideanSpace ℝ (Fin m) ⧸ (LWE.qSpanLattice A).toAddSubgroup)
          (volume.withDensity (fun x : EuclideanSpace ℝ (Fin m) =>
            ENNReal.ofReal
              (gaussianWeight s x / s ^ finrank ℝ (EuclideanSpace ℝ (Fin m)))))) -
      ∫ y, dualTestMod (LWE.qSpanLattice A) d y
        ∂((ENNReal.ofReal (ZLattice.covolume (LWE.qSpanLattice A)))⁻¹ •
          Measure.map (QuotientAddGroup.mk :
              EuclideanSpace ℝ (Fin m) →
                EuclideanSpace ℝ (Fin m) ⧸ (LWE.qSpanLattice A).toAddSubgroup)
            (volume.restrict F)) := by
  obtain ⟨hmem, hne, hnorm⟩ := mem_dualSubmodule_of_isEll2Solution hz
  dsimp only
  rw [dualTestMod_advantage (LWE.qSpanLattice A) ⟨_, hmem⟩ hne hF s hs]
  have hsq : s ^ 2 * ‖((q : ℝ)⁻¹ • LWE.intVec z)‖ ^ 2 ≤ (s * β / q) ^ 2 := by
    have hmul : s * ‖((q : ℝ)⁻¹ • LWE.intVec z)‖ ≤ s * β / q := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hnorm hs.le
    calc s ^ 2 * ‖((q : ℝ)⁻¹ • LWE.intVec z)‖ ^ 2
        = (s * ‖((q : ℝ)⁻¹ • LWE.intVec z)‖) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ (s * β / q) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hsq])) two_pos.le

/-- A norm bound `β` excludes every nonzero vector of `q ℤ^m` if and only if `β < q`. For
`β = Q / α` with `α > 0` this is the condition `Q < α q` of [AnthropicLattices2026P03] (§5.1,
p. 27, after Corollary 5.2). -/
theorem excludes_qMultiple_iff {m q : ℕ} (hm : 1 ≤ m) {β : ℝ} :
    (∀ y : Fin m → ℤ, y ≠ 0 →
      β < ‖WithLp.toLp 2 (fun i => ((q * y i : ℤ) : ℝ))‖) ↔ β < q := by
  constructor
  · intro h
    have h0 := h (Pi.single ⟨0, hm⟩ 1) (by
      intro hzero
      have := congrFun hzero ⟨0, hm⟩
      simp at this)
    refine h0.trans_eq ?_
    rw [EuclideanSpace.norm_eq,
      Finset.sum_eq_single ⟨0, hm⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp [Real.sqrt_sq (Nat.cast_nonneg q)]
  · intro h y hy
    have heq : WithLp.toLp 2 (fun i => ((q * y i : ℤ) : ℝ)) =
        (q : ℝ) • LWE.intVec y := by
      ext i
      simp
    rw [heq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg q)]
    exact h.trans_le (le_mul_of_one_le_right (Nat.cast_nonneg q) (LWE.one_le_norm_intVec hy))

/-- Whenever `β < q`, no `ℓ₂`-SIS solution of norm `≤ β` is a multiple of `q`. -/
theorem not_qMultiple_of_isEll2Solution_lt {m n q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {β : ℝ} {z : Fin m → ℤ} (hz : SIS.IsEll2Solution A β z) (hβ : β < q) :
    ¬∃ y : Fin m → ℤ, z = (q : ℤ) • y := by
  rintro ⟨y, rfl⟩
  have hy : y ≠ 0 := fun h0 => hz.1 (by simp [h0])
  have hm : 1 ≤ m := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hy
    exact Nat.pos_of_ne_zero (Fin.pos i).ne'
  exact not_lt_of_ge hz.2.1 ((excludes_qMultiple_iff (q := q) hm).mpr hβ y hy)

end QaryDual

/-! ### Arbitrary-modulus Regev reduction and conditional averaging -/

section RegevReduction

/-- Single-bit Regev encryption at arbitrary modulus `q`: given a public matrix
`pk ∈ ℤ_q^{m × (n + 1)}` whose column `0` holds `b = A s + e` (as in `LWE.publicMatrix` and
`Regev.encryptWithCoins`), sample uniform binary coins `r ∈ {0, 1}^m` and return
`(pk, rᵀ · pk + (μ · ⌊q / 2⌋, 0, …, 0))` ([Regev2009], §5; [AnthropicLattices2026P03],
Corollary 12.1(b), p. 48). -/
@[expose] noncomputable def regevEncryptMod {n m : ℕ} (q : ℕ) (μ : Bool)
    (pk : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) :
    PMF (Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin (n + 1) → ZMod q)) :=
  (PMF.uniformOfFintype (Fin m → Bool)).map fun r =>
    (pk, (fun i => ((r i).toNat : ZMod q)) ᵥ* pk +
      Pi.single 0 ((μ.toNat * (q / 2) : ℕ) : ZMod q))

/-- The leftover-hash error `ε = √(q^{n + 1} / 2^m)` ([AnthropicLattices2026P03],
Corollary 12.1(b), p. 48). -/
@[expose] noncomputable def hashErr (n m q : ℕ) : ℝ :=
  Real.sqrt ((q : ℝ) ^ (n + 1) / (2 : ℝ) ^ m)

/-- Under a uniform public matrix `pk ∈ ℤ_q^{m × (n + 1)}`, a Regev encryption of `μ` is within
statistical distance `hashErr n m q / 2` of an independent uniform ciphertext, for every positive
modulus `q` ([Regev2009], Claim 5.3; [AnthropicLattices2026P03], §12, proof of Corollary 12.1(b),
p. 49). -/
theorem dist_uniform_regevEncryptMod_le {n m : ℕ} (q : ℕ) [NeZero q] (μ : Bool) :
    dist
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind
        (regevEncryptMod q μ))
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind fun pk =>
        (PMF.uniformOfFintype (Fin (n + 1) → ZMod q)).map (pk, ·)) ≤
      hashErr n m q / 2 := by
  let shift : Fin (n + 1) → ZMod q := Pi.single 0 ((μ.toNat * (q / 2) : ℕ) : ZMod q)
  let post : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × Matrix Unit (Fin (n + 1)) (ZMod q) →
      Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin (n + 1) → ZMod q) :=
    fun p => (p.1, p.2 () + shift)
  have hreal :
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind fun pk =>
        (PMF.uniformOfFintype (Matrix Unit (Fin m) Bool)).map fun r =>
          (pk, r.map (fun b => (b.toNat : ZMod q)) * pk)).map post =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind
        (regevEncryptMod q μ) := by
    rw [PMF.map_bind]
    congr 1
    funext pk
    let e : Matrix Unit (Fin m) Bool ≃ (Fin m → Bool) :=
      { toFun := fun M i => M () i
        invFun := fun r _ i => r i
        left_inv := fun M => by
          ext ⟨⟩ i
          rfl
        right_inv := fun _ => rfl }
    rw [PMF.map_comp]
    unfold regevEncryptMod
    relabel_uniform e
  have hideal :
      ((PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind fun pk =>
        (PMF.uniformOfFintype (Matrix Unit (Fin (n + 1)) (ZMod q))).map (pk, ·)).map post =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind fun pk =>
        (PMF.uniformOfFintype (Fin (n + 1) → ZMod q)).map (pk, ·) := by
    rw [PMF.map_bind]
    congr 1
    funext pk
    let e : Matrix Unit (Fin (n + 1)) (ZMod q) ≃ (Fin (n + 1) → ZMod q) :=
      { toFun := fun M => M () + shift
        invFun := fun v _ j => v j - shift j
        left_inv := fun M => by
          ext ⟨⟩ j
          simp
        right_inv := fun v => by
          ext j
          simp }
    rw [PMF.map_comp]
    relabel_uniform e
  rw [← hreal, ← hideal]
  refine (PMF.dist_map_le _ _ post).trans ?_
  simpa [hashErr] using
    BitString.SubsetSum.dist_mul_le (q := q) (m := m) (d := n + 1) (Rows := Unit)

/-- Exponential leftover-hash decay: `hashErr n m q ≤ q^{-t (n + 1) / 2}` whenever
`m ≥ (1 + t) (n + 1) log₂ q` (the bound `ε ≤ q^{-t n / 2}` of [AnthropicLattices2026P03],
Remark 12.3, p. 49, for `t ≥ 0`). The mathematical statement assumes `q ≥ 1`; at `q = 0`, both sides
hold via Lean's totalized `Real.logb 2 0 = 0` and `(0 : ℝ) ^ (-t * (n + 1) / 2) ≥ 0`. -/
theorem hashErr_le {n m q : ℕ} {t : ℝ} (hm : (1 + t) * (n + 1) * Real.logb 2 q ≤ m) :
    hashErr n m q ≤ (q : ℝ) ^ (-t * (n + 1) / 2) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [hashErr, Nat.cast_zero, zero_pow (Nat.add_one_ne_zero n), zero_div, Real.sqrt_zero]
    exact Real.rpow_nonneg le_rfl _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : (q : ℝ) ^ ((1 + t) * (n + 1)) ≤ (2 : ℝ) ^ m := by
    rw [Real.rpow_def_of_pos hq0, ← Real.rpow_natCast 2 m, Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmul : Real.log q * ((1 + t) * (n + 1)) =
        Real.log 2 * ((1 + t) * (n + 1) * Real.logb 2 q) := by
      rw [Real.logb]
      field_simp [hlog2.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hm hlog2.le
  calc hashErr n m q
      ≤ Real.sqrt ((q : ℝ) ^ (n + 1) / (q : ℝ) ^ ((1 + t) * (n + 1))) := by
        unfold hashErr
        gcongr
    _ = (q : ℝ) ^ (-t * (n + 1) / 2) := by
        rw [← Real.rpow_natCast (q : ℝ) (n + 1), ← Real.rpow_sub hq0, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hq0.le]
        congr 1
        push_cast
        ring

/-- For `n ≥ 1`, `q ≥ n²`, `c ≤ t * n`, and `m ≥ (1 + t) (n + 1) log₂ q`, the leftover-hash error
decays polynomially: `hashErr n m q ≤ 1 / n^c` (a step of [AnthropicLattices2026P03],
Remark 12.3, p. 49). -/
theorem hashErr_le_one_div_pow {n m q c : ℕ} {t : ℝ} (hn : 1 ≤ n) (hq : n ^ 2 ≤ q)
    (hc : (c : ℝ) ≤ t * n) (hm : (1 + t) * (n + 1) * Real.logb 2 q ≤ m) :
    hashErr n m q ≤ 1 / (n : ℝ) ^ c := by
  refine (hashErr_le hm).trans ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have ht : 0 ≤ t := by nlinarith [le_trans (Nat.cast_nonneg c) hc]
  rw [one_div, ← Real.rpow_natCast (n : ℝ) c, ← Real.rpow_neg hn0.le]
  have hneg : -t * (n + 1) / 2 ≤ 0 := by
    nlinarith [mul_nonneg ht (by positivity : (0 : ℝ) ≤ n + 1)]
  have h1 : (q : ℝ) ^ (-t * (n + 1) / 2) ≤ ((n : ℝ) ^ 2) ^ (-t * (n + 1) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hq) hneg
  refine h1.trans ?_
  rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn0.le]
  refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
  cast_linarith

/-- Guessing-game reduction from Regev ciphertext distinguishing to public-key (decision-LWE)
distinguishing: encrypt a uniform bit `μ` under `pk` and output `acc ^^ μ` (the `Game`-level
distribution of the classical circuit of the proof of Corollary 12.1(b),
[AnthropicLattices2026P03], §12, p. 49). -/
@[expose] noncomputable def regevGuessingTest {n m : ℕ} (q : ℕ)
    (acc : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin (n + 1) → ZMod q) → Game)
    (pk : Matrix (Fin m) (Fin (n + 1)) (ZMod q)) : Game :=
  (PMF.uniformOfFintype Bool).bind fun μ =>
    (regevEncryptMod q μ pk).bind fun view => (acc view).map (· ^^ μ)

/-- Any Regev ciphertext distinguisher on key law `ν` has advantage at most twice the
key-distinguishing advantage of `regevGuessingTest` against uniform keys plus `hashErr n m q`
(the classical guessing-game step of the proof of Corollary 12.1(b),
[AnthropicLattices2026P03], §12, p. 49). -/
theorem advantage_regevEncryptMod_le {n m : ℕ} (q : ℕ) [NeZero q]
    (ν : PMF (Matrix (Fin m) (Fin (n + 1)) (ZMod q)))
    (acc : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin (n + 1) → ZMod q) → Game) :
    (Game.advantage
      (ν.bind fun pk => (regevEncryptMod q false pk).bind acc)
      (ν.bind fun pk => (regevEncryptMod q true pk).bind acc) : ℝ) ≤
    2 * (Game.advantage
      (ν.bind (regevGuessingTest q acc))
      ((PMF.uniformOfFintype _).bind (regevGuessingTest q acc)) : ℝ) +
      hashErr n m q := by
  let U := PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))
  let g₀ : Bool → Game := fun μ => ν.bind fun pk => (regevEncryptMod q μ pk).bind acc
  let g₁ : Bool → Game := fun μ => U.bind fun pk => (regevEncryptMod q μ pk).bind acc
  have hmix (κ : PMF (Matrix (Fin m) (Fin (n + 1)) (ZMod q))) :
      ((PMF.uniformOfFintype Bool).bind fun μ =>
        (κ.bind fun pk => (regevEncryptMod q μ pk).bind acc).map (· ^^ μ)) =
        κ.bind (regevGuessingTest q acc) := by
    simp only [PMF.map_bind]
    rw [PMF.bind_comm]
    rfl
  have hxor : (Game.advantage (g₀ false) (g₀ true) : ℝ) ≤
      2 * (Game.advantage (ν.bind (regevGuessingTest q acc))
        (U.bind (regevGuessingTest q acc)) : ℝ) +
      (Game.advantage (g₁ false) (g₁ true) : ℝ) := by
    have h := Game.advantage_le_two_mul_uniform_bool_xor g₀ g₁
    rw [hmix ν, hmix U] at h
    exact_mod_cast h
  let ideal :=
    (U.bind fun pk => (PMF.uniformOfFintype (Fin (n + 1) → ZMod q)).map (pk, ·)).bind acc
  have hside (μ : Bool) : dist (g₁ μ) ideal ≤ hashErr n m q / 2 := by
    have hbind : g₁ μ = (U.bind (regevEncryptMod q μ)).bind acc := (PMF.bind_bind _ _ _).symm
    rw [hbind]
    exact (PMF.dist_bind_le _ _ acc).trans (dist_uniform_regevEncryptMod_le q μ)
  have hunif : (Game.advantage (g₁ false) (g₁ true) : ℝ) ≤ hashErr n m q := by
    rw [Game.advantage_eq_nnDist, coe_nnDist]
    linarith [dist_triangle_right (g₁ false) (g₁ true) ideal, hside false, hside true]
  linarith

/-- Combining the guessing-game reduction with conditional advantage averaging: if `acc` has
advantage at least `2 * δ + hashErr n m q` between Regev encryptions of `false` and `true` under a
key law `(A, ν A)` with uniform `A ∈ ℤ_q^{m × n}`, then with probability at least `δ / 2` over
`A`, `regevGuessingTest` distinguishes `(A, ν A)` from `(A, uniform)` with advantage at least
`δ / 2`, where `join` packages `(A, b)` into the `(n + 1)`-column public matrix (for example,
`LWE.augmentedMatrixEquiv` for `[b | A]`). This is the classical guessing-game and averaging
step of the proof of Corollary 12.1(a)–(b) ([AnthropicLattices2026P03], §12, pp. 48–49), with the
threshold `2 δ + ε` in place of the source's `2 δ + 2 ε`. -/
theorem half_le_prob_regevGuessing_advantage {n m : ℕ} (q : ℕ) [NeZero q] {δ : ℝ}
    (ν : Matrix (Fin m) (Fin n) (ZMod q) → PMF (Fin m → ZMod q))
    (acc : Matrix (Fin m) (Fin (n + 1)) (ZMod q) × (Fin (n + 1) → ZMod q) → Game)
    (join : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) ≃
      Matrix (Fin m) (Fin (n + 1)) (ZMod q))
    (hadv : 2 * δ + hashErr n m q ≤
      (Game.advantage
        (((PMF.uniformOfFintype _).bind fun A => (ν A).map fun b => join (A, b)).bind fun pk =>
          (regevEncryptMod q false pk).bind acc)
        (((PMF.uniformOfFintype _).bind fun A => (ν A).map fun b => join (A, b)).bind fun pk =>
          (regevEncryptMod q true pk).bind acc) : ℝ)) :
    δ / 2 ≤ ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).toOuterMeasure
        {A | δ / 2 ≤ (Game.advantage
          ((ν A).bind fun b => regevGuessingTest q acc (join (A, b)))
          ((PMF.uniformOfFintype (Fin m → ZMod q)).bind fun b =>
            regevGuessingTest q acc (join (A, b))) : ℝ)}).toReal := by
  let U_A := PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))
  let U_b := PMF.uniformOfFintype (Fin m → ZMod q)
  let κ : PMF (Matrix (Fin m) (Fin (n + 1)) (ZMod q)) :=
    U_A.bind fun A => (ν A).map fun b => join (A, b)
  have hguess : δ ≤ (Game.advantage (κ.bind (regevGuessingTest q acc))
      ((PMF.uniformOfFintype _).bind (regevGuessingTest q acc)) : ℝ) := by
    linarith [advantage_regevEncryptMod_le q κ acc]
  have hunif :
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin (n + 1)) (ZMod q))).bind
        (regevGuessingTest q acc) =
      U_A.bind fun A => U_b.bind fun b => regevGuessingTest q acc (join (A, b)) := by
    symm
    dsimp only [U_A, U_b]
    relabel_uniform join
  have hreal_eq : κ.bind (regevGuessingTest q acc) =
      U_A.bind fun A => (ν A).bind fun b => regevGuessingTest q acc (join (A, b)) := by
    simp only [κ, pmf_norm]
  rw [hreal_eq, hunif] at hguess
  exact Game.half_le_toOuterMeasure_advantage U_A
    (fun A => (ν A).bind fun b => regevGuessingTest q acc (join (A, b)))
    (fun A => U_b.bind fun b => regevGuessingTest q acc (join (A, b))) hguess

end RegevReduction

/-! ### Checked concrete witnesses -/

section Examples

/-- Concrete `1 × 2` `q`-ary lattice at `q = 5`, `A = [1, 2]`: `z = (2, -1)` is a nontrivial
`ℓ₂`-SIS solution of norm `√5 < 5`, and `w = (2 / 5, -1 / 5)` lies in `(LWE.qSpanLattice A)*` with
norm `1 / √5`. -/
private example :
    let A : Matrix (Fin 1) (Fin 2) (ZMod 5) := !![1, 2]
    let z : Fin 2 → ℤ := ![2, -1]
    SIS.IsEll2Solution A (Real.sqrt 5) z ∧
      (¬∃ y : Fin 2 → ℤ, z = (5 : ℤ) • y) ∧
      ((5 : ℝ)⁻¹ • LWE.intVec z) ∈
        LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (LWE.qSpanLattice A) := by
  intro A z
  have hsol : SIS.IsEll2Solution A (Real.sqrt 5) z := by
    refine ⟨fun h0 => by simpa [z] using congrFun h0 0, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp [z, Fin.sum_univ_two]
      norm_num
    · ext j
      fin_cases j
      change (A *ᵥ (Int.cast ∘ z)) 0 = 0
      decide
  have hlt : Real.sqrt 5 < (5 : ℕ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hsol, not_qMultiple_of_isEll2Solution_lt hsol hlt,
    (mem_dualSubmodule_of_isEll2Solution hsol).1⟩

/-- Concrete threshold and hash-decay witnesses: the bound `β = 3` excludes all nonzero vectors
of `5 ℤ²`, and at `n = 2, q = 4, t = 1, m = 12` we have `hashErr 2 12 4 ≤ 1 / 4`. -/
private example :
    (∀ y : Fin 2 → ℤ, y ≠ 0 →
      (3 : ℝ) < ‖WithLp.toLp 2 (fun i => ((5 * y i : ℤ) : ℝ))‖) ∧
    hashErr 2 12 4 ≤ 1 / (2 : ℝ) ^ 2 := by
  refine ⟨(excludes_qMultiple_iff (m := 2) (q := 5) (by omega)).mpr (by norm_num), ?_⟩
  have hlog : Real.logb 2 (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  exact hashErr_le_one_div_pow (n := 2) (m := 12) (q := 4) (c := 2) (t := 1)
    (by omega) (by norm_num) (by norm_num) (by
      rw [hlog]
      norm_num)

end Examples

end Cslib.Crypto
