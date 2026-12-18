/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceSemantics
public import CslibFrontier.Computability.PolyTime.CNF.BranchedSparseCNFCounter
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceStepCert
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.FineGrained.SparseBranchAsymptotics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialQueries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Fold
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native Resource Bounds for the Bounded-Incidence Branch Evaluator (Proposition 5.3)

This file establishes the native multi-tape Turing machine resource certificate, global polynomial
workspace bound across all raw `BranchEvalInput` records, and subexponential
$O^*(2^{O(\mathrm{interpolationScale}(n'))})$ runtime bound for the Proposition 5.3
bounded-incidence, bounded-width $\mathbb{F}_2$ polynomial-system branch evaluator
`evalBoundedIncidenceBranch` of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
(§§3.4–3.5, §4.7, §§5.3–5.5, Proposition 5.3, and Appendix B.2–B.3, pp. 24–26, 34–35, 37–39,
48–50).

The certificate builds on the stage encodings and step certificates of
`BoundedIncidenceStepCert`.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.boundedIncidenceBranchCertificate`:
  uniform `NativeCertificate` for `evalBoundedIncidenceBranch` on `encBranchEvalInput`.

## Main results

* `SparsePolyCounter.auxDim_lt_self_of_two_le`: `ReplacementParams.auxDim n' < n'` for `2 ≤ n'`.
* `SparsePolyCounter.polyBounded_boundedIncidenceBranchCertificate_space`: global `PolyBounded`
  workspace bound across all raw `BranchEvalInput` records.
* `SparsePolyCounter.exists_boundedIncidenceBranchCertificate_time_bound`: subexponential
  $O^*(2^{O(\mathrm{interpolationScale}(n'))})$ branch runtime bound on
  `prepareBranchEvalInput (n', sys')` under polylogarithmic factor incidence and scope width
  (Proposition 5.3, pp. 37–39).
* `SparsePolyCounter.branchPolylogTimeBound_boundedIncidenceBranchCertificate`: discharges
  `Cslib.Complexity.BranchedSparseCNFCounter.BranchPolylogTimeBound` for
  `boundedIncidenceBranchCertificate`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §§3.4–3.5, §4.7, §§5.3–5.5,
  Proposition 5.3, Appendix B.2–B.3.
-/

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.CommonCountingAccum Cslib.Complexity Cslib.GenericRAM
open Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime

local notation "PolyT" => ComputableInPolyTime
local notation "Cert" => NativeCertificate

/-! ### 1. Asymptotic Branch Step-Count Transfer to `interpolationScale` -/

/-- For `2 ≤ n'`, the Section 4.7 auxiliary dimension `auxDim n' = r ^ (2 * Q)` is strictly bounded
by `n'` itself (since `D ≤ 2 ^ (λ / 128) ≤ 2 ^ (λ - 1) < n'`). -/
public theorem auxDim_lt_self_of_two_le {n' : ℕ} (hn' : 2 ≤ n') :
    ReplacementParams.auxDim n' < n' := by
  have hlam1 : 1 ≤ Nat.clog 2 n' := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
  have hpow_lt : 2 ^ (Nat.clog 2 n' - 1) < n' := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
    (by omega)
  exact (ReplacementParams.auxDim_le_two_pow n').trans_lt
    ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans_lt hpow_lt)

private theorem numGroups_pow_numNodes_le_self {n' : ℕ} (hn' : 2 ≤ n')
    (hr : 1 ≤ ReplacementParams.numGroups n') :
    ReplacementParams.numGroups n' ^ ReplacementParams.numNodes n' ≤ n' := by
  refine (?_ : _ ≤ ReplacementParams.auxDim n').trans (auxDim_lt_self_of_two_le hn').le
  unfold ReplacementParams.auxDim; exact Nat.pow_le_pow_right hr (by omega)

private theorem chooseBeta_le_succ_of_le_mul_clog_pow {n' b w β C_inc : ℕ}
    (hn4 : 4 ≤ n') (hnC : 2 ^ C_inc ≤ n')
    (hb : b ≤ C_inc * Nat.clog 2 n' ^ β) (hw : w ≤ C_inc * Nat.clog 2 n' ^ β) :
    1 ≤ ParameterCheck.chooseBeta (Nat.clog 2 n') b w ∧
      ParameterCheck.chooseBeta (Nat.clog 2 n') b w ≤ β + 1 := by
  set lam := Nat.clog 2 n'
  have hlam2 : 2 ≤ lam :=
    (Nat.clog_pow 2 2 Nat.one_lt_two).symm.trans_le (Nat.clog_mono_right 2 hn4)
  have hC : C_inc ≤ lam :=
    (Nat.clog_pow 2 C_inc Nat.one_lt_two).symm.trans_le (Nat.clog_mono_right 2 hnC)
  have hb' : b ≤ lam ^ (β + 1) := pow_succ' lam β ▸ hb.trans (Nat.mul_le_mul_right _ hC)
  have hw' : w ≤ lam ^ (β + 1) := pow_succ' lam β ▸ hw.trans (Nat.mul_le_mul_right _ hC)
  obtain ⟨h1, _, _, hmin⟩ := ParameterCheck.chooseBeta_spec (b := b) (w := w) hlam2
  exact ⟨h1, by_contra fun hgt => hmin (β + 1) (Nat.succ_pos β) (Nat.lt_of_not_ge hgt) ⟨hb', hw'⟩⟩

private theorem step_prefactor_le {rQ Q r S M G L : ℕ} (hrQ : rQ ≤ L) (hQ : Q ≤ L)
    (hrL : r ≤ L) (hS : 1 ≤ S) (hM : 1 ≤ M) (hG : 1 ≤ G) :
    (rQ + 1) + (Q + 1) * (S + 1) * (M + 1) * (r * (G + 1) + 1) ≤
      64 * (L + 1) ^ 3 * (S * M * G) := by
  have hGp1 : r * (G + 1) + 1 ≤ 4 * (L + 1) * G :=
    (Nat.add_le_add (Nat.mul_le_mul (by omega : r ≤ L + 1) (by omega : G + 1 ≤ 2 * G))
      (Nat.mul_pos (Nat.mul_pos two_pos (by omega : 0 < L + 1)) hG)).trans_eq (by ring)
  have hprod : (Q + 1) * (S + 1) * (M + 1) * (r * (G + 1) + 1) ≤
      16 * (L + 1) ^ 3 * (S * M * G) :=
    ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : Q + 1 ≤ L + 1)
      (by omega : S + 1 ≤ 2 * S)) (by omega : M + 1 ≤ 2 * M)) hGp1).trans_eq (by ring)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16
        (Nat.pow_le_pow_right (by omega : 0 < L + 1) (by decide : 2 ≤ 3))))
  have h1 : rQ + 1 ≤ (L + 1) ^ 3 * (S * M * G) :=
    ((by omega : rQ + 1 ≤ L + 1).trans (Nat.le_self_pow (by decide) _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hS hM) hG))
  exact ((Nat.add_le_add h1 hprod).trans_eq (by ring : _ = 17 * ((L + 1) ^ 3 * (S * M * G)))).trans
    ((Nat.mul_le_mul_right _ (by decide : 17 ≤ 64)).trans_eq (by ring))

private theorem nat_pow_le_exp_of_le {b e : ℕ} {r u : ℝ}
    (hb : 1 ≤ (b : ℝ)) (he : (e : ℝ) ≤ r) (hu : Real.log b * r ≤ u) :
    ((b ^ e : ℕ) : ℝ) ≤ Real.exp u :=
  calc ((b ^ e : ℕ) : ℝ)
      = (b : ℝ) ^ (e : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (b : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le hb he
    _ = Real.exp (Real.log b * r) := Real.rpow_def_of_pos (zero_lt_one.trans_le hb) _
    _ ≤ Real.exp u := Real.exp_le_exp.mpr hu

private theorem threeTerm_product_le_two_pow {β β' n' b w a q c_meas d_max c_deg : ℕ}
    (hn16384 : 16384 ≤ n') (hβ' : β' ≤ β + 1)
    (hF : ReplacementParams.Feasible β' n' b w a)
    (hq_real : (q : ℝ) ≤ (c_deg : ℝ) * (n' : ℝ) *
      ((ReplacementParams.rowBound β' n' : ℝ) / ReplacementParams.numNodes n'))
    (hc_meas : (c_meas : ℝ) ≤ 2 * ReplacementParams.tau n' * (n' : ℝ))
    (hd_max : d_max ≤ 2 * n' / ReplacementParams.numGroups n') :
    ((Cslib.subsetPairCount n' q *
      (2 * ReplacementParams.auxDim n' + 1) ^ c_meas * 2 ^ d_max : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((65792 * (c_deg + 4) * (β + 4) : ℕ) : ℝ) * interpolationScale n') := by
  set D := ReplacementParams.auxDim n'
  set r := ReplacementParams.numGroups n'; set Q := ReplacementParams.numNodes n'
  set R := ReplacementParams.rowBound β' n'
  have hR32 : 32 ≤ R := hF.thirtyTwo_le_rowBound
  have hRQ6 : 6 * R ≤ Q := hF.six_mul_rowBound_le_numNodes
  have hS := Cslib.ReplacementCounting.subsetPairCount_le_exp_mul_log_ratio
    (by omega : 1 ≤ R) (by omega : R ≤ Q) hq_real
  have hM : (((2 * D + 1) ^ c_meas : ℕ) : ℝ) ≤ Real.exp
      (((c_deg : ℝ) + 4) * (n' : ℝ) * (ReplacementParams.tau n' * Real.log (2 * D + 1))) := by
    refine nat_pow_le_exp_of_le (by cast_linarith) hc_meas ?_
    have hfac : 0 ≤ (n' : ℝ) * (ReplacementParams.tau n' * Real.log (2 * (D : ℝ) + 1)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hF.tau_pos.le
        (Real.log_nonneg (le_add_of_nonneg_left (mul_nonneg zero_le_two (Nat.cast_nonneg D)))))
    have hle := mul_le_mul_of_nonneg_right
      (by linarith only [Nat.cast_nonneg (α := ℝ) c_deg] : (2 : ℝ) ≤ (c_deg : ℝ) + 4) hfac
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using hle
  have hG : ((2 ^ d_max : ℕ) : ℝ) ≤
      Real.exp (((c_deg : ℝ) + 4) * (n' : ℝ) * (1 / (r : ℝ))) := by
    have hd : (d_max : ℝ) ≤ 2 * (n' : ℝ) / r :=
      ((Nat.cast_le.mpr hd_max).trans (Nat.cast_div_le (α := ℝ))).trans_eq (by push_cast; ring)
    refine nat_pow_le_exp_of_le (by norm_num) hd ?_
    have hle := mul_le_mul_of_nonneg_right
      (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two,
        Nat.cast_nonneg (α := ℝ) c_deg] : Real.log 2 * 2 ≤ (c_deg : ℝ) + 4)
      (div_nonneg (Nat.cast_nonneg (α := ℝ) n') (Nat.cast_nonneg r))
    simpa [Nat.cast_ofNat, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hle
  have hE : ((Cslib.subsetPairCount n' q * (2 * D + 1) ^ c_meas * 2 ^ d_max : ℕ) : ℝ) ≤
      Real.exp (((c_deg : ℝ) + 4) * (n' : ℝ) * ReplacementParams.rowCost β' n') := by
    rw [Nat.cast_mul, Nat.cast_mul, ← ReplacementParams.threeTermExponent_eq_rowCost β' n']
    refine (mul_le_mul (mul_le_mul hS hM (by positivity) (by positivity))
      hG (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    unfold Cslib.ReplacementCounting.threeTermExponent; ring
  have hscale_nn : 0 ≤ interpolationScale n' :=
    (by positivity : (0 : ℝ) ≤ 2 * Q * r).trans
      (ReplacementParams.two_mul_numNodes_mul_numGroups_le_interpolationScale hn16384 le_rfl)
  have hrc : (n' : ℝ) * ReplacementParams.rowCost β' n' ≤
      32896 * ((β : ℝ) + 4) * interpolationScale n' :=
    (hF.mul_rowCost_le_interpolationScale hn16384 (by omega) le_rfl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (by omega : β' + 3 ≤ β + 4)) (by positivity)) hscale_nn)
  have hexp : ((c_deg : ℝ) + 4) * (n' : ℝ) * ReplacementParams.rowCost β' n' ≤
      ((32896 * (c_deg + 4) * (β + 4) : ℕ) : ℝ) * interpolationScale n' := by
    rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hrc (by positivity)).trans_eq
      (by push_cast; ring)
  exact (hE.trans (Real.exp_le_exp.mpr hexp)).trans
    ((exp_le_two_rpow_two_mul (by positivity)).trans_eq
      (congrArg ((2 : ℝ) ^ ·) (by push_cast; ring)))

/-- Core subexponential step-count bound for Proposition 5.3: under `checkBranchFeasible`,
polylogarithmic `(b, w)` bounds, linear equation count `sys'.length ≤ C_inc * n'`, and degree
`sysMaxDegree sys' ≤ k_deg`, any parametric loop-product bound is dominated above
`max 16384 (2 ^ C_inc)` by a fixed polynomial in
`(encProd encUnary encSparseSystem (n', sys')).length`
times `2 ^ (A_br * interpolationScale n')`. -/
private theorem parametric_branch_step_bound {N₀_branch k_deg β C_inc C_p d_p : ℕ}
    {T : ℕ × List (List (List ℕ)) → ℕ}
    (hT : ∀ n' sys', checkBranchFeasible N₀_branch (n', sys') = true → 16384 ≤ n' →
      let β' := ParameterCheck.chooseBeta (Nat.clog 2 n')
        (branchMaxFactorIncidence n' sys') (branchMaxFactorWidth n' sys')
      let r := ReplacementParams.numGroups n'; let Q := ReplacementParams.numNodes n'
      let R := ReplacementParams.rowBound β' n'
      let q := (sysMaxDegree sys' * (R - 1)) * (sys'.length + 2 * n') / max 1 Q
      ∃ c_meas d_max : ℕ, (c_meas : ℝ) ≤ 2 * ReplacementParams.tau n' * (n' : ℝ) ∧
        d_max ≤ 2 * n' / r ∧ T (n', sys') ≤ ((r ^ Q + 1) + (Q + 1) *
          (SubsetPairFold.subsetPairCount n' q + 1) * ((2 * r ^ (2 * Q) + 1) ^ c_meas + 1) *
            (r * (2 ^ d_max + 1) + 1)) *
          (C_p * ((encProd encUnary encSparseSystem (n', sys')).length + 1) ^ d_p)) :
    let c_deg := k_deg * (C_inc + 2); let A_br := 65792 * (c_deg + 4) * (β + 4)
    ∀ n' : ℕ, ∀ sys' : List (List (List ℕ)),
      checkBranchFeasible N₀_branch (n', sys') = true → max 16384 (2 ^ C_inc) ≤ n' →
      sysMaxDegree sys' ≤ k_deg → sys'.length ≤ C_inc * n' →
      branchMaxFactorIncidence n' sys' ≤ C_inc * Nat.clog 2 n' ^ β →
      branchMaxFactorWidth n' sys' ≤ C_inc * Nat.clog 2 n' ^ β →
      (T (n', sys') : ℝ) ≤
        ((64 * C_p : ℕ) : ℝ) *
            ((encProd encUnary encSparseSystem (n', sys')).length + 1 : ℝ) ^ (d_p + 3) *
          (2 : ℝ) ^ ((A_br : ℝ) * interpolationScale n') := by
  intro c_deg A_br n' sys' hfeas hn' hdeg hlen hb hw
  have hn16384 : 16384 ≤ n' := (le_max_left _ _).trans hn'
  obtain ⟨_, _, _, hF⟩ := feasible_of_checkBranchFeasible hfeas
  set β' := ParameterCheck.chooseBeta (Nat.clog 2 n')
    (branchMaxFactorIncidence n' sys') (branchMaxFactorWidth n' sys')
  set r := ReplacementParams.numGroups n'; set Q := ReplacementParams.numNodes n'
  set R := ReplacementParams.rowBound β' n'
  set q := (sysMaxDegree sys' * (R - 1)) * (sys'.length + 2 * n') / max 1 Q
  obtain ⟨_, hβ'_le⟩ :=
    chooseBeta_le_succ_of_le_mul_clog_pow (by omega) ((le_max_right _ _).trans hn') hb hw
  obtain ⟨c_meas, d_max, hc_meas, hd_max, hT_le⟩ := hT n' sys' hfeas hn16384
  have hr2 : 2 ≤ r := hF.two_le_numGroups; have hR32 : 32 ≤ R := hF.thirtyTwo_le_rowBound
  have hRQ6 : 6 * R ≤ Q := hF.six_mul_rowBound_le_numNodes; have hQ_pos : 1 ≤ Q := by omega
  have hQ_le_n : Q ≤ n' :=
    (Nat.le_mul_of_pos_left Q (by omega : 0 < 2)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < r))).trans hF.var_balance)
  have hr_le_n : r ≤ n' :=
    (Nat.le_self_pow (by omega : 2 ≠ 0) r).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * Q)).trans hF.var_balance)
  have hn_le_enc : n' ≤ (encProd encUnary encSparseSystem (n', sys')).length := by enc_len
  generalize (encProd encUnary encSparseSystem (n', sys')).length = L at hn_le_enc hT_le ⊢
  set S_sp := Cslib.subsetPairCount n' q; set D := ReplacementParams.auxDim n'
  have hS_eq : SubsetPairFold.subsetPairCount n' q = S_sp := SubsetPairFold.subsetPairCount_eq n' q
  set E_nat := S_sp * (2 * D + 1) ^ c_meas * 2 ^ d_max
  have hstep_nat : (r ^ Q + 1) + (Q + 1) * (SubsetPairFold.subsetPairCount n' q + 1) *
      ((2 * r ^ (2 * Q) + 1) ^ c_meas + 1) * (r * (2 ^ d_max + 1) + 1) ≤
      64 * (L + 1) ^ 3 * E_nat := by
    rw [hS_eq, (rfl : r ^ (2 * Q) = D)]
    exact step_prefactor_le ((numGroups_pow_numNodes_le_self (by omega) (by omega)).trans hn_le_enc)
      (hQ_le_n.trans hn_le_enc) (hr_le_n.trans hn_le_enc)
      (hS_eq ▸ SubsetPairFold.subsetPairCount_pos n' q) (Nat.one_le_pow _ _ (by omega))
      Nat.one_le_two_pow
  have hq_real : (q : ℝ) ≤ (c_deg : ℝ) * (n' : ℝ) * ((R : ℝ) / Q) := by
    have hnum : (sysMaxDegree sys' * (R - 1)) * (sys'.length + 2 * n') ≤ c_deg * n' * R :=
      (Nat.mul_le_mul (Nat.mul_le_mul hdeg (Nat.sub_le R 1))
        (by rw [Nat.add_mul]; omega : sys'.length + 2 * n' ≤ (C_inc + 2) * n')).trans_eq
        (by dsimp only [c_deg]; ring)
    have hq_le : q ≤ (c_deg * n' * R) / Q := by
      simpa only [q, Nat.max_eq_right hQ_pos] using Nat.div_le_div_right hnum
    exact ((Nat.cast_le.mpr hq_le).trans Nat.cast_div_le).trans_eq (by push_cast; ring)
  have hE_pow2 := threeTerm_product_le_two_pow hn16384 hβ'_le hF hq_real hc_meas hd_max
  have hT_nat : T (n', sys') ≤ (64 * C_p * (L + 1) ^ (d_p + 3)) * E_nat :=
    (hT_le.trans (Nat.mul_le_mul_right _ hstep_nat)).trans_eq (by rw [pow_add]; ring)
  exact ((Nat.cast_le.mpr hT_nat).trans_eq (by dsimp only [E_nat, S_sp]; push_cast; ring)).trans
    (mul_le_mul_of_nonneg_left hE_pow2 (by positivity))

/-! ### 2. Outer Loop Certificates and Global Polynomial Workspace -/

section LoopCertificates

private theorem poly_apply_le {α : Type} {f Lfn : α → ℕ} {c d L : ℕ}
    (hf : ∀ a, f a ≤ c * (Lfn a + 1) ^ d) {a : α} (hla : Lfn a ≤ L) :
    f a ≤ c * (L + 1) ^ d :=
  (hf a).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hla 1) d))

attribute [local fun_prop] computableInPolyTime_groupEquationsAt

private theorem computableInPolyTime_ctxAddJet
    {α Ctx : Type} {eα : α ↪ List Bool} {eCtx : Ctx ↪ List Bool}
    {J ℓ : Ctx → ℕ} (hJ : PolyT J eCtx encUnary) (hℓ : PolyT ℓ eCtx encUnary) :
    PolyT (fun q : (α × (Ctx × JetRows)) × JetRows =>
      (q.1.2.1, addJet (J q.1.2.1) (ℓ q.1.2.1) q.1.2.2 q.2))
      (encProd (encProd eα (encProd eCtx encIntTable)) encIntTable) (encProd eCtx encIntTable) := by
  have hq1 := fst (encProd eα (encProd eCtx encIntTable)) encIntTable
  have hq2 := snd (encProd eα (encProd eCtx encIntTable)) encIntTable
  have hctx := hq1.snd'.fst'
  exact hctx.prod (computableInPolyTime_addJet (hJ.comp hctx) (hℓ.comp hctx) hq1.snd'.snd' hq2)

private def jetFoldBound (J ℓ bN bM : ℕ) : ℕ :=
  J * (2 * (ℓ * (2 * (bN + (bM + 1)) + 3)) + 1)

private theorem jetFoldl_bound_mono {J ℓ N M bN : ℕ} (hN : N.size ≤ bN) :
    J * (2 * (ℓ * (2 * (N.size + (2 ^ M).size) + 3)) + 1) ≤ jetFoldBound J ℓ bN M := by
  have hM : (2 ^ M).size ≤ M + 1 := by rw [Nat.size_pow]
  unfold jetFoldBound; gcongr

private theorem mul_inner_add_absorb {A B p q ov r : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hr : p + q + ov ≤ r) :
    A * (B * p + q) + ov ≤ A * B * r := by
  have hAB : 1 ≤ A * B := Nat.mul_pos hA hB
  calc A * (B * p + q) + ov
      ≤ A * (B * (p + q)) + A * B * ov :=
        Nat.add_le_add (Nat.mul_le_mul_left A
          ((Nat.add_le_add_left (Nat.le_mul_of_pos_left q hB) _).trans_eq (Nat.mul_add B p q).symm))
          (Nat.le_mul_of_pos_left ov hAB)
    _ = A * B * (p + q + ov) := by ring
    _ ≤ A * B * r := Nat.mul_le_mul_left _ hr

private theorem exists_computableInO_pairPost {α β γ : Type}
    {eα : α ↪ List Bool} {eβ : β ↪ List Bool} {eγ : γ ↪ List Bool}
    {f : α → β} {g : α × β → γ} {A B p q sp : α → ℕ}
    (hf : ComputableInOWithOutput f eα eβ (fun a => A a * (B a * p a + q a)) sp)
    (hsp : PolyBounded (fun a => (eα a).length) sp)
    (hp : PolyBounded (fun a => (eα a).length) p)
    (hq : PolyBounded (fun a => (eα a).length) q)
    (hA : ∀ a, 1 ≤ A a) (hB : ∀ a, 1 ≤ B a)
    (hg : PolyT g (encProd eα eβ) eγ) :
    ∃ P : α → ℕ, PolyBounded (fun a => (eα a).length) P ∧
      ComputableInOWithOutput (fun a => g (a, f a)) eα eγ (fun a => A a * B a * P a) P := by
  let cF : Cert f eα eβ := ⟨_, sp, hf⟩
  obtain ⟨cG, hcG⟩ := NativeCertificate.exists_polynomial hg
  let cId := NativeCertificate.linear (ei := eα) (ComputableInOWithOutput.of_eq fun _ => rfl)
  let cOut := cG.comp (cId.prod cF)
  have hspP : HasPolySpace (cId.prod cF) := hasPolySpace_prod .self hsp
  let P (a : α) : ℕ := p a + q a + ((eα a).length + cG.time (a, f a)) + cOut.space a
  have hP : PolyBounded (fun a => (eα a).length) P := by
    have hGt : PolyBounded (fun a => (eα a).length) (fun a => cG.time (a, f a)) :=
      hcG.1.comp (NativeCertificate.polyBounded_length_of_space hspP)
    have hOs : PolyBounded (fun a => (eα a).length) cOut.space := hasPolySpace_comp hcG.2 hspP
    growth_poly [hGt, hOs]
  refine ⟨P, hP, cOut.computes.mono_le (fun a => ?_) fun _ => Nat.le_add_left _ _⟩
  exact (by dsimp only [cOut, cId, cF, NativeCertificate.comp_time, NativeCertificate.prod_time,
      NativeCertificate.linear_time, Function.comp_apply]; omega :
    cOut.time a ≤ A a * (B a * p a + q a) + ((eα a).length + cG.time (a, f a))).trans
    (mul_inner_add_absorb (hA a) (hB a) (by dsimp only [P]; omega))

private theorem exists_computableInO_guardZero {α : Type} {eα : α ↪ List Bool}
    {p : α → Bool} {f : α → ℕ} {K Pf : α → ℕ}
    (hp : PolyT p eα encBool) (hK : ∀ a, 1 ≤ K a)
    (hf : ComputableInOWithOutput f eα encNat (fun a => K a * Pf a) Pf)
    (hPf : PolyBounded (fun a => (eα a).length) Pf) :
    ∃ P : α → ℕ, PolyBounded (fun a => (eα a).length) P ∧
      ComputableInOWithOutput (fun a => if p a then f a else 0) eα encNat (fun a => K a * P a) P :=
        by
  obtain ⟨cP, hcP⟩ := NativeCertificate.exists_polynomial hp
  let cB := NativeCertificate.branch cP (⟨_, Pf, hf⟩ : Cert f eα encNat)
    (NativeCertificate.const (ei := eα) (em := encNat) 0)
  have hcB_sp : PolyBounded (fun a => (eα a).length) cB.space :=
    ExhaustiveCountFallback.polyBounded_branch_space _ _ _ hcP.2 hPf
      (NativeCertificate.const_isPolynomial 0).2
  let P (a : α) : ℕ := cP.time a + (eα a).length + Pf a + cB.space a
  refine ⟨P, by growth_poly [hcB_sp],
    cB.computes.mono_le (fun a => ?_) fun _ => Nat.le_add_left _ _⟩
  dsimp only [cB]; simp only [NativeCertificate.branch_time, NativeCertificate.const_time]
  split_ifs
  · exact (Nat.add_le_add (Nat.le_mul_of_pos_left _ (hK a)) le_rfl).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by dsimp only [P]; omega))
  · exact (Nat.le_mul_of_pos_left _ (hK a)).trans
      (Nat.mul_le_mul_left _ (by dsimp only [P]; omega))

private def mkMeasCtx (dc : SubsetPairFold.DecodedPair × SubsetStepCtx) : MeasStepCtx :=
  { toStageDims := dc.2.toStageDims, toJetDims := dc.2.toJetDims,
    toNodeScale := dc.2.toNodeScale, toNodeGroupTables := dc.2.toNodeGroupTables,
    indE := dc.1.indE, indU := dc.1.indU, groupEqLists := dc.2.groupEqLists }

private def evalSignedMeasJet (dc : SubsetPairFold.DecodedPair × SubsetStepCtx) : JetRows :=
  let measJet := (MeasurementFold.run measurementStepBody ⟨dc.2.measCount, dc.2.entryCap⟩
    (mkMeasCtx dc, zeroJet dc.2.jetOrder dc.2.precision)).2.acc.2
  if dc.1.negSign then smulJet dc.2.jetOrder dc.2.precision (-1) measJet else measJet

private theorem subsetPairStepBody_eq
    (inp : SubsetPairFold.DecodedPair × (SubsetStepCtx × JetRows)) :
    subsetPairStepBody inp = (inp.2.1, addJet inp.2.1.jetOrder inp.2.1.precision inp.2.2
      (evalSignedMeasJet (inp.1, inp.2.1))) := rfl

private theorem computableInPolyTime_mkMeasCtx :
    PolyT mkMeasCtx (encProd SubsetPairFold.encDecodedPair encSubsetStepCtx) encMeasStepCtx := by
  open scoped SubsetPairFold in fun_prop [mkMeasCtx]

private theorem measFold_run_eq (dc : SubsetPairFold.DecodedPair × SubsetStepCtx) (j : ℕ) :
    (IndexFold.run (MeasurementFold.visit measurementStepBody) j
      ⟨⟨dc.2.measCount, dc.2.entryCap⟩,
        (mkMeasCtx dc, zeroJet dc.2.jetOrder dc.2.precision)⟩).2 =
    ⟨⟨dc.2.measCount, dc.2.entryCap⟩, (mkMeasCtx dc, (List.range j).foldl
      (fun acc i => (evalMeasPayload
        (Cslib.Radix.measurementValues dc.2.measCount dc.2.entryCap i, mkMeasCtx dc)).elim acc
        (fun y => addJet dc.2.jetOrder dc.2.precision acc y))
      (zeroJet dc.2.jetOrder dc.2.precision))⟩ := by
  refine MeasurementFold.StreamAcc.ext (MeasurementFold.prefix_parameters _ _ _ _) ?_
  change (MeasurementFold.runPrefix measurementStepBody ⟨dc.2.measCount, dc.2.entryCap⟩ j
    (mkMeasCtx dc, zeroJet dc.2.jetOrder dc.2.precision)).2.acc = _
  rw [MeasurementFold.prefix_accumulator]
  simp only [measurementStepBody_eq]
  refine Eq.trans ?_ (List.foldl_keep_fst
    (fun (m : MeasStepCtx) (acc : JetRows) (i : ℕ) =>
      (evalMeasPayload (Cslib.Radix.measurementValues dc.2.measCount dc.2.entryCap i, m)).elim acc
        (fun y => addJet m.jetOrder m.precision acc y))
    (mkMeasCtx dc) (List.range j) (zeroJet dc.2.jetOrder dc.2.precision))
  exact congrArg (List.foldl · _ _) (funext₂ fun _ _ => by cases evalMeasPayload _ <;> rfl)

private theorem exists_measVisit_cert
    (cPay : Cert evalMeasPayload (encProd (encList encIntBin) encMeasStepCtx)
      (encSilentOption encIntTable))
    (hcPay_sp : HasPolySpace cPay) :
    let eAcc := encProd encMeasStepCtx encIntTable
    let eOut := MeasurementFold.encStreamAcc eAcc
    let eSt := MeasurementFold.encStreamState eAcc
    ∃ (cVisit : Cert (MeasurementFold.visit measurementStepBody) eSt eOut) (cv dv : ℕ),
      HasPolySpace cVisit ∧
      ∀ st : ℕ × MeasurementFold.StreamAcc (MeasStepCtx × JetRows),
        cVisit.time st ≤
          2 * cPay.time (Cslib.Radix.measurementValues st.2.dim st.2.radius st.1, st.2.acc.1) +
            cv * ((eSt st).length + 1) ^ dv := by
  open scoped MeasurementFold in
  let eWC := encProd (encList encIntBin) encMeasStepCtx
  let eAcc := encProd encMeasStepCtx encIntTable
  let eMIn := MeasurementFold.encCallbackInput eAcc
  have hprojWC : PolyT
      (fun inp : MeasurementFold.CallbackInput (MeasStepCtx × JetRows) =>
        (inp.values, inp.acc.1)) eMIn eWC := by fun_prop
  have hacc := MeasurementFold.encCallbackInput_acc_polyTime eAcc (fst eMIn encIntTable)
  have haddM : PolyT
      (fun q : MeasurementFold.CallbackInput (MeasStepCtx × JetRows) × JetRows =>
        (q.1.acc.1, addJet q.1.acc.1.jetOrder q.1.acc.1.precision q.1.acc.2 q.2))
      (encProd eMIn encIntTable) eAcc :=
    hacc.fst'.prod (computableInPolyTime_addJet (by fun_prop) (by fun_prop)
      hacc.snd' (snd eMIn encIntTable))
  obtain ⟨cProjWC, hcProjWC⟩ := NativeCertificate.exists_polynomial hprojWC
  obtain ⟨cAddM, hcAddM⟩ := NativeCertificate.exists_polynomial haddM
  let cNoM := NativeCertificate.linear (MeasurementFold.encCallbackInput_acc_inO eAcc)
  let cValM := cPay.comp cProjWC; let cbM₀ := NativeCertificate.option cValM cNoM cAddM
  have hcValM_sp : HasPolySpace cValM := hasPolySpace_comp hcPay_sp hcProjWC.2
  have hcbM_sp : HasPolySpace cbM₀ := by
    dsimp only [HasPolySpace, cbM₀, cValM, cNoM, NativeCertificate.option, NativeCertificate.comp,
      NativeCertificate.linear, Function.comp_apply]
    growth_poly [NativeCertificate.polyBounded_optionElim
      (NativeCertificate.polyBounded_length_of_space hcValM_sp) PolyBounded.self hcAddM.2]
  let cbM : Cert measurementStepBody eMIn eAcc :=
    ⟨cbM₀.time, cbM₀.space,
      cbM₀.computes.of_enc_eq fun inp => congrArg eAcc (measurementStepBody_eq inp)⟩
  let hprep := MeasurementFold.prepare_polyTime (encB := eAcc)
  let cPrep := NativeCertificate.ofPolyTime hprep
  have hcPrep : cPrep.IsPolynomial := NativeCertificate.ofPolyTime_isPolynomial hprep
  have hovM_pb : PolyBounded (fun inp => (eMIn inp).length)
      (fun inp => 2 * cProjWC.time inp + (eMIn inp).length +
        (evalMeasPayload (inp.values, inp.acc.1)).elim (eMIn inp).length
          (fun b => cAddM.time (inp, b))) := by
    growth_poly [NativeCertificate.polyBounded_optionElim
      (NativeCertificate.polyBounded_length_of_space hcValM_sp) PolyBounded.self hcAddM.1]
  obtain ⟨cv, dv, hv_le⟩ := ((PolyBounded.self.add hcPrep.1).add
    (hovM_pb.comp hprep.polyBounded_length)).exists_le
  refine ⟨MeasurementFold.visitCertificate cbM, cv, dv,
    hasPolySpace_prod (by exact .self) (hasPolySpace_comp hcbM_sp hcPrep.2), fun st => ?_⟩
  have hov := hv_le st
  simp only [MeasurementFold.visitCertificate, cbM, cbM₀, cValM, cNoM, cPrep,
    NativeCertificate.post_time, NativeCertificate.prod_time, NativeCertificate.comp_time,
    NativeCertificate.linear_time, NativeCertificate.option_time, Function.comp_apply] at hov ⊢
  exact (le_of_eq (by ring)).trans (Nat.add_le_add_left hov _)

private theorem foldl_optAddJet_spec (J ℓ j M : ℕ) (f : ℕ → Option JetRows)
    (hf : ∀ i < j, ∀ y, f i = some y → ∀ j' < J, ∀ u' < ℓ, (rowEntry y j' u').natAbs ≤ M) :
    let res := (List.range j).foldl
      (fun acc i => (f i).elim acc (fun y => addJet J ℓ acc y)) (zeroJet J ℓ)
    IsTableShape J ℓ res ∧ ∀ j' < J, ∀ u' < ℓ, (rowEntry res j' u').natAbs ≤ j * M := by
  induction j with
  | zero =>
    exact ⟨isTableShape_zeroJet J ℓ, fun _ _ _ _ => by
      simp only [List.range_zero, List.foldl_nil, rowEntry_zeroJet, Int.natAbs_zero, Nat.zero_mul,
        le_rfl]⟩
  | succ k ih =>
    obtain ⟨hsh, hbd⟩ := ih fun i hi => hf i (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases hfk : f k with
    | none =>
      exact ⟨hsh, fun j' hj' u' hu' =>
        (hbd j' hj' u' hu').trans (Nat.mul_le_mul_right M (Nat.le_succ k))⟩
    | some y =>
      refine ⟨isTableShape_addJet J ℓ _ y, fun j' hj' u' hu' => ?_⟩
      rw [Option.elim_some, rowEntry_addJet _ _ hj' hu']
      exact (Int.natAbs_add_le _ _).trans
        ((Nat.add_le_add (hbd j' hj' u' hu') (hf k (by omega) y hfk j' hj' u' hu')).trans_eq
          (by ring))

private theorem length_encJetRows_foldl_optAddJet_le {J ℓ j N M : ℕ} {f : ℕ → Option JetRows}
    (hj : j ≤ N)
    (hf : ∀ i < j, ∀ y, f i = some y → ∀ j' < J, ∀ u' < ℓ, (rowEntry y j' u').natAbs ≤ M) :
    (encIntTable ((List.range j).foldl
      (fun acc i => (f i).elim acc (fun y => addJet J ℓ acc y)) (zeroJet J ℓ))).length ≤
      J * (2 * (ℓ * (2 * (N.size + M.size) + 3)) + 1) := by
  obtain ⟨hsh, hbd⟩ := foldl_optAddJet_spec J ℓ j M f hf
  exact CommonCountingAccum.length_encJetRows_le_of_size_le hsh fun j' hj' u' hu' =>
    (Nat.size_le_size ((hbd j' hj' u' hu').trans (Nat.mul_le_mul_right M hj))).trans
      (Nat.size_mul_le N M)

private theorem measFold_encJet_bound
    (co1 do1 : ℕ) (ho1_le : ∀ wc : List ℤ × MeasStepCtx,
      (encSilentOption encIntTable (evalMeasPayload wc)).length ≤
        co1 * ((encProd (encList encIntBin) encMeasStepCtx wc).length + 1) ^ do1)
    (dc : SubsetPairFold.DecodedPair × SubsetStepCtx) {j : ℕ}
    (hj : j ≤ MeasurementFold.count ⟨dc.2.measCount, dc.2.entryCap⟩) :
    let L_wc := 2 * (dc.2.measCount * (2 * (dc.2.entryCap.size + 1) + 1)) +
      2 * (encMeasStepCtx (mkMeasCtx dc)).length + 1
    let B_jet := jetFoldBound dc.2.jetOrder dc.2.precision
      (dc.2.measCount * (dc.2.entryCap.size + 1) + 1) (co1 * (L_wc + 1) ^ do1)
    (MeasurementFold.encStreamAcc (encProd encMeasStepCtx encIntTable)
      (IndexFold.run (MeasurementFold.visit measurementStepBody) j
        ⟨⟨dc.2.measCount, dc.2.entryCap⟩,
          (mkMeasCtx dc, zeroJet dc.2.jetOrder dc.2.precision)⟩).2).length ≤
      2 * (MeasurementFold.encParams ⟨dc.2.measCount, dc.2.entryCap⟩).length +
        2 * (2 * (encMeasStepCtx (mkMeasCtx dc)).length + 2 * B_jet + 1) + 1 := by
  intro L_wc B_jet; rw [measFold_run_eq dc j]
  have hf_le := length_encJetRows_foldl_optAddJet_le (J := dc.2.jetOrder) (ℓ := dc.2.precision)
    (N := MeasurementFold.count ⟨dc.2.measCount, dc.2.entryCap⟩)
    (M := 2 ^ (co1 * (L_wc + 1) ^ do1))
    (f := fun i => evalMeasPayload
      (Cslib.Radix.measurementValues dc.2.measCount dc.2.entryCap i, mkMeasCtx dc))
    hj fun i _ y hy j' _ u' _ => by
      have hw_len := MeasurementFold.length_values_le dc.2.measCount dc.2.entryCap i
      have hwc : (encProd (encList encIntBin) encMeasStepCtx
          (Cslib.Radix.measurementValues dc.2.measCount dc.2.entryCap i, mkMeasCtx dc)).length ≤
          L_wc := by
        enc_len [L_wc]
      have hopt : (encSilentOption encIntTable (some y)).length ≤ co1 * (L_wc + 1) ^ do1 :=
        hy ▸ poly_apply_le ho1_le hwc
      simp only [encSilentOption_some, List.length_cons] at hopt
      exact (Nat.size_le.mp ((CommonCountingAccum.size_natAbs_rowEntry_le_length_encJetRows y j'
        u').trans (by omega : (encIntTable y).length ≤ co1 * (L_wc + 1) ^ do1))).le
  have hN_sz : (MeasurementFold.count ⟨dc.2.measCount, dc.2.entryCap⟩).size ≤
      dc.2.measCount * (dc.2.entryCap.size + 1) + 1 := by
    rw [← Nat.size_eq_bits_len, ← encNat_apply]; exact MeasurementFold.length_count_le _
  have hjet : _ ≤ B_jet := hf_le.trans (jetFoldl_bound_mono hN_sz)
  rw [MeasurementFold.encStreamAcc_apply, MeasurementFold.encStreamAccFields,
    length_encProd (enc₁ := MeasurementFold.encParams), length_encProd (enc₁ := encMeasStepCtx)]
  dsimp only
  exact (Nat.add_le_add_left (Nat.add_le_add_left hjet _) _).trans (by omega)

private theorem exists_computableInO_signedMeasJet :
    ∃ P : SubsetPairFold.DecodedPair × SubsetStepCtx → ℕ,
      PolyBounded (fun dc => (encProd SubsetPairFold.encDecodedPair encSubsetStepCtx dc).length) P ∧
      ComputableInOWithOutput evalSignedMeasJet
        (encProd SubsetPairFold.encDecodedPair encSubsetStepCtx) encIntTable
        (fun dc => ((2 * dc.2.entryCap + 1) ^ dc.2.measCount + 1) *
          (dc.2.numGroups * (2 ^ maxGroupDim dc.2.numVars dc.2.numGroups dc.2.varGroups + 1) + 1) *
            P dc)
        P := by
  obtain ⟨P₁, hP₁_pb, hPay⟩ := exists_computableInO_measPayload
  let eWC := encProd (encList encIntBin) encMeasStepCtx
  let cPay : Cert evalMeasPayload eWC (encSilentOption encIntTable) := ⟨_, P₁, hPay⟩
  let eAcc := encProd encMeasStepCtx encIntTable
  obtain ⟨cVisit, cv, dv, hcVisit_sp, hvisit_t⟩ := exists_measVisit_cert cPay hP₁_pb
  let eDC := encProd SubsetPairFold.encDecodedPair encSubsetStepCtx
  open scoped MeasurementFold in
  have hparDC : PolyT (fun dc : _ × SubsetStepCtx => MeasurementFold.Params.mk dc.2.measCount
      dc.2.entryCap) eDC MeasurementFold.encParams := by fun_prop
  have hJ_dc : PolyT (fun dc : _ × SubsetStepCtx => dc.2.jetOrder) eDC encUnary := by fun_prop
  have hℓ_dc : PolyT (fun dc : _ × SubsetStepCtx => dc.2.precision) eDC encUnary := by fun_prop
  have hinitDC := MeasurementFold.encStreamAcc_mk_polyTime eAcc hparDC
    (computableInPolyTime_mkMeasCtx.prod (computableInPolyTime_zeroJet hJ_dc hℓ_dc))
  have hc_pb := (MeasurementFold.encParams_dim_polyTime hparDC).polyBounded
  have hDsz_pb : PolyBounded (fun dc => (eDC dc).length) (fun dc => dc.2.entryCap.size) :=
    (MeasurementFold.encParams_radius_polyTime hparDC).polyBounded_length.mono
      fun dc => by simp only [encNat_apply, Nat.size_eq_bits_len]; exact le_rfl
  obtain ⟨cp1, dp1, hp1_le⟩ := hP₁_pb.exists_le
  obtain ⟨co1, do1, ho1_le⟩ :=
    (NativeCertificate.polyBounded_length_of_space (c := cPay) hP₁_pb).exists_le
  have hmk_pb := computableInPolyTime_mkMeasCtx.polyBounded_length
  let L_wc (dc : SubsetPairFold.DecodedPair × SubsetStepCtx) :=
    2 * (dc.2.measCount * (2 * (dc.2.entryCap.size + 1) + 1)) +
      2 * (encMeasStepCtx (mkMeasCtx dc)).length + 1
  let P_pay (dc : SubsetPairFold.DecodedPair × SubsetStepCtx) := cp1 * (L_wc dc + 1) ^ dp1
  let B_outer (dc : SubsetPairFold.DecodedPair × SubsetStepCtx) :=
    2 * (MeasurementFold.encParams ⟨dc.2.measCount, dc.2.entryCap⟩).length +
      2 * (2 * (encMeasStepCtx (mkMeasCtx dc)).length +
        2 * jetFoldBound dc.2.jetOrder dc.2.precision
          (dc.2.measCount * (dc.2.entryCap.size + 1) + 1) (co1 * (L_wc dc + 1) ^ do1) + 1) + 1
  have hBout_pb : PolyBounded (fun dc => (eDC dc).length) B_outer := by growth_poly
  let cCnt := MeasurementFold.clock.comp (.ofPolyTime hparDC)
  have hcCnt := NativeCertificate.comp_isPolynomial _ _ MeasurementFold.clock_isPolynomial
    (NativeCertificate.ofPolyTime_isPolynomial hparDC)
  obtain ⟨P_loop, hPloop_pb, hloop⟩ := computableInO_snd_indexFold_polyOverhead cCnt
    (.ofPolyTime hinitDC) cVisit hcCnt (NativeCertificate.ofPolyTime_isPolynomial hinitDC)
    hcVisit_sp hBout_pb (fun dc _ hj => measFold_encJet_bound co1 do1 ho1_le dc hj)
    (fun dc =>
      (dc.2.numGroups * (2 ^ maxGroupDim dc.2.numVars dc.2.numGroups dc.2.varGroups + 1) + 1) *
        (2 * P_pay dc)) cv dv fun dc j _ => by
      set st := IndexFold.run (MeasurementFold.visit measurementStepBody) j
        ⟨⟨dc.2.measCount, dc.2.entryCap⟩,
          (mkMeasCtx dc, zeroJet dc.2.jetOrder dc.2.precision)⟩
      have hw_len := MeasurementFold.length_values_le dc.2.measCount dc.2.entryCap j
      have hwc_eq : (Cslib.Radix.measurementValues st.2.dim st.2.radius st.1, st.2.acc.1) =
          (Cslib.Radix.measurementValues dc.2.measCount dc.2.entryCap j, mkMeasCtx dc) := by
        rw [IndexFold.run_index, measFold_run_eq dc j]
      have hwc_len : (eWC (Cslib.Radix.measurementValues dc.2.measCount dc.2.entryCap j,
          mkMeasCtx dc)).length ≤ L_wc dc := by enc_len [eWC, L_wc]
      have hpay_t : 2 * cPay.time (Cslib.Radix.measurementValues dc.2.measCount dc.2.entryCap j,
          mkMeasCtx dc) ≤
          (dc.2.numGroups * (2 ^ maxGroupDim dc.2.numVars dc.2.numGroups dc.2.varGroups + 1) + 1) *
            (2 * P_pay dc) :=
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (poly_apply_le hp1_le hwc_len))).trans_eq
          (Nat.mul_left_comm _ _ _)
      exact (hvisit_t st).trans (Nat.add_le_add_right (hwc_eq ▸ hpay_t) _)
  let cMeasJet := NativeCertificate.snd
    ((⟨_, _, hloop⟩ : Cert _ eDC (MeasurementFold.encStreamAcc eAcc)).post
      (MeasurementFold.encStreamAcc_acc_inO eAcc))
  have hsign : PolyT
      (fun p : (SubsetPairFold.DecodedPair × SubsetStepCtx) × JetRows =>
        if p.1.1.negSign then smulJet p.1.2.jetOrder p.1.2.precision (-1) p.2 else p.2)
      (encProd eDC encIntTable) encIntTable := by
    have hp1 := fst eDC encIntTable; have hp2 := snd eDC encIntTable
    have hodd := SubsetPairFold.encDecodedPair_negSign_polyTime hp1.fst'
    exact hodd.ite' (computableInPolyTime_smulJet (hJ_dc.comp hp1)
      (hℓ_dc.comp hp1) (const (-1)) hp2) hp2
  exact exists_computableInO_pairPost (eα := eDC)
    (A := fun dc => (2 * dc.2.entryCap + 1) ^ dc.2.measCount + 1)
    (B := fun dc => dc.2.numGroups *
      (2 ^ maxGroupDim dc.2.numVars dc.2.numGroups dc.2.varGroups + 1) + 1)
    (p := fun dc => 2 * P_pay dc) (q := P_loop)
    cMeasJet.computes hPloop_pb (by growth_poly) hPloop_pb
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) hsign

private theorem length_unrankSubsetPair_le (n q i : ℕ) :
    (SubsetPairFold.encDecodedPair (SubsetPairFold.unrankSubsetPair n q i)).length ≤
      6 * n + 7 := by
  enc_len [SubsetPairFold.encDecodedPair_apply, SubsetPairFold.encDecodedPairFields,
    SubsetPairFold.length_fst_unrankSubsetPair, SubsetPairFold.length_snd_unrankSubsetPair]

private theorem subsetPairFold_runPrefix_eq (qs : ℕ × SubsetStepCtx) (j : ℕ) :
    (SubsetPairFold.runPrefix subsetPairStepBody qs.2.numVars qs.1 j
      (qs.2, zeroJet qs.2.jetOrder qs.2.precision)).2.acc =
    (qs.2, (List.range j).foldl (fun acc i =>
      addJet qs.2.jetOrder qs.2.precision acc
        (evalSignedMeasJet (SubsetPairFold.unrankSubsetPair qs.2.numVars qs.1 i, qs.2)))
      (zeroJet qs.2.jetOrder qs.2.precision)) := by
  rw [SubsetPairFold.runPrefix_acc]; simp only [subsetPairStepBody_eq]
  exact List.foldl_keep_fst (fun (s : SubsetStepCtx) (acc : JetRows) (i : ℕ) =>
    addJet s.jetOrder s.precision acc
      (evalSignedMeasJet (SubsetPairFold.unrankSubsetPair qs.2.numVars qs.1 i, s)))
    qs.2 (List.range j) (zeroJet qs.2.jetOrder qs.2.precision)

private theorem exists_subsetPairStep_cert
    (cSignM : Cert evalSignedMeasJet
      (encProd SubsetPairFold.encDecodedPair encSubsetStepCtx) encIntTable)
    (hcSignM_sp : HasPolySpace cSignM) :
    let eSubAcc := encProd encSubsetStepCtx encIntTable
    let eSubIn := encProd SubsetPairFold.encDecodedPair eSubAcc
    ∃ (cbSub : Cert subsetPairStepBody eSubIn eSubAcc) (co do_ cs ds : ℕ),
      (∀ inp, cbSub.time inp ≤
        cSignM.time (inp.1, inp.2.1) + co * ((eSubIn inp).length + 1) ^ do_) ∧
      ∀ inp, cbSub.space inp ≤ cs * ((eSubIn inp).length + 1) ^ ds := by
  let eDC := encProd SubsetPairFold.encDecodedPair encSubsetStepCtx
  let eSubAcc := encProd encSubsetStepCtx encIntTable
  let eSubIn := encProd SubsetPairFold.encDecodedPair eSubAcc
  have hprojDC : PolyT
      (fun inp : SubsetPairFold.DecodedPair × (SubsetStepCtx × JetRows) => (inp.1, inp.2.1))
      eSubIn eDC := (fst _ eSubAcc).prod (snd _ eSubAcc).fst'
  have haddSub : PolyT
      (fun q : (SubsetPairFold.DecodedPair × (SubsetStepCtx × JetRows)) × JetRows =>
        (q.1.2.1, addJet q.1.2.1.jetOrder q.1.2.1.precision q.1.2.2 q.2))
      (encProd eSubIn encIntTable) eSubAcc :=
    computableInPolyTime_ctxAddJet (J := fun c : SubsetStepCtx => c.jetOrder)
      (ℓ := fun c : SubsetStepCtx => c.precision) (by fun_prop) (by fun_prop)
  obtain ⟨cProjDC, hcProjDC⟩ := NativeCertificate.exists_polynomial hprojDC
  obtain ⟨cAddSub, hcAddSub⟩ := NativeCertificate.exists_polynomial haddSub
  let cIdSub := NativeCertificate.linear (ei := eSubIn) (ComputableInOWithOutput.of_eq fun _ => rfl)
  let cbSub₀ := cAddSub.comp (cIdSub.prod (cSignM.comp cProjDC))
  have hspSubP : HasPolySpace (cIdSub.prod (cSignM.comp cProjDC)) :=
    hasPolySpace_prod .self (hasPolySpace_comp hcSignM_sp hcProjDC.2)
  obtain ⟨co, do_, ho_le⟩ := ((PolyBounded.self.add hcProjDC.1).add
    (hcAddSub.1.comp (NativeCertificate.polyBounded_length_of_space hspSubP))).exists_le
  obtain ⟨cs, ds, hs_le⟩ := (hasPolySpace_comp hcAddSub.2 hspSubP).exists_le
  refine ⟨⟨cbSub₀.time, cbSub₀.space,
    cbSub₀.computes.of_enc_eq fun inp => congrArg eSubAcc (subsetPairStepBody_eq inp)⟩,
    co, do_, cs, ds, fun inp => ?_, hs_le⟩
  have hov := ho_le inp
  simp only [cbSub₀, cIdSub, eSubIn, eSubAcc, NativeCertificate.comp_time,
    NativeCertificate.prod_time, NativeCertificate.linear_time, Function.comp_apply] at hov ⊢
  omega

private theorem subsetPairFold_encJet_bound (qs : ℕ × SubsetStepCtx) {M j : ℕ}
    (hj : j ≤ SubsetPairFold.subsetPairCount qs.2.numVars qs.1)
    (hrow : ∀ i < SubsetPairFold.subsetPairCount qs.2.numVars qs.1, ∀ j' u',
      (rowEntry (evalSignedMeasJet (SubsetPairFold.unrankSubsetPair qs.2.numVars qs.1 i,
        qs.2)) j' u').natAbs ≤ 2 ^ M) :
    (encProd encSubsetStepCtx encIntTable (SubsetPairFold.runPrefix subsetPairStepBody
      qs.2.numVars qs.1 j (qs.2, zeroJet qs.2.jetOrder qs.2.precision)).2.acc).length ≤
      2 * (encSubsetStepCtx qs.2).length +
        2 * jetFoldBound qs.2.jetOrder qs.2.precision (2 * qs.2.numVars + 1) M + 1 := by
  rw [subsetPairFold_runPrefix_eq qs j]
  have hf_le := length_encJetRows_foldl_optAddJet_le (J := qs.2.jetOrder) (ℓ := qs.2.precision)
    (N := SubsetPairFold.subsetPairCount qs.2.numVars qs.1) (M := 2 ^ M)
    (f := fun i =>
      some (evalSignedMeasJet (SubsetPairFold.unrankSubsetPair qs.2.numVars qs.1 i, qs.2)))
    hj fun i hi y hy j' _ u' _ => by cases hy; exact hrow i (hi.trans_le hj) j' u'
  have hN_sz : (SubsetPairFold.subsetPairCount qs.2.numVars qs.1).size ≤ 2 * qs.2.numVars + 1 := by
    rw [← Nat.size_eq_bits_len, ← encNat_apply]
    exact SubsetPairFold.length_encNat_subsetPairCount_le _ _
  have hjet := hf_le.trans (jetFoldl_bound_mono hN_sz)
  simp only [Option.elim_some] at hjet
  rw [length_encProd (enc₁ := encSubsetStepCtx)]; dsimp only
  exact (Nat.add_le_add_left hjet _).trans (by omega)

private theorem exists_computableInO_nodeJet :
    ∃ P : ℕ × SubsetStepCtx → ℕ,
      PolyBounded (fun qs => (encProd encUnary encSubsetStepCtx qs).length) P ∧
      ComputableInOWithOutput
        (fun qs : ℕ × SubsetStepCtx =>
          (SubsetPairFold.run subsetPairStepBody qs.2.numVars qs.1
            (qs.2, zeroJet qs.2.jetOrder qs.2.precision)).2)
        (encProd encUnary encSubsetStepCtx) encIntTable
        (fun qs => (SubsetPairFold.subsetPairCount qs.2.numVars qs.1 + 1) *
          ((2 * qs.2.entryCap + 1) ^ qs.2.measCount + 1) *
          (qs.2.numGroups * (2 ^ maxGroupDim qs.2.numVars qs.2.numGroups qs.2.varGroups + 1) + 1) *
            P qs)
        P := by
  obtain ⟨P₂, hP₂_pb, hSignM⟩ := exists_computableInO_signedMeasJet
  let eDC := encProd SubsetPairFold.encDecodedPair encSubsetStepCtx
  let cSignM : Cert evalSignedMeasJet eDC encIntTable := ⟨_, P₂, hSignM⟩
  obtain ⟨cbSub, co, do_, cs, ds, hcb_t, hcb_s⟩ := exists_subsetPairStep_cert cSignM hP₂_pb
  let eQS := encProd encUnary encSubsetStepCtx
  have hn_qs : PolyT (fun qs : ℕ × SubsetStepCtx => qs.2.numVars) eQS encUnary := by fun_prop
  have hq_qs : PolyT (fun qs : ℕ × SubsetStepCtx => qs.1) eQS encUnary :=
    fst encUnary encSubsetStepCtx
  have hJ_qs : PolyT (fun qs : ℕ × SubsetStepCtx => qs.2.jetOrder) eQS encUnary := by fun_prop
  have hℓ_qs : PolyT (fun qs : ℕ × SubsetStepCtx => qs.2.precision) eQS encUnary := by fun_prop
  have hinitQS := (snd encUnary encSubsetStepCtx).prod (computableInPolyTime_zeroJet hJ_qs hℓ_qs)
  have hctx_pb := (snd encUnary encSubsetStepCtx).polyBounded_length
  let L_dc (qs : ℕ × SubsetStepCtx) :=
    2 * (6 * qs.2.numVars + 7) + 2 * (encSubsetStepCtx qs.2).length + 1
  have hLdc_pb : PolyBounded (fun qs => (eQS qs).length) L_dc := by growth_poly
  obtain ⟨M_entry, hM_pb, hM_le⟩ := exists_natAbs_rowEntry_le_two_pow
    (NativeCertificate.polyBounded_length_of_space (c := cSignM) hP₂_pb) hLdc_pb
  obtain ⟨cp2, dp2, hp2_le⟩ := hP₂_pb.exists_le
  let P_sm (qs : ℕ × SubsetStepCtx) := cp2 * (L_dc qs + 1) ^ dp2
  let B_sub (qs : ℕ × SubsetStepCtx) := 2 * (encSubsetStepCtx qs.2).length +
    2 * jetFoldBound qs.2.jetOrder qs.2.precision (2 * qs.2.numVars + 1) (M_entry qs) + 1
  have hBsub_pb : PolyBounded (fun qs => (eQS qs).length) B_sub := by growth_poly
  have hdp_len (qs : ℕ × SubsetStepCtx) (i : ℕ) :
      (eDC (SubsetPairFold.unrankSubsetPair qs.2.numVars qs.1 i, qs.2)).length ≤ L_dc qs := by
    have hdp := length_unrankSubsetPair_le qs.2.numVars qs.1 i
    dsimp only [eDC, L_dc]; rw [length_encProd]; dsimp only; omega
  have hB (qs : ℕ × SubsetStepCtx) (j : ℕ)
      (hj : j ≤ SubsetPairFold.subsetPairCount qs.2.numVars qs.1) :
      (encProd encSubsetStepCtx encIntTable (SubsetPairFold.runPrefix subsetPairStepBody
        qs.2.numVars qs.1 j (qs.2, zeroJet qs.2.jetOrder qs.2.precision)).2.acc).length ≤
        B_sub qs :=
    subsetPairFold_encJet_bound qs hj fun i _ j' u' => hM_le qs _ (hdp_len qs i) j' u'
  let L_sub (qs : ℕ × SubsetStepCtx) := 2 * (6 * qs.2.numVars + 7) + 2 * B_sub qs + 1
  let Q_sub (qs : ℕ × SubsetStepCtx) := cs * (L_sub qs + 1) ^ ds
  have hQsub_pb : PolyBounded (fun qs => (eQS qs).length) Q_sub := by growth_poly
  let Ov_sub (qs : ℕ × SubsetStepCtx) := co * (L_sub qs + 1) ^ do_
  obtain ⟨cn, hcn⟩ := NativeCertificate.exists_polynomial hn_qs
  obtain ⟨cq, hcq⟩ := NativeCertificate.exists_polynomial hq_qs
  obtain ⟨ci, hci⟩ := NativeCertificate.exists_polynomial hinitQS
  let R_sub (qs : ℕ × SubsetStepCtx) := ((2 * qs.2.entryCap + 1) ^ qs.2.measCount + 1) *
    (qs.2.numGroups * (2 ^ maxGroupDim qs.2.numVars qs.2.numGroups qs.2.varGroups + 1) + 1) *
    P_sm qs + Ov_sub qs
  have hinp_len (qs : ℕ × SubsetStepCtx) (j : ℕ)
      (hj : j ≤ SubsetPairFold.subsetPairCount qs.2.numVars qs.1) :
      (encProd SubsetPairFold.encDecodedPair (encProd encSubsetStepCtx encIntTable)
        (SubsetPairFold.unrankSubsetPair qs.2.numVars qs.1 j,
          (SubsetPairFold.runPrefix subsetPairStepBody qs.2.numVars qs.1 j
            (qs.2, zeroJet qs.2.jetOrder qs.2.precision)).2.acc)).length ≤ L_sub qs := by
    have hdp := length_unrankSubsetPair_le qs.2.numVars qs.1 j; have hb := hB qs j hj
    dsimp only [L_sub]; rw [length_encProd]; dsimp only; omega
  have hsp_run := SubsetPairFold.computableInO cn cq ci cbSub R_sub Q_sub B_sub
    (fun qs j hj => by
      refine (hcb_t _).trans
        (Nat.add_le_add ?_ (poly_apply_le (fun _ => le_rfl) (hinp_len qs j hj)))
      dsimp only [cSignM]
      rw [congrArg Prod.fst (subsetPairFold_runPrefix_eq qs j)]
      exact Nat.mul_le_mul_left _ (poly_apply_le hp2_le (hdp_len qs j)))
    (fun qs j hj => (hcb_s _).trans (poly_apply_le (fun _ => le_rfl) (hinp_len qs j hj))) hB
  have hS_pb :=
    SubsetPairFold.polyBounded_space_of_polyBounded cn cq ci hcn hcq hci hBsub_pb hQsub_pb
  let cSubRun : Cert _ eQS (encProd encSubsetStepCtx encIntTable) := ⟨_, _, hsp_run⟩
  let hd_ov (qs : ℕ × SubsetStepCtx) := SubsetPairFold.decodeOverhead (qs.2.numVars + qs.1)
  have hhd_pb : PolyBounded (fun qs => (eQS qs).length) hd_ov := hS_pb.mono fun qs => by
    dsimp only [hd_ov]; omega
  let P_out (qs : ℕ × SubsetStepCtx) := P_sm qs + Ov_sub qs + hd_ov qs + B_sub qs +
    ((eQS qs).length + cn.time qs + cq.time qs + ci.time qs + hd_ov qs) +
    (NativeCertificate.snd cSubRun).space qs
  refine ⟨P_out,
    by growth_poly [hS_pb],
    (NativeCertificate.snd cSubRun).computes.mono_le (fun qs => ?_) fun _ => Nat.le_add_left _ _⟩
  clear_value L_dc P_sm B_sub L_sub Q_sub Ov_sub
  set S_cnt := SubsetPairFold.subsetPairCount qs.2.numVars qs.1 + 1
  set M_cnt := (2 * qs.2.entryCap + 1) ^ qs.2.measCount + 1
  set G_cnt := qs.2.numGroups * (2 ^ maxGroupDim qs.2.numVars qs.2.numGroups qs.2.varGroups + 1) + 1
  have hstep := mul_inner_add_absorb (A := S_cnt) (B := M_cnt * G_cnt)
    (p := P_sm qs) (q := hd_ov qs + B_sub qs + Ov_sub qs)
    (ov := (eQS qs).length + cn.time qs + cq.time qs + ci.time qs + hd_ov qs)
    (r := P_out qs) (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (by dsimp only [P_out]; omega)
  dsimp only [NativeCertificate.snd_time, cSubRun, R_sub, hd_ov] at hstep ⊢
  exact (le_of_eq (by dsimp only [S_cnt, M_cnt, G_cnt]; ring)).trans
    (hstep.trans_eq (by dsimp only [S_cnt, M_cnt, G_cnt]; ring))

private def branchQ_u (inp : BranchEvalInput) : ℕ := min inp.numVars inp.numNodes
private def branchR_u (inp : BranchEvalInput) : ℕ := min inp.numVars inp.rowBound
private def branchr_u (inp : BranchEvalInput) : ℕ := min inp.numVars inp.numGroups
private def branchA₀_u (inp : BranchEvalInput) : ℕ := min (inp.numVars + 1) inp.intervalStart
private def branchD_cap (inp : BranchEvalInput) : ℕ :=
  min inp.numVars (branchr_u inp ^ (2 * branchQ_u inp))
private def branchTruncQ (inp : BranchEvalInput) : ℕ :=
  (inp.maxDegree * (branchR_u inp - 1)) * (inp.equations.length + 2 * inp.numVars) /
    max 1 (branchQ_u inp)
private def branchAugScopes (inp : BranchEvalInput) : List (List ℕ) :=
  withNeutralScopesList (inp.equations.map equationVars) inp.numVars

private theorem computableInPolyTime_branchClamped :
    PolyT (fun inp : BranchEvalInput => inp.numVars) encBranchEvalInput encUnary ∧
    PolyT (fun inp : BranchEvalInput => inp.maxDegree) encBranchEvalInput encUnary ∧
    PolyT BranchEvalInput.equations encBranchEvalInput encSparseSystem ∧
    PolyT branchQ_u encBranchEvalInput encUnary ∧
    PolyT branchR_u encBranchEvalInput encUnary ∧
    PolyT branchr_u encBranchEvalInput encUnary ∧
    PolyT branchA₀_u encBranchEvalInput encUnary ∧
    PolyT branchD_cap encBranchEvalInput encUnary ∧
    PolyT branchTruncQ encBranchEvalInput encUnary ∧
    PolyT branchAugScopes encBranchEvalInput (encList (encList encNat)) := by
  have hdims := encBranchEvalInput_toBranchEvalDims_polyTime (id' (encIn := encBranchEvalInput))
  have hn' := encBranchEvalDims_numVars_polyTime hdims
  have hk' := encBranchEvalDims_maxDegree_polyTime hdims
  have heqs := encBranchEvalInput_equations_polyTime (id' (encIn := encBranchEvalInput))
  have hdes := encBranchEvalInput_toBranchEvalDesign_polyTime (id' (encIn := encBranchEvalInput))
  have hQu := binary_min_unary' hn' (encBranchEvalDesign_numNodes_polyTime hdes)
  have hRu := binary_min_unary' hn' (encBranchEvalDesign_rowBound_polyTime hdes)
  have hru := binary_min_unary' hn' (encBranchEvalDesign_numGroups_polyTime hdes)
  have hA₀u : PolyT branchA₀_u _ _ :=
    binary_min_unary' (unary_add' hn' (const 1)) (encBranchEvalDesign_intervalStart_polyTime hdes)
  have hDcap : PolyT branchD_cap _ _ :=
    binary_min_unary' hn' (binary_pow' (unary_to_binary.comp hru) (unary_mul' (const 2) hQu))
  have hnum := unary_mul' (unary_mul' hk' (unary_sub' hRu (const 1)))
    (unary_add' ((length_list (encList (encList encNat))).comp heqs) (unary_mul' (const 2) hn'))
  have hdiv : PolyT branchTruncQ _ _ := binary_div' (unary_to_binary.comp hnum)
    (unary_to_binary.comp (unary_max.comp ((const 1).prod hQu)))
  have hq : PolyT branchTruncQ _ _ := (binary_min_unary' hnum hdiv).of_enc_eq fun _ =>
    congrArg encUnary (Nat.min_eq_right (Nat.div_le_self _ _)).symm
  exact ⟨hn', hk', heqs, hQu, hRu, hru, hA₀u, hDcap, hq, by polytime [branchAugScopes]⟩

private def prepScheduleParams (inp : BranchEvalInput) : BalancedSchedules.ScheduleParams :=
  let aug := branchAugScopes inp
  { numVars := inp.numVars, numFactors := aug.length, wordLen := branchQ_u inp,
    alphabetSize := branchr_u inp, degreeCap := inp.factorIncidence + inp.factorWidth,
    edges := scopeIncidencesList inp.numVars aug }

/-- Private stage-input record `(inp, data)` passed from schedule construction into design-stage
evaluation and finalization, avoiding `.1.1`/`.1.2` projection chains. -/
private structure DesignStageIn where
  /-- Branch evaluation input parameters and equations. -/
  inp : BranchEvalInput
  /-- Replacement-design tables constructed from the balanced schedule. -/
  data : ReplacementDesignData

/-- Private right-nested encoding of `DesignStageIn` (`inp`, `data`), bit-for-bit identical to
`encProd encBranchEvalInput encReplacementDesignData`. -/
private enc_structure encDesignStageIn : DesignStageIn where
  inp : encBranchEvalInput,
  data : encReplacementDesignData

/-- Private per-node evaluation context `(inp, data, eqRowTables)` passed into `mkNodeSubIn`,
replacing depth-3 `.1.1.1`/`.1.1.2`/`.1.2` projection chains. -/
private structure NodeSubCtx where
  /-- Branch evaluation input parameters and equations. -/
  inp : BranchEvalInput
  /-- Replacement-design tables constructed from the balanced schedule. -/
  data : ReplacementDesignData
  /-- Precomputed per-equation measurement row tables. -/
  eqRowTables : List (List (List (List ℤ)))

/-- Private right-nested encoding of `NodeSubCtx` (`inp`, `data`, `eqRowTables`). -/
private enc_structure encNodeSubCtx : NodeSubCtx where
  inp : encBranchEvalInput,
  data : encReplacementDesignData,
  eqRowTables : (encList (encList (encList (encList encIntBin))))

private def mkDesignFromScheds (p : BranchEvalInput × (List (List ℕ) × List (List ℕ))) :
    DesignStageIn :=
  ⟨p.1, buildReplacementDesignData p.1.numVars (branchD_cap p.1) (branchQ_u p.1) (branchr_u p.1)
    (branchA₀_u p.1) (branchR_u p.1) (branchAugScopes p.1) p.2.1 p.2.2⟩

private def mkDesignPair (inp : BranchEvalInput) : DesignStageIn :=
  let p := prepScheduleParams inp
  mkDesignFromScheds (inp,
    BalancedSchedules.constructBalancedSchedules p.numVars p.numFactors p.wordLen
      p.alphabetSize p.degreeCap p.edges)

private theorem exists_computableInO_mkDesignPair :
    ∃ P : BranchEvalInput → ℕ, PolyBounded (fun inp => (encBranchEvalInput inp).length) P ∧
      ComputableInOWithOutput mkDesignPair encBranchEvalInput encDesignStageIn
        (fun inp => (branchr_u inp ^ branchQ_u inp + 1) * P inp) P := by
  obtain ⟨hn', _, _, hQu, hRu, hru, hA₀u, hDcap, _, haug⟩ := computableInPolyTime_branchClamped
  have hprep : PolyT prepScheduleParams encBranchEvalInput BalancedSchedules.encScheduleParams :=
    BalancedSchedules.encScheduleParams_mk_polyTime
      (BalancedSchedules.encScheduleDims_mk_polyTime hn' ((length_list _).comp haug) hQu)
      (BalancedSchedules.encLabelBounds_mk_polyTime (unary_to_binary.comp hru)
        (binary_add' (by fun_prop) (by fun_prop)))
      (computableInPolyTime_scopeIncidencesList hn' haug)
  let eSchOut := encProd (encList (encList encNat)) (encList (encList encNat))
  have hbuild : PolyT mkDesignFromScheds (encProd encBranchEvalInput eSchOut) encDesignStageIn := by
    have hp1 : PolyT Prod.fst (encProd encBranchEvalInput eSchOut) encBranchEvalInput :=
      fst encBranchEvalInput eSchOut
    have hp2' := snd encBranchEvalInput eSchOut
    exact encDesignStageIn_mk_polyTime hp1 (computableInPolyTime_buildReplacementDesignData
      (hn'.comp hp1) (hDcap.comp hp1) (hQu.comp hp1) (hru.comp hp1) (hA₀u.comp hp1)
      (hRu.comp hp1) (haug.comp hp1) hp2'.fst' hp2'.snd')
  let cSched := BalancedSchedules.constructBalancedSchedulesCertificate
  obtain ⟨poly, hpoly, _, hB⟩ := BalancedSchedules.constructBalancedSchedulesCertificate_bounds
  obtain ⟨cPrep, hcPrep⟩ := NativeCertificate.exists_polynomial hprep
  have hcS := hasPolySpace_comp ((PolyBounded.of_polynomiallyBounded _ hpoly).mono
    fun p => (hB p).2) hcPrep.2
  have hpoly_pb : PolyBounded (fun inp => (encBranchEvalInput inp).length)
      (fun inp => poly (BalancedSchedules.encScheduleParams (prepScheduleParams inp)).length) :=
    (PolyBounded.of_polynomiallyBounded _ hpoly).comp hprep.polyBounded_length
  let cMid := cSched.comp cPrep
  have hmid : ComputableInOWithOutput (fun inp => let p := prepScheduleParams inp
      BalancedSchedules.constructBalancedSchedules p.numVars p.numFactors p.wordLen
        p.alphabetSize p.degreeCap p.edges)
      encBranchEvalInput eSchOut (fun inp => (branchr_u inp ^ branchQ_u inp + 1) *
        (1 * poly (BalancedSchedules.encScheduleParams (prepScheduleParams inp)).length +
          cPrep.time inp)) cMid.space :=
    cMid.computes.mono_le (fun inp => by
      rw [one_mul, Nat.mul_add, Nat.add_comm]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
        (hB (prepScheduleParams inp)).1)
      fun _ => le_rfl
  obtain ⟨P, hP, hcomp⟩ := exists_computableInO_pairPost hmid hcS hpoly_pb hcPrep.1
    (fun _ => Nat.succ_pos _) (fun _ => le_rfl) hbuild
  exact ⟨P, hP, (hcomp.of_enc_eq fun _ => rfl).mono_le
    (fun _ => Nat.mul_le_mul_right _ (mul_one _).le) fun _ => le_rfl⟩

private def mkNodeSubIn (p : NodeSubCtx × ℕ) : ℕ × SubsetStepCtx :=
  let inp := p.1.inp; let data := p.1.data; let eqRowTables := p.1.eqRowTables; let t := p.2
  let n' := inp.numVars; let k' := inp.maxDegree; let eqs' := inp.equations
  let r_u := branchr_u inp; let D_cap := branchD_cap inp; let q := branchTruncQ inp
  let m_rows := data.measurementMatrix.length
  let c_meas := min (4 * (n' + 1) * (eqs'.length * n' + n' + 1)) (r_u * m_rows)
  let grpEqLists := (List.range r_u).map fun g =>
    groupEquationsAt eqs' data.factorGroups eqRowTables t g
  (q, { numVars := n', numGroups := r_u, measRows := m_rows,
        measCount := c_meas, entryCap := D_cap,
        jetOrder := q + 1, precision := n' + 1, maxDegree := k',
        node := (t : ℤ) + 1, denom := data.denom,
        varGroups := data.varGroups.getD t [],
        groupMeasMatrices := data.groupMeasurementMatrices.getD t [],
        groupEqLists := grpEqLists })

private def finalizeDesignStage (p : DesignStageIn × List JetRows) : ℕ :=
  let inp := p.1.inp; let data := p.1.data; let n' := inp.numVars; let ℓ := n' + 1
  let nodes : List ℤ := (List.range (branchQ_u inp)).map fun (t : ℕ) => ((t : ℤ) + 1)
  let Ω : ℤ := ((data.denom ^ inp.maxDegree) ^ (2 * ℓ - 1)) ^ inp.equations.length
  let recCount :=
    CommonCountingAccum.recoverOuterJetSumModPowTwo nodes (branchTruncQ inp + 1) ℓ Ω p.2
  min (2 ^ n') recCount.toNat

private def evalDesignStageCore (idPair : DesignStageIn) : ℕ :=
  let eqRowTables := buildEqRowTables idPair.inp.numVars idPair.inp.equations idPair.data
  let nodeJets := (List.range (branchQ_u idPair.inp)).map fun t =>
    let qs := mkNodeSubIn (⟨idPair.inp, idPair.data, eqRowTables⟩, t)
    (SubsetPairFold.run subsetPairStepBody qs.2.numVars qs.1
      (qs.2, zeroJet qs.2.jetOrder qs.2.precision)).2
  finalizeDesignStage (idPair, nodeJets)

private def evalDesignStage (idPair : DesignStageIn) : ℕ :=
  if validDesignShape idPair.inp.numVars (branchr_u idPair.inp) idPair.inp.equations.length
      idPair.data then
    evalDesignStageCore idPair
  else 0

private def branchCMeas (inp : BranchEvalInput) (m_rows : ℕ) : ℕ :=
  min (4 * (inp.numVars + 1) * (inp.equations.length * inp.numVars + inp.numVars + 1))
    (branchr_u inp * m_rows)

private def designNodeFactor (idPair : DesignStageIn) : ℕ :=
  let n' := idPair.inp.numVars; let r_u := branchr_u idPair.inp
  (SubsetPairFold.subsetPairCount n' (branchTruncQ idPair.inp) + 1) *
    ((2 * branchD_cap idPair.inp + 1) ^
      branchCMeas idPair.inp idPair.data.measurementMatrix.length + 1) *
    (r_u * (2 ^ maxAllGroupDim n' (branchQ_u idPair.inp) r_u idPair.data.varGroups + 1) + 1)

private theorem computableInPolyTime_mkNodeSubIn :
    PolyT mkNodeSubIn (encProd encNodeSubCtx encUnary) (encProd encUnary encSubsetStepCtx) := by
  obtain ⟨_, _, _, _, _, hru, _, hDcap, hq, _⟩ := computableInPolyTime_branchClamped
  polytime [mkNodeSubIn]

private theorem computableInPolyTime_finalizeDesignStage :
    PolyT finalizeDesignStage (encProd encDesignStageIn (encList encIntTable)) encNat := by
  obtain ⟨_, _, _, hQu, _, _, _, _, hq, _⟩ := computableInPolyTime_branchClamped
  let eF := encProd encDesignStageIn (encList encIntTable)
  have hQu' := hQu.comp (encDesignStageIn_inp_polyTime (fst encDesignStageIn (encList encIntTable)))
  have hnodes := mapWithInput (f := fun _ (t : ℕ) => (t : ℤ) + 1) (range.comp hQu')
    (intBin_add' (intBin_natCast.comp (unary_to_binary.comp (snd eF encUnary))) (const 1))
  have hrec : PolyT (fun p : DesignStageIn × List JetRows =>
      (CommonCountingAccum.recoverOuterJetSumModPowTwo
        ((List.range (branchQ_u p.1.inp)).map fun t : ℕ => (t : ℤ) + 1)
        (branchTruncQ p.1.inp + 1) (p.1.inp.numVars + 1)
        (((p.1.data.denom ^ p.1.inp.maxDegree) ^ (2 * (p.1.inp.numVars + 1) - 1)) ^
          p.1.inp.equations.length) p.2).toNat) eF encNat :=
    intBin_toNat.comp (CommonCountingAccum.computableInPolyTime_recoverOuterJetSumModPowTwo
      hnodes (by polytime) (by polytime) (by polytime) (by polytime))
  have h2pow : PolyT (fun p : DesignStageIn × List JetRows => 2 ^ p.1.inp.numVars) eF encNat := by
    polytime
  refine ((binary_le' h2pow hrec).ite' h2pow hrec).of_enc_eq fun p => congrArg encNat ?_
  simp only [finalizeDesignStage, Nat.min_def, decide_eq_true_eq]

private theorem exists_computableInO_evalDesignStage :
    ∃ P : DesignStageIn → ℕ,
      PolyBounded (fun idPair => (encDesignStageIn idPair).length) P ∧
      ComputableInOWithOutput evalDesignStage encDesignStageIn encNat
        (fun idPair => (branchQ_u idPair.inp + 1) * designNodeFactor idPair * P idPair) P := by
  obtain ⟨hn', _, heqs, hQu, _, hru, _, _, _, _⟩ := computableInPolyTime_branchClamped
  have hid_inp := encDesignStageIn_inp_polyTime (id' (encIn := encDesignStageIn))
  have hid_data := encDesignStageIn_data_polyTime (id' (encIn := encDesignStageIn))
  have hctx_build : PolyT (fun p : DesignStageIn =>
      NodeSubCtx.mk p.inp p.data (buildEqRowTables p.inp.numVars p.inp.equations p.data))
      encDesignStageIn encNodeSubCtx :=
    encNodeSubCtx_mk_polyTime hid_inp hid_data
      (computableInPolyTime_buildEqRowTables (hn'.comp hid_inp) (heqs.comp hid_inp) hid_data)
  obtain ⟨P_nj, hPnj_pb, hNJ⟩ := exists_computableInO_nodeJet
  let cNJ : Cert _ (encProd encUnary encSubsetStepCtx) encIntTable := ⟨_, P_nj, hNJ⟩
  obtain ⟨cMkNode, hcMkNode⟩ := NativeCertificate.exists_polynomial computableInPolyTime_mkNodeSubIn
  have hcNodeOne_sp : HasPolySpace (cNJ.comp cMkNode) := hasPolySpace_comp hPnj_pb hcMkNode.2
  obtain ⟨cn1, dn1, hn1_le⟩ :=
    (hcMkNode.1.add (hPnj_pb.comp computableInPolyTime_mkNodeSubIn.polyBounded_length)).exists_le
  let Pn_iter (p : DesignStageIn) : ℕ :=
    cn1 * (2 * (encNodeSubCtx
      ⟨p.inp, p.data, buildEqRowTables p.inp.numVars p.inp.equations p.data⟩).length +
      2 * branchQ_u p.inp + 1 + 1) ^ dn1
  have hPn_pb : PolyBounded (fun p => (encDesignStageIn p).length) Pn_iter := by growth_poly
  obtain ⟨Pm_nodes, hPmn_pb, hcomp_nodes⟩ :=
    ComputableInOWithOutput.exists_mapRange (hQu.comp hid_inp)
    hctx_build hcNodeOne_sp (cNJ.comp cMkNode).computes
    (fun p => designNodeFactor p * Pn_iter p) fun p t ht => by
      have ht' : t < branchQ_u p.inp := ht
      have hlen : (encProd encNodeSubCtx encUnary
          (⟨p.inp, p.data, buildEqRowTables p.inp.numVars p.inp.equations p.data⟩, t)).length ≤
          2 * (encNodeSubCtx
            ⟨p.inp, p.data, buildEqRowTables p.inp.numVars p.inp.equations p.data⟩).length +
            2 * branchQ_u p.inp + 1 := by enc_len
      have hov := poly_apply_le hn1_le hlen
      have hpow_le := Nat.pow_le_pow_right Nat.zero_lt_two (maxGroupDim_le_maxAllGroupDim
        (n' := p.inp.numVars) (r_u := branchr_u p.inp) (varGroups := p.data.varGroups) ht')
      have hK_pos : 1 ≤ designNodeFactor p :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
      have hKt_le : _ ≤ designNodeFactor p := Nat.mul_le_mul_left _
        (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hpow_le)))
      exact ((Nat.add_comm _ _).le.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hKt_le) _)).trans
        (((Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hK_pos) _).trans_eq
          (Nat.mul_add ..).symm).trans
          (Nat.mul_le_mul_left _ (by dsimp only [Pn_iter]; omega)))
  obtain ⟨P_core, hPcore_pb, hcore⟩ := exists_computableInO_pairPost (eα := encDesignStageIn)
    (A := fun p => branchQ_u p.inp + 1) (B := designNodeFactor) (p := Pn_iter) (q := Pm_nodes)
    hcomp_nodes hPmn_pb hPn_pb hPmn_pb (fun _ => Nat.succ_pos _)
    (fun _ => Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
    computableInPolyTime_finalizeDesignStage
  exact exists_computableInO_guardZero
    (computableInPolyTime_validDesignShape (hn'.comp hid_inp) (hru.comp hid_inp)
      ((length_list (encList (encList encNat))).comp (heqs.comp hid_inp)) hid_data)
    (fun _ => Nat.mul_pos (Nat.succ_pos _)
      (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)))
    hcore hPcore_pb

private theorem exists_boundedIncidenceBranch_cert :
    ∃ c : Cert evalBoundedIncidenceBranch encBranchEvalInput encNat,
      PolyBounded (fun x => (encBranchEvalInput x).length) c.space ∧
      ∃ P : BranchEvalInput → ℕ, PolyBounded (fun x => (encBranchEvalInput x).length) P ∧
        ∀ inp : BranchEvalInput,
          let n' := inp.numVars; let Q_u := branchQ_u inp; let r_u := branchr_u inp
          let D_cap := branchD_cap inp; let q := branchTruncQ inp
          let data := (mkDesignPair inp).data; let m_rows := data.measurementMatrix.length
          let c_meas := min (4 * (n' + 1) * (inp.equations.length * n' + n' + 1)) (r_u * m_rows)
          let d_max := maxAllGroupDim n' Q_u r_u data.varGroups
          c.time inp ≤ ((r_u ^ Q_u + 1) + (Q_u + 1) * (SubsetPairFold.subsetPairCount n' q + 1) *
            ((2 * D_cap + 1) ^ c_meas + 1) * (r_u * (2 ^ d_max + 1) + 1)) * P inp := by
  obtain ⟨P_stg1, hPstg1_pb, hStg1⟩ := exists_computableInO_mkDesignPair
  obtain ⟨P_stg2, hPstg2_pb, hStg2⟩ := exists_computableInO_evalDesignStage
  let cStg1 : Cert mkDesignPair encBranchEvalInput encDesignStageIn := ⟨_, P_stg1, hStg1⟩
  let cStg2 : Cert evalDesignStage encDesignStageIn encNat := ⟨_, P_stg2, hStg2⟩
  let c12 := cStg2.comp cStg1
  let K (inp : BranchEvalInput) : ℕ :=
    (branchr_u inp ^ branchQ_u inp + 1) + (branchQ_u inp + 1) * designNodeFactor (mkDesignPair inp)
  let P12 (inp : BranchEvalInput) : ℕ := P_stg1 inp + P_stg2 (mkDesignPair inp) + c12.space inp
  have hP12_pb : PolyBounded (fun inp => (encBranchEvalInput inp).length) P12 := by
    have h2sp : HasPolySpace c12 :=
      hasPolySpace_comp (hPstg2_pb : HasPolySpace cStg2) (hPstg1_pb : HasPolySpace cStg1)
    growth_poly
      [hPstg2_pb.comp (NativeCertificate.polyBounded_length_of_space (c := cStg1) hPstg1_pb), h2sp]
  have hcomp12 :
    ComputableInOWithOutput (fun inp => evalDesignStage (mkDesignPair inp)) encBranchEvalInput
      encNat (fun inp => K inp * P12 inp) P12 :=
    c12.computes.mono_le (fun inp => by
      change (branchr_u inp ^ branchQ_u inp + 1) * P_stg1 inp +
        (branchQ_u inp + 1) * designNodeFactor (mkDesignPair inp) * P_stg2 (mkDesignPair inp) ≤ _
      exact (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))).trans
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by dsimp only [P12]; omega)))
      fun _ => Nat.le_add_left _ _
  obtain ⟨P, hP_pb, hguard⟩ := exists_computableInO_guardZero
    computableInPolyTime_validBranchEvalParams
    (fun _ => Nat.add_pos_left (Nat.succ_pos _) _) hcomp12 hP12_pb
  have heval_eq : (fun inp => if validBranchEvalParams inp then evalDesignStage (mkDesignPair inp)
      else 0) = evalBoundedIncidenceBranch := by
    funext inp
    unfold evalBoundedIncidenceBranch evalDesignStage evalDesignStageCore mkDesignPair
      mkDesignFromScheds prepScheduleParams mkNodeSubIn finalizeDesignStage branchAugScopes
      branchD_cap branchTruncQ branchQ_u branchR_u branchr_u branchA₀_u
    dsimp only; cases validBranchEvalParams inp; · rfl
    · cases validDesignShape _ _ _ _ <;> rfl
  refine ⟨⟨_, P, hguard.of_enc_eq fun inp => congrArg encNat (congrFun heval_eq inp).symm⟩,
    hP_pb, P, hP_pb, fun inp => le_of_eq ?_⟩
  simp only [designNodeFactor, branchCMeas, mkDesignPair, mkDesignFromScheds, Nat.mul_assoc,
    Nat.succ_eq_add_one]

end LoopCertificates

/-! ### 3. Public Branch Certificate, Polynomial Workspace, and Subexponential Runtime Bound -/

/-- **Proposition 5.3 native branch certificate**: uniform multi-tape Turing machine resource
certificate for `evalBoundedIncidenceBranch` on `encBranchEvalInput`
([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §§5.3–5.5, Proposition 5.3,
pp. 37–39). -/
public noncomputable def boundedIncidenceBranchCertificate :
    NativeCertificate evalBoundedIncidenceBranch encBranchEvalInput encNat :=
  exists_boundedIncidenceBranch_cert.choose

/-- **Global polynomial workspace bound**: `boundedIncidenceBranchCertificate.space` is
polynomially bounded in `(encBranchEvalInput x).length` across **all** raw `BranchEvalInput`
records `x` (including malformed or unfeasible inputs). -/
public theorem polyBounded_boundedIncidenceBranchCertificate_space :
    PolyBounded (fun x => (encBranchEvalInput x).length)
      boundedIncidenceBranchCertificate.space :=
  exists_boundedIncidenceBranch_cert.choose_spec.1

private theorem listMax_range_le {n bound : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i ≤ bound) :
    (0 :: (List.range n).map f).max (List.cons_ne_nil _ _) ≤ bound := by
  simp only [List.max_le_iff, List.mem_cons, List.mem_map, List.mem_range, forall_eq_or_imp]
  exact ⟨Nat.zero_le _, by rintro _ ⟨i, hi, rfl⟩; exact h i hi⟩

/-- **Proposition 5.3 subexponential branch runtime bound**: for every degree bound `k_deg`,
polylogarithmic exponent `β`, and constant `C_inc`, above `N₀_br`, every feasible reduced branch
`(n', sys')` with `sysMaxDegree sys' ≤ k_deg`, `sys'.length ≤ C_inc * n'`, and neutral-augmented
factor incidence and scope width at most `C_inc * (Nat.clog 2 n') ^ β` runs in
`O^*(2^{O(interpolationScale n')})` native TM steps. -/
public theorem exists_boundedIncidenceBranchCertificate_time_bound
    (N₀_branch k_deg β C_inc : ℕ) :
    ∃ N₀_br C_br d_br A_br : ℕ,
      ∀ n' : ℕ, ∀ sys' : List (List (List ℕ)),
        checkBranchFeasible N₀_branch (n', sys') = true → N₀_br ≤ n' →
        sysMaxDegree sys' ≤ k_deg → sys'.length ≤ C_inc * n' →
        branchMaxFactorIncidence n' sys' ≤ C_inc * Nat.clog 2 n' ^ β →
        branchMaxFactorWidth n' sys' ≤ C_inc * Nat.clog 2 n' ^ β →
        (boundedIncidenceBranchCertificate.time (prepareBranchEvalInput (n', sys')) : ℝ) ≤
          (C_br : ℝ) * ((encProd encUnary encSparseSystem (n', sys')).length + 1 : ℝ) ^ d_br *
            (2 : ℝ) ^ ((A_br : ℝ) * interpolationScale n') := by
  obtain ⟨P, hP_pb, htime⟩ := exists_boundedIncidenceBranch_cert.choose_spec.2
  obtain ⟨C_p, d_p, hCp⟩ :=
    (hP_pb.comp computableInPolyTime_prepareBranchEvalInput.polyBounded_length).exists_le
  refine ⟨max 16384 (2 ^ C_inc), 64 * C_p, d_p + 3,
    65792 * (k_deg * (C_inc + 2) + 4) * (β + 4), ?_⟩
  exact parametric_branch_step_bound (N₀_branch := N₀_branch) (k_deg := k_deg) (β := β)
    (C_inc := C_inc) (C_p := C_p) (d_p := d_p)
    (T := fun ns => boundedIncidenceBranchCertificate.time (prepareBranchEvalInput ns))
    fun n' sys' hfeas _ => by
    intro β' r Q R q
    obtain ⟨hQn, hRn, hrn, _, haux, _, D, href, hmeas_len, _⟩ :=
      exists_refines_prepare_of_feasible hfeas
    let inp := prepareBranchEvalInput (n', sys')
    let A₀ := ReplacementParams.intervalStart β' n'
    have hQu_eq : branchQ_u inp = Q := Nat.min_eq_right hQn
    have hRu_eq : branchR_u inp = R := Nat.min_eq_right hRn
    have hru_eq : branchr_u inp = r := Nat.min_eq_right hrn
    have hDcap_eq : branchD_cap inp = r ^ (2 * Q) := by
      rw [branchD_cap, hru_eq, hQu_eq]
      exact Nat.min_eq_right haux
    have hq_eq : branchTruncQ inp =
        (sysMaxDegree sys' * (R - 1)) * (sys'.length + 2 * n') / max 1 Q := by
      rw [branchTruncQ, hRu_eq, hQu_eq]
      rfl
    let data := (mkDesignPair inp).data; let m_rows := data.measurementMatrix.length
    let c_meas := min (4 * (n' + 1) * (sys'.length * n' + n' + 1)) (r * m_rows)
    let d_max := maxAllGroupDim n' Q r data.varGroups
    refine ⟨c_meas, d_max, ?_, ?_, ?_⟩
    · have hc_le : c_meas ≤ r * (D.h * #(measurementIndices Q r A₀ R)) :=
        (Nat.min_le_right _ _).trans (hmeas_len ▸ le_rfl)
      exact (Nat.cast_le.mpr hc_le).trans (by
        simpa only [prepareBranchEvalInput, ParameterCheck.computeScheduleParams,
          Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, ReplacementParams.cast_tauRat]
          using Rat.cast_le (K := ℝ).mpr D.total_measurement_rows_le)
    · exact listMax_range_le fun t ht => listMax_range_le fun g hg =>
        (Nat.min_le_right _ _).trans (href.2.2.1 ⟨t, ht⟩ ⟨g, hg⟩).2.1
    · have ht := htime inp
      rw [hQu_eq, hru_eq, hDcap_eq, hq_eq] at ht
      exact ht.trans (Nat.mul_le_mul_left _ (hCp (n', sys')))

/-- **Instantiation of `BranchPolylogTimeBound`**: `boundedIncidenceBranchCertificate` satisfies
`Cslib.Complexity.BranchedSparseCNFCounter.BranchPolylogTimeBound` for every `N₀_branch`. -/
public theorem branchPolylogTimeBound_boundedIncidenceBranchCertificate (N₀_branch : ℕ) :
    Cslib.Complexity.BranchedSparseCNFCounter.BranchPolylogTimeBound N₀_branch
      boundedIncidenceBranchCertificate :=
  fun k_deg β C_inc => exists_boundedIncidenceBranchCertificate_time_bound N₀_branch k_deg β C_inc

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
