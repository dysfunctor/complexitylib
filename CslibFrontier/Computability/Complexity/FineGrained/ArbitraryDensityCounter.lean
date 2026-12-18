/-
Copyright (c) 2026 Samuel Schlesinger, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.SharpCountingExponent
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsificationUniform
import CslibFrontier.Computability.PolyTime.CNF.SparseCNFLeafCounter
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparseIncidenceEndpoint
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingParametersPolyTime
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Arbitrary-density declared counting

A declared `k`-CNF counter whose time is polynomial in `n + m` times
`2 ^ (C · sharpCountingExponent n)`. This is the arbitrary-density bound stated in Appendix D.3
of [OpenAI2026ETH] (p. 57), as a step toward Theorem 1.1 and not that theorem.
`ContractionCounting.exists_modelCounter` already gives the fixed-density half `m ≤ D · n`
on `CNF.numVars`. The declared-variable linear-density lift and one machine that meets both
halves are `Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`, which proves
Theorem 1.1. The search schedule is the uniform declared search
at inverse budget `heavyIncidenceCutoff 1 n`, and each sparse leaf is the Lemma D.2 counter.

## Main results

* `Cslib.Complexity.ArbitraryDensityCounter.exists_arbitraryDensityCounter`
* `Cslib.Complexity.ArbitraryDensityCounter.enc_declared_le`

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.3 (p. 57)
  and Lemma D.2 (pp. 54–56).
-/

public section

namespace Cslib.Complexity.ArbitraryDensityCounter

open Cslib.Logic.PL Cslib.Logic.PL.CNF
open Cslib.Logic.PL.CNF.Sparsification
open Cslib.Logic.PL.ClauseSet.Sparsification
open Cslib.Complexity.SubexponentialSAT
open Cslib.Complexity.SubexponentialSAT.ParameterCheck
open Cslib.Complexity.CountingSparsify
open Sparsify (rounds)
open Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
open Cslib.Complexity.SubexponentialSAT.IncidenceBranching
open Cslib.Circuits.Frontier.IncidenceNetwork
open Cslib.GenericRAM.HeavyBranchFold
open Cslib.BitString
open Cslib.Complexity.SparseCNFLeafCounter
open Cslib.GenericRAM Cslib.GenericRAM.ExhaustiveCountFallback
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem two_le_clog_add_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ Nat.clog 2 (n + 2) :=
  (Nat.log_le_clog 2 (n + 2)).trans'
    (Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 2 ≤ n + 2))

private theorem lam_pow_le_two_mul (lam k : ℕ) : lam ^ k ≤ 2 ^ (lam * k) := by
  calc
    lam ^ k ≤ (2 ^ lam) ^ k := Nat.pow_le_pow_left lam.lt_two_pow_self.le _
    _ = 2 ^ (lam * k) := by rw [← Nat.pow_mul]

/-- Lemma 6.1 row weight of a polylog-dense formula sits in `⌈log₂ n⌉ ^ (2k + 4)` once
`n` exceeds an explicit constant depending only on `k`. -/
private theorem weight_le_clog_pow (k : ℕ) {n B m : ℕ}
    (hn : 2 ^ (320000 * 2 ^ (3 * k) * (k + 2) ^ 3) ≤ n)
    (hB : B ≤ Nat.clog 2 (n + 2) ^ k) (hm : m ≤ B * n) :
    320000 * B ^ 2 * (Nat.log 2 m + 1) ^ 3 * 2 ^ k ≤ Nat.clog 2 n ^ (2 * k + 4) := by
  set lam := Nat.clog 2 n
  let weightK := 320000 * 2 ^ (3 * k) * (k + 2) ^ 3
  have hpow : weightK ≤ lam :=
    (Nat.log_le_clog 2 n).trans' (Nat.le_log_of_pow_le one_lt_two hn)
  have hconst : k + 1 ≤ weightK := by
    dsimp [weightK]
    exact (by omega : k + 1 ≤ k + 2).trans <| (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans <|
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num : 0 < 320000) (Nat.two_pow_pos _))
  have htwo : 2 ≤ weightK := by
    dsimp [weightK]
    exact (by norm_num : 2 ≤ 320000).trans <|
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans <|
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < k + 2))
  have hlam : k + 1 ≤ lam := hconst.trans hpow
  have hB2 : Nat.clog 2 (n + 2) ≤ 2 * lam := by
    have hn4 : 4 ≤ n :=
      (((by decide : 4 ≤ 2 ^ 2).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) htwo)).trans hn)
    have hclog2 : Nat.clog 2 (2 * n) ≤ lam + 1 := by
      refine Nat.clog_le_of_le_pow ?_
      calc
        2 * n ≤ 2 * 2 ^ lam := Nat.mul_le_mul_left _ (Nat.le_pow_clog one_lt_two n)
        _ = 2 ^ (lam + 1) := by rw [pow_succ, Nat.mul_comm]
    exact (Nat.clog_mono_right 2 (by omega : n + 2 ≤ 2 * n)).trans
      (hclog2.trans (by omega : lam + 1 ≤ 2 * lam))
  have hmle : m ≤ 2 ^ (k + lam * (k + 1)) := by
    have hBpow : B ≤ (2 * lam) ^ k := hB.trans (Nat.pow_le_pow_left hB2 k)
    calc
      m ≤ B * n := hm
      _ ≤ (2 * lam) ^ k * 2 ^ lam := Nat.mul_le_mul hBpow (Nat.le_pow_clog one_lt_two n)
      _ = 2 ^ k * lam ^ k * 2 ^ lam := by rw [Nat.mul_pow]
      _ ≤ 2 ^ k * 2 ^ (lam * k) * 2 ^ lam :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lam_pow_le_two_mul lam k))
      _ = 2 ^ (k + lam * k + lam) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (k + lam * (k + 1)) := by congr 1; ring
  have hlog : Nat.log 2 m + 1 ≤ lam * (k + 2) := by
    have hlogE : Nat.log 2 m + 1 ≤ k + lam * (k + 1) + 1 := by
      have hlt : m < 2 ^ ((k + lam * (k + 1)) + 1) :=
        lt_of_le_of_lt hmle (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
      exact Nat.add_le_add_right (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by omega) hlt)) _
    calc
      Nat.log 2 m + 1 ≤ (lam + 1) * (k + 1) := hlogE.trans_eq (by ring)
      _ = lam * (k + 1) + (k + 1) := by ring
      _ ≤ lam * (k + 1) + lam := Nat.add_le_add_left hlam _
      _ = lam * (k + 2) := by ring
  have hsq : B ^ 2 ≤ 2 ^ (2 * k) * lam ^ (2 * k) := by
    calc
      B ^ 2 ≤ ((2 * lam) ^ k) ^ 2 := Nat.pow_le_pow_left (hB.trans (Nat.pow_le_pow_left hB2 _)) _
      _ = (2 * lam) ^ (2 * k) := by rw [← Nat.pow_mul, Nat.mul_comm k]
      _ = 2 ^ (2 * k) * lam ^ (2 * k) := by rw [Nat.mul_pow]
  have hcube : (Nat.log 2 m + 1) ^ 3 ≤ (k + 2) ^ 3 * lam ^ 3 := by
    calc
      (Nat.log 2 m + 1) ^ 3 ≤ (lam * (k + 2)) ^ 3 := Nat.pow_le_pow_left hlog _
      _ = (k + 2) ^ 3 * lam ^ 3 := by rw [Nat.mul_pow, Nat.mul_comm]
  calc
    320000 * B ^ 2 * (Nat.log 2 m + 1) ^ 3 * 2 ^ k
        ≤ 320000 * (2 ^ (2 * k) * lam ^ (2 * k)) * ((k + 2) ^ 3 * lam ^ 3) * 2 ^ k := by
          gcongr
    _ = weightK * lam ^ (2 * k + 3) := by dsimp [weightK]; ring
    _ ≤ lam * lam ^ (2 * k + 3) := Nat.mul_le_mul_right _ hpow
    _ = lam ^ (2 * k + 4) := by rw [← Nat.pow_succ']

private def numericSparse (k c : ℕ) (x : ℕ × List (List (List ℕ))) : Bool :=
  checkVarsLt x.1 x.2 && decide (x.2.length ≤ c * x.1) &&
    x.2.all (fun eq => decide (eq.length ≤ Nat.clog 2 x.1 ^ c)) &&
    x.2.all (fun eq => eq.all (fun m => decide (m.length ≤ k)))

private theorem numericSparse_eq_true_iff {k c : ℕ} {x : ℕ × List (List (List ℕ))} :
    numericSparse k c x = true ↔
      (∀ eq ∈ x.2, ∀ m ∈ eq, ∀ v ∈ m, v < x.1) ∧ x.2.length ≤ c * x.1 ∧
        (∀ eq ∈ x.2, eq.length ≤ Nat.clog 2 x.1 ^ c) ∧
        (∀ eq ∈ x.2, ∀ m ∈ eq, m.length ≤ k) := by
  simp only [numericSparse, Bool.and_eq_true, checkVarsLt_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

private theorem computableInPolyTime_numericSparse (k c : ℕ) :
    ComputableInPolyTime (numericSparse k c) (encProd encUnary encSparseSystem) encBool := by
  unfold numericSparse
  fun_prop

private theorem polyBounded_numericBranch_space {k c : ℕ}
    {f : ℕ × List (List (List ℕ)) → ℕ}
    (hok : ComputableInPolyTime (numericSparse k c) (encProd encUnary encSparseSystem) encBool)
    (cs : NativeCertificate f (encProd encUnary encSparseSystem) encNat) {A : ℕ}
    (hfast : ∀ x, numericSparse k c x = true → cs.space x ≤ A * (x.1 + 1) ^ A) :
    PolyBounded (fun x => (encProd encUnary encSparseSystem x).length)
      (NativeCertificate.branch (NativeCertificate.ofPolyTime hok) cs
        countSystemExhaustiveCertificate).space := by
  let len (x : ℕ × List (List (List ℕ))) := (encProd encUnary encSparseSystem x).length
  refine ((NativeCertificate.ofPolyTime_isPolynomial hok).2.add
    (((by growth_poly : PolyBounded len (fun x => A * (len x + 1) ^ A))).add
      polyBounded_countSystemExhaustive_space)).mono fun x => ?_
  have hn : x.1 ≤ len x := by enc_len [len]
  simp only [NativeCertificate.branch_space]
  split
  · next h =>
      calc
        _ ≤ _ + A * (len x + 1) ^ A := Nat.add_le_add_left
          ((hfast x h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))) _
        _ ≤ _ := by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left (Nat.le_add_left _ _) _

/-- For `n ≥ 20`, the Lemma D.2 size exponent is at most `16 A` times `sharpCountingExponent`. -/
private theorem two_pow_sizeParam_le_sharp (A n : ℕ) (hn : 20 ≤ n) :
    ((2 ^ (A * (n * Nat.clog 2 (Nat.clog 2 n)) / (Nat.log 2 n).sqrt) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * sharpCountingExponent n) := by
  set exp := A * (n * Nat.clog 2 (Nat.clog 2 n)) / (Nat.log 2 n).sqrt
  set den := (Nat.log 2 n).sqrt
  have hquot : ((n * Nat.clog 2 (Nat.clog 2 n) : ℕ) : ℝ) / ↑den ≤
      16 * sharpCountingExponent n := by
    simpa [den] using div_mul_clog_le_sharpCountingExponent (by omega)
  have hexp : (exp : ℝ) ≤ ((16 * A : ℕ) : ℝ) * sharpCountingExponent n := by
    calc
      (exp : ℝ) ≤ ((A * sizeParam n : ℕ) : ℝ) / ↑den := Nat.cast_div_le
      _ = (A : ℝ) * (((sizeParam n : ℕ) : ℝ) / ↑den) := by rw [Nat.cast_mul]; ring
      _ ≤ (A : ℝ) * (16 * sharpCountingExponent n) :=
          mul_le_mul_of_nonneg_left hquot (Nat.cast_nonneg _)
      _ = ((16 * A : ℕ) : ℝ) * sharpCountingExponent n := by rw [Nat.cast_mul]; ring
  calc
    ((2 ^ exp : ℕ) : ℝ) = (2 : ℝ) ^ (exp : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_two, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * sharpCountingExponent n) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- One more than a block of candidate tuples is a power of two in the row length. -/
private theorem candidateTuple_le_two_pow (m P : ℕ) :
    (2 * m) ^ P + 1 ≤ 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1) + 1) := by
  by_cases hm : m = 0
  · subst hm
    cases P <;> simp [Nat.one_le_two_pow]
  · have hbase : 2 * m ≤ 2 ^ (Nat.clog 2 (2 * (m + 1)) + 1) :=
      (Nat.le_pow_clog one_lt_two (2 * (m + 1))).trans' (by omega) |>.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have hpow : (2 * m) ^ P ≤ 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1)) := by
      calc
        (2 * m) ^ P ≤ (2 ^ (Nat.clog 2 (2 * (m + 1)) + 1)) ^ P := Nat.pow_le_pow_left hbase _
        _ = 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    calc
      (2 * m) ^ P + 1 ≤ 2 * (2 * m) ^ P := by
          have : 1 ≤ (2 * m) ^ P := Nat.one_le_pow _ _ (by omega)
          omega
      _ ≤ 2 * 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1)) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1) + 1) := by rw [Nat.mul_comm, ← pow_succ]

/-- Degree of the fast-path polylogarithm lifted through `sharpCountingExponent`. -/
private def fastPolylogDegree (k cQ dQ : ℕ) : ℕ :=
  k * dQ + cQ * (k + 4) ^ dQ + (2 * k + 3 + 20000 * (k + 3) ^ 2 * (k + 4))

private theorem log_fast_le {k n m : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hm : m ≤ Nat.clog 2 (n + 2) ^ k * n) :
    Nat.log 2 (m + 2) ≤ 1 + (k + 1) * Nat.clog 2 (n + 2) := by
  set lam := Nat.clog 2 (n + 2)
  have hlam : 2 ≤ lam := two_le_clog_add_two hn
  have hge : 2 ≤ lam ^ k * n := by
    calc
      2 ≤ lam := hlam
      _ ≤ lam * n := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ lam ^ k * n := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  have hmul : m + 2 ≤ 2 * lam ^ k * n := by
    calc
      m + 2 ≤ lam ^ k * n + 2 := Nat.add_le_add_right hm _
      _ ≤ lam ^ k * n + lam ^ k * n := Nat.add_le_add_left hge _
      _ = 2 * lam ^ k * n := by ring
  have hnPow : n ≤ 2 ^ lam := (Nat.le_add_right n 2).trans (Nat.le_pow_clog one_lt_two (n + 2))
  have hpow : m + 2 ≤ 2 ^ (1 + (k + 1) * lam) := by
    calc
      m + 2 ≤ 2 * lam ^ k * n := hmul
      _ ≤ 2 * 2 ^ (lam * k) * 2 ^ lam :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (lam_pow_le_two_mul lam k)) hnPow
      _ = 2 ^ (1 + lam * k + lam) := by rw [← Nat.pow_one 2, ← pow_add, ← pow_add]
      _ = 2 ^ (1 + (k + 1) * lam) := by ring
  exact (Nat.log_le_clog 2 (m + 2)).trans (Nat.clog_le_of_le_pow hpow)

/-- The fast leaf's initialization and tuple length are powers of `⌈log₂ (n + 2)⌉`. -/
private theorem fastPolylog_le_clogPow {k cQ dQ n m : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hm : m ≤ Nat.clog 2 (n + 2) ^ k * n) {qInit : ℕ → ℕ}
    (hq : ∀ t, qInit t ≤ cQ * (t + 1) ^ dQ) :
    let lam := Nat.clog 2 (n + 2)
    let D := k * dQ + cQ * (k + 4) ^ dQ + (2 * k + 3 + 20000 * (k + 3) ^ 2 * (k + 4))
    qInit (lam ^ k + Nat.log 2 (m + 2)) ≤ lam ^ D ∧
      20000 * (lam ^ k) ^ 2 * (Nat.log 2 m + 1) ^ 2 *
        (Nat.clog 2 (2 * (m + 1)) + 1) ≤ lam ^ D := by
  set lam := Nat.clog 2 (n + 2)
  set D := k * dQ + cQ * (k + 4) ^ dQ + (2 * k + 3 + 20000 * (k + 3) ^ 2 * (k + 4))
  have hlam : 2 ≤ lam := two_le_clog_add_two hn
  have hlog : Nat.log 2 (m + 2) ≤ 1 + (k + 1) * lam := log_fast_le hk hn hm
  have hself : lam ≤ lam ^ k := Nat.le_self_pow (by omega) lam
  have harg : lam ^ k + Nat.log 2 (m + 2) + 1 ≤ (k + 4) * lam ^ k := by
    calc
      lam ^ k + Nat.log 2 (m + 2) + 1 ≤ lam ^ k + (1 + (k + 1) * lam) + 1 := by gcongr
      _ = lam ^ k + ((k + 1) * lam + 2) := by ring
      _ ≤ lam ^ k + ((k + 1) * lam ^ k + 2 * lam ^ k) := by
          refine Nat.add_le_add_left (Nat.add_le_add ?_ ?_) _
          · exact Nat.mul_le_mul_left _ hself
          · exact Nat.mul_le_mul_left 2 (Nat.one_le_pow k lam (by omega))
      _ = (k + 4) * lam ^ k := by ring
  have hqle : qInit (lam ^ k + Nat.log 2 (m + 2)) ≤ lam ^ D := by
    have hpow : ((k + 4) * lam ^ k) ^ dQ = (k + 4) ^ dQ * lam ^ (k * dQ) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k]
    calc
      qInit _ ≤ cQ * (lam ^ k + Nat.log 2 (m + 2) + 1) ^ dQ := hq _
      _ ≤ cQ * ((k + 4) * lam ^ k) ^ dQ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = (cQ * (k + 4) ^ dQ) * lam ^ (k * dQ) := by rw [hpow, Nat.mul_assoc]
      _ ≤ lam ^ (cQ * (k + 4) ^ dQ + k * dQ) :=
          Nat.mul_pow_le_pow_of_add_le hlam le_rfl
      _ ≤ lam ^ D := Nat.pow_le_pow_right (by omega) (by dsimp [D]; omega)
  have htup : greedyRowListLength (lam ^ k) m * (Nat.clog 2 (2 * (m + 1)) + 1) ≤ lam ^ D := by
    let Cconst := 20000 * (k + 3) ^ 2 * (k + 4)
    have hlogs : Nat.log 2 m + 1 ≤ (k + 3) * lam := by
      calc
        Nat.log 2 m + 1 ≤ Nat.log 2 (m + 2) + 1 :=
          Nat.add_le_add_right (Nat.log_mono_right (by omega)) _
        _ ≤ (1 + (k + 1) * lam) + 1 := Nat.add_le_add_right hlog _
        _ = (k + 1) * lam + 2 := by ring
        _ ≤ (k + 1) * lam + 2 * lam :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 (by omega)) _
        _ = (k + 3) * lam := by ring
    have hclog : Nat.clog 2 (2 * (m + 1)) + 1 ≤ (k + 4) * lam := by
      have hlt : m + 2 < 2 ^ ((1 + (k + 1) * lam) + 1) :=
        (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mp (Nat.lt_succ_of_le hlog)
      have hexp : (1 + (k + 1) * lam) + 1 = 2 + (k + 1) * lam := by ring
      have hle : 2 * (m + 1) ≤ 2 ^ (3 + (k + 1) * lam) := by
        calc
          2 * (m + 1) ≤ 2 * (m + 2) := by omega
          _ ≤ 2 * 2 ^ ((1 + (k + 1) * lam) + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ = 2 ^ (1 + ((1 + (k + 1) * lam) + 1)) := by rw [← Nat.pow_one 2, ← pow_add]
          _ = 2 ^ (3 + (k + 1) * lam) := by rw [hexp]; ring
      calc
        Nat.clog 2 (2 * (m + 1)) + 1 ≤ (3 + (k + 1) * lam) + 1 :=
          Nat.add_le_add_right (Nat.clog_le_of_le_pow hle) _
        _ = (k + 1) * lam + 4 := by ring
        _ ≤ (k + 1) * lam + 3 * lam := Nat.add_le_add_left (by omega) _
        _ = (k + 4) * lam := by ring
    calc
      20000 * (lam ^ k) ^ 2 * (Nat.log 2 m + 1) ^ 2 * (Nat.clog 2 (2 * (m + 1)) + 1)
          ≤ 20000 * lam ^ (2 * k) * ((k + 3) * lam) ^ 2 * ((k + 4) * lam) := by
          rw [← Nat.pow_mul, Nat.mul_comm k 2]
          gcongr
      _ = Cconst * lam ^ (2 * k + 3) := by dsimp [Cconst]; ring
      _ ≤ lam ^ (Cconst + (2 * k + 3)) := Nat.mul_pow_le_pow_of_add_le hlam le_rfl
      _ ≤ lam ^ D := Nat.pow_le_pow_right (by omega)
          (by dsimp [D, Cconst]; omega)
  exact ⟨hqle, htup⟩

private theorem two_mul_pow_le_succ {lam D e : ℕ} (hlam : 2 ≤ lam) (he : e ≤ lam ^ D) :
    e + 1 ≤ lam ^ (D + 1) := by
  calc
    e + 1 ≤ lam ^ D + lam ^ D := Nat.add_le_add he (Nat.one_le_pow D lam (by omega))
    _ = 2 * lam ^ D := by ring
    _ ≤ lam * lam ^ D := Nat.mul_le_mul_right _ hlam
    _ = lam ^ (D + 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one]

/-- A fast-path polylogarithm lifts to `2 ^ (C (sharpCountingExponent n + 1))`. -/
private theorem exists_fastPolylog_rpow (k cQ dQ : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ {n m : ℕ} {qInit : ℕ → ℕ}, 2 ≤ n →
      m ≤ Nat.clog 2 (n + 2) ^ k * n → (∀ t, qInit t ≤ cQ * (t + 1) ^ dQ) →
      ((2 ^ qInit (Nat.clog 2 (n + 2) ^ k + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((C : ℝ) * (sharpCountingExponent n + 1)) ∧
      ((2 ^ (20000 * (Nat.clog 2 (n + 2) ^ k) ^ 2 * (Nat.log 2 m + 1) ^ 2 *
          (Nat.clog 2 (2 * (m + 1)) + 1) + 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((C : ℝ) * (sharpCountingExponent n + 1)) := by
  let D := fastPolylogDegree k cQ dQ
  obtain ⟨Craw, hraw⟩ := exists_clogPow_le_sharpCountingExponent (D + 1)
  refine ⟨Craw, fun {n m qInit} hn hm hq => ?_⟩
  obtain ⟨hqle, htup⟩ := fastPolylog_le_clogPow hk hn hm hq
  have hlam : 2 ≤ Nat.clog 2 (n + 2) := two_le_clog_add_two hn
  have hlift (e : ℕ) (he : e ≤ Nat.clog 2 (n + 2) ^ (D + 1)) :
      ((2 ^ e : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((Craw : ℝ) * (sharpCountingExponent n + 1)) := by
    have hcast : (e : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) ^ (D + 1) := by
      rw [← Nat.cast_pow]
      exact_mod_cast he
    calc
      ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (e : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((Nat.clog 2 (n + 2) : ℝ) ^ (D + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hcast
      _ ≤ (2 : ℝ) ^ ((Craw : ℝ) * (sharpCountingExponent n + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (hraw n)
  refine ⟨hlift _ (hqle.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))),
    hlift _ (two_mul_pow_le_succ hlam htup)⟩

/-- The fast leaf's candidate-tuple product is absorbed by the polynomial degree and the
size-exponent power of two. -/
private theorem sharpLeafFastNat_le
    (n L polyV polySysV residual tup exp cP dP cTest dTest cS dS A : ℕ)
    (hL : n + 1 ≤ L + 1) (hL2 : 2 ≤ L + 1)
    (hpolyPow : polyV ≤ (L + 1) ^ (cP + dP))
    (hSb : polySysV ≤ cS * (L + 1) ^ dS)
    (hres : residual =
      cTest * (polySysV + 1) ^ dTest + A * (n + 1) ^ A * 2 ^ exp) :
    (3 * n + 1) * (tup + 1) * (polyV + residual) ≤
      (L + 1) ^ (cP + (cTest * (cS + 1) ^ dTest + A + 1) + (A + dS * dTest) + dP + 3) *
        (tup + 1) * 2 ^ exp := by
  let Cextra := cTest * (cS + 1) ^ dTest + A + 1
  let deg := A + dS * dTest
  let eBig := cP + Cextra + deg + dP + 3
  have h3 : 3 * n + 1 ≤ (L + 1) ^ 2 := by
    have hsq : 3 * n + 1 ≤ (n + 1) ^ 2 := by
      calc 3 * n + 1 = n + (2 * n + 1) := by ring
        _ ≤ n ^ 2 + (2 * n + 1) :=
            Nat.add_le_add_right (Nat.le_self_pow (by decide) n) _
        _ = (n + 1) ^ 2 := by ring
    exact hsq.trans (Nat.pow_le_pow_left hL _)
  have hR : residual ≤ Cextra * (L + 1) ^ deg * 2 ^ exp := by
    have hterm : cTest * (polySysV + 1) ^ dTest ≤
        cTest * (cS + 1) ^ dTest * (L + 1) ^ (dS * dTest) := by
      have h := Nat.add_one_pow_le_of_le_mul_pow (Nat.succ_pos _) hSb dTest
      calc
        cTest * (polySysV + 1) ^ dTest
            ≤ cTest * ((cS + 1) ^ dTest * (L + 1) ^ (dS * dTest)) :=
              Nat.mul_le_mul_left _ h
        _ = cTest * (cS + 1) ^ dTest * (L + 1) ^ (dS * dTest) := by rw [← Nat.mul_assoc]
    have hA : A * (n + 1) ^ A ≤ A * (L + 1) ^ A :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
    calc
      residual = cTest * (polySysV + 1) ^ dTest + A * (n + 1) ^ A * 2 ^ exp := hres
      _ ≤ cTest * (cS + 1) ^ dTest * (L + 1) ^ (dS * dTest) * 2 ^ exp +
            A * (L + 1) ^ A * 2 ^ exp := Nat.add_le_add
          (hterm.trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))
          (Nat.mul_le_mul_right _ hA)
      _ ≤ Cextra * (L + 1) ^ deg * 2 ^ exp := by
          have hdeg1 : (L + 1) ^ (dS * dTest) ≤ (L + 1) ^ deg :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
          have hdeg2 : (L + 1) ^ A ≤ (L + 1) ^ deg :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
          calc
            _ ≤ cTest * (cS + 1) ^ dTest * (L + 1) ^ deg * 2 ^ exp +
                A * (L + 1) ^ deg * 2 ^ exp := Nat.add_le_add
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdeg1))
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdeg2))
            _ = (cTest * (cS + 1) ^ dTest + A) * (L + 1) ^ deg * 2 ^ exp := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hsumPow : polyV + residual ≤ (L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp := by
    have hpolyE : polyV ≤ (L + 1) ^ (cP + deg + dP) * 2 ^ exp :=
      (hpolyPow.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))).trans
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    have hRE : residual ≤ Cextra * (L + 1) ^ (cP + deg + dP) * 2 ^ exp :=
      hR.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    calc
      polyV + residual ≤ (L + 1) ^ (cP + deg + dP) * 2 ^ exp +
          Cextra * (L + 1) ^ (cP + deg + dP) * 2 ^ exp := Nat.add_le_add hpolyE hRE
      _ = (Cextra + 1) * (L + 1) ^ (cP + deg + dP) * 2 ^ exp := by ring
      _ ≤ (L + 1) ^ (Cextra + 1) * (L + 1) ^ (cP + deg + dP) * 2 ^ exp :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (by simpa [Nat.pow_zero] using
              (Nat.mul_pow_le_pow_of_add_le hL2
                (show (Cextra + 1) + 0 ≤ Cextra + 1 by omega))))
      _ = (L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp := by
          rw [← Nat.pow_add]
          ring_nf
  calc (3 * n + 1) * (tup + 1) * (polyV + residual)
      ≤ (L + 1) ^ 2 * (tup + 1) *
          ((L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp) :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 le_rfl) hsumPow
    _ = (L + 1) ^ eBig * (tup + 1) * 2 ^ exp := by
        dsimp [eBig]
        have hpow : (L + 1) ^ 2 * (L + 1) ^ (cP + Cextra + deg + dP + 1) =
            (L + 1) ^ (cP + Cextra + deg + dP + 3) := by
          rw [← Nat.pow_add]; ring_nf
        calc (L + 1) ^ 2 * (tup + 1) *
              ((L + 1) ^ (cP + Cextra + deg + dP + 1) * 2 ^ exp)
            = (L + 1) ^ 2 * (L + 1) ^ (cP + Cextra + deg + dP + 1) *
                (tup + 1) * 2 ^ exp := by ring
          _ = _ := by rw [hpow]

/-- On the fast path the Lemma D.2 leaf runs in
`(encoding + 1) ^ e · 2 ^ (C · (sharpCountingExponent n + 1))`. -/
private theorem sharpLeafFast_le
    {k A cP dP cQ dQ cS dS cTest dTest Cpoly eBig Cbig : ℕ}
    {B poly qInit polySys : ℕ → ℕ} {R : ℕ × CNF ℕ → ℕ}
    (hPb : ∀ n, poly n ≤ cP * (n + 1) ^ dP)
    (hQb : ∀ t, qInit t ≤ cQ * (t + 1) ^ dQ)
    (hSb : ∀ n, polySys n ≤ cS * (n + 1) ^ dS)
    (hCpoly : ∀ {n m : ℕ} {q : ℕ → ℕ}, 2 ≤ n → m ≤ Nat.clog 2 (n + 2) ^ k * n →
      (∀ t, q t ≤ cQ * (t + 1) ^ dQ) →
      ((2 ^ q (Nat.clog 2 (n + 2) ^ k + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((Cpoly : ℝ) * (sharpCountingExponent n + 1)) ∧
      ((2 ^ (20000 * (Nat.clog 2 (n + 2) ^ k) ^ 2 * (Nat.log 2 m + 1) ^ 2 *
          (Nat.clog 2 (2 * (m + 1)) + 1) + 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((Cpoly : ℝ) * (sharpCountingExponent n + 1)))
    (hR : ∀ y : ℕ × CNF ℕ, R y =
      cTest * (polySys (((encProd encUnary encCNF) y).length) + 1) ^ dTest +
        A * (y.1 + 1) ^ A * 2 ^ (A * (y.1 * Nat.clog 2 (Nat.clog 2 y.1)) /
          (Nat.log 2 y.1).sqrt))
    (hBform : ∀ n, B n = Nat.clog 2 (n + 2) ^ k)
    (heBig : eBig =
      cP + (cTest * (cS + 1) ^ dTest + A + 1) + (A + dS * dTest) + dP + 3)
    (hCbig : Cpoly + 16 * A + 1 ≤ Cbig)
    (x : ℕ × CNF ℕ) (h20 : 20 ≤ x.1) (hmLen : x.2.length ≤ B x.1 * x.1) (T : ℕ)
    (hT : T = poly (((encProd encUnary encCNF) x).length) +
      2 ^ qInit (B x.1 + Nat.log 2 (x.2.length + 2)) +
      (3 * x.1 + 1) * ((2 * x.2.length) ^
        (20000 * (B x.1) ^ 2 * (Nat.log 2 x.2.length + 1) ^ 2) + 1) *
        (poly (((encProd encUnary encCNF) x).length) + R x)) :
    (T : ℝ) ≤
      (((encProd encUnary encCNF) x).length + 1 : ℝ) ^ eBig *
        (2 : ℝ) ^ ((Cbig : ℝ) * (sharpCountingExponent x.1 + 1)) := by
  let L := ((encProd encUnary encCNF) x).length
  let s := sharpCountingExponent x.1
  have hL : x.1 + 1 ≤ L + 1 := by
    have : x.1 ≤ L := by enc_len [L]
    omega
  have hL2 : 2 ≤ L + 1 := by omega
  obtain ⟨hqPow, hlistPow⟩ := hCpoly (by omega : 2 ≤ x.1) (by simpa [hBform] using hmLen) hQb
  have hsize : ((2 ^ (A * sizeParam x.1 / (Nat.log 2 x.1).sqrt) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * s) := by
    simpa [sizeParam, s] using two_pow_sizeParam_le_sharp A x.1 h20
  set m := x.2.length
  set P := greedyRowListLength (B x.1) m
  set exp := A * sizeParam x.1 / (Nat.log 2 x.1).sqrt
  have hpolyPow : poly L ≤ (L + 1) ^ (cP + dP) :=
    (hPb L).trans (Nat.mul_pow_le_pow_of_add_le hL2 le_rfl)
  have hres : R x = cTest * (polySys L + 1) ^ dTest + A * (x.1 + 1) ^ A * 2 ^ exp := by
    simpa [L, exp, sizeParam] using hR x
  have hmul := sharpLeafFastNat_le x.1 L (poly L) (polySys L) (R x)
    (candidateTupleCount m P) exp cP dP cTest dTest cS dS A hL hL2 hpolyPow (hSb L) hres
  let piece : ℕ := Cpoly + 16 * A
  have hpiece : piece + 1 ≤ Cbig := by simpa [piece] using hCbig
  have hs1 : (1 : ℝ) ≤ s := one_le_sharpCountingExponent (by omega)
  have hthree : (3 : ℝ) ≤ (2 : ℝ) ^ (s + 1) :=
    (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : (2 : ℝ) ≤ s + 1))
  have hpos : (0 : ℝ) ≤ s + 1 := add_nonneg (sharpCountingExponent_nonneg _) zero_le_one
  have htup : (candidateTupleCount m P + 1 : ℝ) ≤
      (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) := by
    calc
      (candidateTupleCount m P + 1 : ℝ) ≤
          ((2 ^ (P * (Nat.clog 2 (2 * (m + 1)) + 1) + 1) : ℕ) : ℝ) := by
            exact_mod_cast candidateTuple_le_two_pow m P
      _ ≤ (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) := by
          simpa [P, greedyRowListLength, hBform, s] using hlistPow
  have hexpR : ((2 ^ exp : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * (s + 1)) := by
    calc
      ((2 ^ exp : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * s) := hsize
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hprodR : ((3 * x.1 + 1) * (candidateTupleCount m P + 1) * (poly L + R x) : ℝ) ≤
      (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
    calc
      _ ≤ (((L + 1) ^ eBig * (candidateTupleCount m P + 1) * 2 ^ exp : ℕ) : ℝ) := by
          rw [heBig]
          exact_mod_cast hmul
      _ = (L + 1 : ℝ) ^ eBig * (candidateTupleCount m P + 1 : ℝ) *
            ((2 ^ exp : ℕ) : ℝ) := by
          push_cast
          rfl
      _ ≤ (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) *
            (2 : ℝ) ^ (((16 * A : ℕ) : ℝ) * (s + 1)) := by gcongr
      _ = (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
          have hexp : (Cpoly : ℝ) * (s + 1) + ((16 * A : ℕ) : ℝ) * (s + 1) =
              (piece : ℝ) * (s + 1) := by
            dsimp [piece]
            push_cast
            ring_nf
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hexp]
  have hpolyR : (poly L : ℝ) ≤
      (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hpos)
    exact (show (poly L : ℝ) ≤ (L + 1 : ℝ) ^ eBig by exact_mod_cast
      (hpolyPow.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by rw [heBig]; omega)))).trans
      (le_mul_of_one_le_right (by positivity) h1)
  have hqR : ((2 ^ qInit (B x.1 + Nat.log 2 (m + 2)) : ℕ) : ℝ) ≤
      (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
    have h1 : (1 : ℝ) ≤ (L + 1 : ℝ) ^ eBig :=
      one_le_pow₀ (by exact_mod_cast (Nat.le_add_left 1 L : 1 ≤ L + 1))
    calc
      _ ≤ (2 : ℝ) ^ ((Cpoly : ℝ) * (s + 1)) := by simpa [hBform] using hqPow
      _ ≤ (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : Cpoly ≤ piece)) hpos)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1
  have hsplit : T = poly L + 2 ^ qInit (B x.1 + Nat.log 2 (m + 2)) +
      (3 * x.1 + 1) * (candidateTupleCount m P + 1) * (poly L + R x) := by
    simp [hT, L, m, P, candidateTupleCount, greedyRowListLength]
  calc
    (T : ℝ) = (poly L : ℝ) + ((2 ^ qInit (B x.1 + Nat.log 2 (m + 2)) : ℕ) : ℝ) +
        ((3 * x.1 + 1) * (candidateTupleCount m P + 1) * (poly L + R x) : ℝ) := by
      simp [hsplit]
    _ ≤ 3 * (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
        linarith
    _ ≤ (2 : ℝ) ^ (s + 1) * (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece : ℝ) * (s + 1)) := by
        gcongr
    _ = (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((piece + 1 : ℕ) * (s + 1)) := by
        rw [mul_comm ((2 : ℝ) ^ (s + 1)), mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring_nf
    _ ≤ (L + 1 : ℝ) ^ eBig * (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hpiece) hpos)) (by positivity)

/-- Off the fast path the leaf is the polynomial counter, still inside the same envelope. -/
private theorem sharpLeafSlow_le {cP dP eBig Cbig : ℕ} {poly : ℕ → ℕ}
    (hPb : ∀ n, poly n ≤ cP * (n + 1) ^ dP)
    (heBig : cP + dP ≤ eBig) (x : ℕ × CNF ℕ) (T : ℕ)
    (hT : T = poly (((encProd encUnary encCNF) x).length)) :
    (T : ℝ) ≤
      (((encProd encUnary encCNF) x).length + 1 : ℝ) ^ eBig *
        (2 : ℝ) ^ ((Cbig : ℝ) * (sharpCountingExponent x.1 + 1)) := by
  let L := ((encProd encUnary encCNF) x).length
  let s := sharpCountingExponent x.1
  have hL1 : 1 ≤ L := by
    unfold L
    enc_len
  have hexp1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Cbig : ℝ) * (s + 1)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (sharpCountingExponent_nonneg _) zero_le_one))
  have hle : poly L ≤ (L + 1) ^ eBig :=
    (hPb L).trans (Nat.mul_pow_le_pow_of_add_le (by omega : 2 ≤ L + 1) heBig)
  calc
    (T : ℝ) = (poly L : ℝ) := by rw [hT]
    _ ≤ (L + 1 : ℝ) ^ eBig := by exact_mod_cast hle
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hexp1

/-- **Lemma D.2 leaf at a caller-chosen exhaustive threshold.** Total on declared `k`-CNF inputs.
Exact below `n₀` and on clause lists of length at most `⌈log₂ (n + 2)⌉ ^ k` per variable.
Time is a polynomial in the encoding length times `2 ^ (C · (sharpCountingExponent n + 1))`. -/
private theorem exists_sharpLeafMachine (k : ℕ) (hk : 2 ≤ k) (n₀ : ℕ) :
    ∃ (g : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInOWithOutput g (encProd encUnary encCNF) encNat T S ∧
      (∀ n ψ, (∀ c ∈ ψ, c.length ≤ k) → ψ.vars.toFinset ⊆ Finset.range n →
        (n < n₀ ∨ ψ.length ≤ Nat.clog 2 (n + 2) ^ k * n) →
          g (n, ψ) = CNF.modelCount ψ) ∧
      (∀ x, (T x : ℝ) ≤ (((encProd encUnary encCNF) x).length + 1 : ℝ) ^ e *
        (2 : ℝ) ^ ((C : ℝ) * (sharpCountingExponent x.1 + 1))) ∧
      (∀ x, S x ≤ a * (((encProd encUnary encCNF) x).length + 1) ^ b) ∧
      (∀ x, g x ≤ 2 ^ x.2.numVars) := by
  let weightK := 320000 * 2 ^ (3 * k) * (k + 2) ^ 3
  let c := 2 * k + 4
  let Ncut := max (max n₀ 20) (2 ^ weightK)
  let B : ℕ → ℕ := fun n => Nat.clog 2 (n + 2) ^ k
  obtain ⟨f, fast, A, hf⟩ := exists_sparsePolynomialCounter k c
  have hok := computableInPolyTime_numericSparse k c
  have hSpace := polyBounded_numericBranch_space hok fast fun x hx => by
    obtain ⟨hv, hl, hm, hd⟩ := numericSparse_eq_true_iff.mp hx
    exact (hf x.1 x.2 hv hl hm hd).2.2
  let guarded := NativeCertificate.branch (NativeCertificate.ofPolyTime hok) fast
    countSystemExhaustiveCertificate
  let polyCounter : ℕ × List (List (List ℕ)) → ℕ :=
    fun y => if numericSparse k c y then f y else countSystemExhaustive y
  have hN : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := by fun_prop
  have hB : ComputableInPolyTime B encUnary encUnary := by unfold B; fun_prop
  obtain ⟨poly, qInit, polySys, hpoly, hqInit, hpolySys, hO⟩ :=
    computableInO_sparseCNFLeafCounter (NOf := id) (BOf := B) k Ncut hN hB guarded hSpace
  obtain ⟨cTest, dTest, hTest⟩ := (NativeCertificate.ofPolyTime_isPolynomial hok).1.exists_le
  let R : ℕ × CNF ℕ → ℕ := fun x =>
    cTest * (polySys (((encProd encUnary encCNF) x).length) + 1) ^ dTest +
      A * (x.1 + 1) ^ A * 2 ^ (A * sizeParam x.1 / (Nat.log 2 x.1).sqrt)
  have hValid : ValidPolyTimeBound encUnary id B k Ncut guarded polySys R := by
    intro x hent sys hsys hlen
    obtain ⟨_, _, _, hge0, hlen0⟩ := entersSparseFastPath_eq_true_iff.mp hent
    have hge : 2 ^ weightK ≤ x.1 := (Nat.le_max_right _ _).trans hge0
    have hnum : numericSparse k c (x.1, sys) = true := numericSparse_eq_true_iff.mpr
      ⟨fun eq heq m hm v hv => ((hsys.2 eq heq).2.2 m hm).2 v hv,
        (hsys.1).trans (Nat.mul_le_mul_right _ (by omega : 6 ≤ c)),
        fun eq heq => ((hsys.2 eq heq).2.1).trans
          (by simpa [initialRowWeightBound] using weight_le_clog_pow k hge (by simp [B]) hlen0),
        fun eq heq m hm => ((hsys.2 eq heq).2.2 m hm).1⟩
    obtain ⟨hv, hl, hm, hd⟩ := numericSparse_eq_true_iff.mp hnum
    simp only [guarded, NativeCertificate.branch_time, id_eq, hnum, R]
    exact Nat.add_le_add ((hTest (x.1, sys)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) _))) (hf x.1 sys hv hl hm hd).2.1
  have hcomp := hO R hValid
  obtain ⟨cP, dP, hPb⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  obtain ⟨cQ, dQ, hQb⟩ := Cslib.polynomiallyBounded_iff_le.mp hqInit
  obtain ⟨cS, dS, hSb⟩ := Cslib.polynomiallyBounded_iff_le.mp hpolySys
  obtain ⟨Cpoly, hCpoly⟩ := exists_fastPolylog_rpow k cQ dQ (by omega)
  let Cextra := cTest * (cS + 1) ^ dTest + A + 1
  let deg := A + dS * dTest
  let eBig := cP + Cextra + deg + dP + 3
  let Cbig := Cpoly + 16 * A + 1
  refine ⟨sparseCNFLeafCounter id B k Ncut polyCounter,
      sparseCNFTimeBound encUnary id B k Ncut poly qInit R,
      fun x => poly (((encProd encUnary encCNF) x).length), Cbig, eBig, cP, dP, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [polyCounter, guarded] using hcomp
  · intro n ψ hw hsub hdom
    have hdom' : ψ.length ≤ B n * n ∨ ψ = [] ∨ [] ∈ ψ ∨ n < Ncut := by
      rcases hdom with hlt | hlen
      · exact Or.inr <| Or.inr <| Or.inr <| lt_of_lt_of_le hlt <|
          (Nat.le_max_left n₀ 20).trans (Nat.le_max_left _ _)
      · exact Or.inl (by simpa [B] using hlen)
    refine sparseCNFLeafCounter_eq_modelCount (NOf := id) (BOf := B) (p := n)
      hw hsub hdom' fun _ sys hsys => ?_
    have hcan eq (heq : eq ∈ sys) : IsCanonicalEquation eq := (hsys.2 eq heq).1
    have hvars eq (heq : eq ∈ sys) m (hm : m ∈ eq) v (hv : v ∈ m) : v < n :=
      ((hsys.2 eq heq).2.2 m hm).2 v hv
    by_cases hnum : numericSparse k c (n, sys) = true
    · obtain ⟨hv, hl, hm, hd⟩ := numericSparse_eq_true_iff.mp hnum
      simp only [polyCounter, hnum, id]
      rw [(hf n sys hv hl hm hd).1, rootCount_eq_commonZeroCount hcan hvars]
      unfold equationToFinset toFinsetEquation; rfl
    · simp only [polyCounter, hnum, id_eq]
      exact countSystemExhaustive_eq_commonZeroCount fun eq heq => ⟨hcan eq heq, hvars eq heq⟩
  · intro x
    by_cases hent : entersSparseFastPath k Ncut x.1 (B x.1) x.2 = true
    · obtain ⟨_, _, _, hNge, hmLen⟩ := entersSparseFastPath_eq_true_iff.mp hent
      have hRform (y : ℕ × CNF ℕ) : R y =
          cTest * (polySys (((encProd encUnary encCNF) y).length) + 1) ^ dTest +
            A * (y.1 + 1) ^ A * 2 ^ (A * sizeParam y.1 / (Nat.log 2 y.1).sqrt) := by
        simp [R, sizeParam]
      exact sharpLeafFast_le (A := A) (cTest := cTest) (dTest := dTest)
        (hR := hRform) (hBform := fun _ => rfl)
        (heBig := rfl) (hCbig := by omega) hPb hQb hSb hCpoly x
        (((Nat.le_max_right n₀ 20).trans (Nat.le_max_left _ _)).trans hNge) hmLen _
        (by simp [sparseCNFTimeBound, hent, candidateTupleCount, greedyRowListLength, B])
    · exact sharpLeafSlow_le hPb (by omega) x _ (by simp [sparseCNFTimeBound,
        show entersSparseFastPath k Ncut x.1 (B x.1) x.2 = false by simpa using hent])
  · exact fun x => hPb _
  · exact fun x => sparseCNFLeafCounter_le_two_pow_numVars id B k Ncut polyCounter x

/-- Inverse group budget `max 1 ⌈√⌈log₂ n⌉⌉`, the `M = 1` heavy-incidence cutoff. -/
private def budget (n : ℕ) : ℕ := max 1 (heavyIncidenceCutoff 1 n)

private theorem budget_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Nat.sqrt (Nat.clog 2 n) ≤ budget n ∧ budget n ≤ Nat.sqrt (Nat.clog 2 n) + 1 := by
  have hn0 : (0 : ℕ) < n := by omega
  have hdiv : ⌈((1 : ℕ) : ℝ) / (n : ℝ)⌉₊ = 1 := by
    refine (Nat.ceil_eq_iff (by decide : (1 : ℕ) ≠ 0)).mpr ⟨?_, ?_⟩
    · rw [show (((1 : ℕ) - 1 : ℕ) : ℝ) = 0 by simp, Nat.cast_one]
      exact div_pos one_pos (by exact_mod_cast hn0)
    · rw [Nat.cast_one, div_le_one (by exact_mod_cast hn0)]
      exact_mod_cast hn
  have hcut := heavyIncidenceCutoff_eq_ceil_mul (M := 1) hn
  rw [hdiv, Nat.one_mul] at hcut
  have hfloor : ⌊Real.sqrt (Nat.clog 2 n)⌋₊ = Nat.sqrt (Nat.clog 2 n) :=
    Real.nat_floor_real_sqrt_eq_nat_sqrt
  rw [← hfloor]
  constructor
  · rw [budget, hcut]
    exact (Nat.floor_le_ceil _).trans (Nat.le_max_right _ _)
  · rw [budget, hcut]
    exact (Nat.max_le).mpr ⟨by omega, Nat.ceil_le_floor_add_one _⟩

private theorem computableInPolyTime_budget :
    ComputableInPolyTime budget encUnary encNat := by
  have hconst : ComputableInPolyTime (fun _ : ℕ => (1 : ℕ)) encUnary encNat := by fun_prop
  exact ComputableInPolyTime.binary_max' hconst
    (ParameterCheck.computableInPolyTime_heavyIncidenceCutoff_apply hconst
      ComputableInPolyTime.unary_to_binary)

/-- The occurrence bound of a threshold base at most `(2A) t²`, with `t ≤ 2 √λ`,
is at most `k (2A)^(k-1) 2^(2k-1) λ^(k-1)`. -/
private theorem occBound_le_scaled (k : ℕ) (hk : 2 ≤ k) (A t lam : ℕ) (ht1 : 1 ≤ t)
    (hts : t ≤ 2 * Nat.sqrt lam) (base : ℕ → ℕ)
    (hA : ∀ B, 1 ≤ B → base B ≤ A * B * (Nat.clog 2 B + 1))
    (hpos : 2 ≤ base t) :
    occBound k (base t) ≤
      k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1) * lam ^ (k - 1) := by
  set M := base t
  set D := k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1)
  have hM : M ≤ (2 * A) * t ^ 2 := by
    calc M ≤ A * t * (Nat.clog 2 t + 1) := hA t ht1
      _ ≤ A * t * (2 * t) := Nat.mul_le_mul_left _ (by
          calc Nat.clog 2 t + 1 ≤ t + 1 := Nat.add_le_add_right (Nat.clog_le_self 2 t) _
            _ ≤ 2 * t := by omega)
      _ = (2 * A) * t ^ 2 := by ring
  have hsum : ∑ j ∈ Finset.range k, M ^ j ≤ k * M ^ (k - 1) := by
    calc ∑ j ∈ Finset.range k, M ^ j
      ≤ ∑ j ∈ Finset.range k, M ^ (k - 1) := by
          refine Finset.sum_le_sum fun j hj =>
            Nat.pow_le_pow_right (show 0 < M by omega) ?_
          have := Finset.mem_range.mp hj
          omega
      _ = k * M ^ (k - 1) := by simp [Finset.sum_const, Finset.card_range]
  have hpow : M ^ (k - 1) ≤ (2 * A) ^ (k - 1) * t ^ (2 * (k - 1)) := by
    calc M ^ (k - 1) ≤ ((2 * A) * t ^ 2) ^ (k - 1) := Nat.pow_le_pow_left hM _
      _ = (2 * A) ^ (k - 1) * t ^ (2 * (k - 1)) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have htpow : t ^ (2 * (k - 1)) ≤ 2 ^ (2 * (k - 1)) * lam ^ (k - 1) := by
    calc t ^ (2 * (k - 1)) ≤ (2 * Nat.sqrt lam) ^ (2 * (k - 1)) := Nat.pow_le_pow_left hts _
      _ = 2 ^ (2 * (k - 1)) * (Nat.sqrt lam ^ 2) ^ (k - 1) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ 2 ^ (2 * (k - 1)) * lam ^ (k - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sqrt_le' lam) _)
  have hocc : occBound k M ≤ D * lam ^ (k - 1) := by
    calc occBound k M = 2 * ∑ j ∈ Finset.range k, M ^ j := by
          simp [occBound, countingThreshold]
      _ ≤ 2 * (k * M ^ (k - 1)) := Nat.mul_le_mul_left _ hsum
      _ ≤ 2 * (k * ((2 * A) ^ (k - 1) * (2 ^ (2 * (k - 1)) * lam ^ (k - 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (hpow.trans (Nat.mul_le_mul_left _ htpow)))
      _ = D * lam ^ (k - 1) := by
          have htwo : 2 * 2 ^ (2 * (k - 1)) = 2 ^ (2 * k - 1) := by
            calc 2 * 2 ^ (2 * (k - 1))
                = 2 ^ 1 * 2 ^ (2 * (k - 1)) := by rw [Nat.pow_one]
              _ = 2 ^ (1 + 2 * (k - 1)) := by rw [← Nat.pow_add]
              _ = 2 ^ (2 * k - 1) := by congr 1; omega
          dsimp [D]
          calc 2 * (k * ((2 * A) ^ (k - 1) * (2 ^ (2 * (k - 1)) * lam ^ (k - 1))))
              = k * (2 * A) ^ (k - 1) * (2 * 2 ^ (2 * (k - 1))) * lam ^ (k - 1) := by ring
            _ = k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1) * lam ^ (k - 1) := by rw [htwo]
  exact hocc

/-- Past an explicit logarithmic threshold, one more than the occurrence bound of the
`⌈√⌈log₂ n⌉⌉` schedule fits in `⌈log₂ (n + 2)⌉ ^ k`. -/
private theorem occBound_add_one_le_clog_pow (k : ℕ) (hk : 2 ≤ k) (A : ℕ) (base : ℕ → ℕ)
    (hA : ∀ B, 1 ≤ B → base B ≤ A * B * (Nat.clog 2 B + 1))
    (hpos : ∀ B, 1 ≤ B → 2 ≤ base B) {n : ℕ}
    (hn : k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1) + 1 ≤ Nat.clog 2 n) :
    occBound k (base (budget n)) + 1 ≤ Nat.clog 2 (n + 2) ^ k := by
  set lam := Nat.clog 2 n
  set t := budget n
  set M := base t
  set D := k * (2 * A) ^ (k - 1) * 2 ^ (2 * k - 1)
  have hlam : D + 1 ≤ lam := hn
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have : Nat.clog 2 0 = 0 := by decide
    simp [lam, this] at hlam
  have ⟨_hsqrt, hup⟩ := budget_sqrt hn1
  have ht1 : 1 ≤ t := le_max_left _ _
  have hts : t ≤ 2 * Nat.sqrt lam := by
    have hs : 1 ≤ Nat.sqrt lam := Nat.succ_le_of_lt (Nat.sqrt_pos.mpr (by omega : 0 < lam))
    calc t ≤ Nat.sqrt lam + 1 := hup
      _ ≤ 2 * Nat.sqrt lam := by omega
  have hocc := occBound_le_scaled k hk A t lam ht1 hts base hA (hpos t ht1)
  have hone : 1 ≤ lam ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  calc occBound k M + 1 ≤ D * lam ^ (k - 1) + 1 := Nat.add_le_add_right hocc _
    _ ≤ (D + 1) * lam ^ (k - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left hone _
    _ ≤ lam * lam ^ (k - 1) := Nat.mul_le_mul_right _ hlam
    _ = lam ^ k := by rw [← Nat.pow_succ']; congr 1; omega
    _ ≤ Nat.clog 2 (n + 2) ^ k :=
        Nat.pow_le_pow_left (Nat.clog_mono_right _ (Nat.le_add_right _ _)) _

private theorem computableInPolyTime_threshold (k : ℕ) :
    ComputableInPolyTime
      (fun (n, j, count) =>
        decide (countingThreshold (countingThresholdBase k (budget n)) j ≤ count))
      (encProd encUnary (encProd encUnary encUnary)) encBool :=
  computableInPolyTime_countingThreshold_le_binary.comp
    ((((computableInPolyTime_countingThresholdBase k).comp computableInPolyTime_budget).comp
        (by polytime : ComputableInPolyTime (fun (n, _j, _count) => n)
          (encProd encUnary (encProd encUnary encUnary)) encUnary)).prod
      (snd encUnary (encProd encUnary encUnary)))

/-- Depth of the `⌈√⌈log₂ n⌉⌉` schedule is polynomial in the encoding length. -/
private theorem polyBounded_depth (k : ℕ) (hk : 2 ≤ k) :
    PolyBounded (fun x : (ℕ × CNF ℕ) => ((encProd encUnary encCNF) x).length)
      (fun x => countingDepthCoeff k (countingThresholdBase k (budget x.1))) := by
  obtain ⟨A, hA⟩ := exists_countingThresholdBase_le_mul_clog hk
  let C := countingBChoiceCoeff k * (2 * A + 2) ^ k
  refine PolyBounded.of_forall_le C (2 * k) fun x => ?_
  set n := x.1
  have hbudget : budget n ≤ n + 2 := by
    cases n with
    | zero => simp [budget, show heavyIncidenceCutoff 1 0 = 0 by decide]
    | succ n =>
      exact (((budget_sqrt (Nat.succ_pos n)).2.trans
        (Nat.add_le_add_right (Nat.sqrt_le_self _) _)).trans
        ((Nat.add_le_add_right (Nat.clog_le_self 2 _) _).trans (by omega)))
  have ht : 1 ≤ budget n := le_max_left _ _
  have hM : countingThresholdBase k (budget n) ≤ (2 * A + 2) * (n + 2) ^ 2 := by
    have hclog : Nat.clog 2 (budget n) + 1 ≤ n + 3 :=
      (Nat.add_le_add_right (Nat.clog_le_self 2 _) _).trans (by omega)
    calc countingThresholdBase k (budget n)
        ≤ A * (n + 2) * (n + 3) := (hA _ ht).trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbudget) hclog)
      _ ≤ A * (n + 2) * (2 * (n + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * A) * (n + 2) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hdepth := countingDepthCoeff_le_mul_pow (k := k)
    (M := countingThresholdBase k (budget n))
    (le_trans (by decide : 1 ≤ 2) (two_le_countingThresholdBase k (budget n)))
  have hn : n + 2 ≤ ((encProd encUnary encCNF) x).length + 1 := by
    simpa [n] using (by enc_len : x.1 + 2 ≤ ((encProd encUnary encCNF) x).length + 1)
  have hpow : countingThresholdBase k (budget n) ^ (k - 2) ≤
      (2 * A + 2) ^ k * (n + 2) ^ (2 * k) := by
    calc _ ≤ ((2 * A + 2) * (n + 2) ^ 2) ^ (k - 2) := Nat.pow_le_pow_left hM _
      _ = (2 * A + 2) ^ (k - 2) * (n + 2) ^ (2 * (k - 2)) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega))
  calc countingDepthCoeff k _ ≤ countingBChoiceCoeff k *
        ((2 * A + 2) ^ k * (n + 2) ^ (2 * k)) := hdepth.trans (Nat.mul_le_mul_left _ hpow)
    _ = C * (n + 2) ^ (2 * k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)

/-- A valid declared input's encoding is polynomial in `n + m`. `n` is the unary declared count. -/
theorem enc_declared_le {k n : ℕ} {ψ : CNF ℕ} (hv : validDeclaredInput k n ψ = true) :
    ((encProd encUnary encCNF) (n, ψ)).length + 1 ≤ (n + ψ.length + 2) ^ (10 * k + 14) := by
  have ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
  have hlit (c : Clause ℕ) (hc : c ∈ ψ) (lit : ℕ × Bool) (hl : lit ∈ c) :
      (encProd encNat encBool lit).length ≤ 2 * n + 4 := by
    rw [length_encProd]
    have hvlt : lit.1 < n := by
      have hvmem : lit.1 ∈ ψ.vars := CNF.mem_vars.2 ⟨c, hc, lit.2, hl⟩
      exact Finset.mem_range.mp (hsub (List.mem_toFinset.mpr hvmem))
    have hsize : (encNat lit.1).length ≤ lit.1 := by
      change (Nat.bits lit.1).length ≤ lit.1
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr lit.1.lt_two_pow_self
    have hbool : (encBool lit.2).length ≤ 1 := by simp [encBool]
    omega
  have hclause (c : Clause ℕ) (hc : c ∈ ψ) :
      (encList (encProd encNat encBool) c).length ≤ (k + 1) * (4 * n + 9) := by
    calc _ ≤ c.length * (2 * (2 * n + 4) + 1) := length_encList_le _ _ (hlit c hc)
      _ = c.length * (4 * n + 9) := by ring
      _ ≤ k * (4 * n + 9) := Nat.mul_le_mul_right _ (hw c hc)
      _ ≤ (k + 1) * (4 * n + 9) := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hcnf : (encCNF ψ).length ≤ ψ.length * (2 * ((k + 1) * (4 * n + 9)) + 1) :=
    length_encList_le _ ψ fun c hc => hclause c hc
  let B := n + ψ.length + 2
  have hB : 2 ≤ B := by omega
  have hpair : ((encProd encUnary encCNF) (n, ψ)).length + 1 =
      2 * n + 2 + (encCNF ψ).length := by
    rw [length_encProd]; enc_len
  have hwide : 2 * ((k + 1) * (4 * n + 9)) + 1 ≤ (10 * (k + 1) + 1) * B := by
    have hnB : n ≤ B := by omega
    have : (k + 1) * (4 * n + 9) ≤ (k + 1) * (5 * B) := by
      gcongr
      omega
    nlinarith
  have hquad : ((encProd encUnary encCNF) (n, ψ)).length + 1 ≤ (10 * k + 12) * B ^ 2 := by
    have hsq : 2 * B ≤ B ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hB
    have hm : ψ.length ≤ B := by omega
    calc ((encProd encUnary encCNF) (n, ψ)).length + 1
        = 2 * n + 2 + (encCNF ψ).length := hpair
      _ ≤ 2 * B + ψ.length * (2 * ((k + 1) * (4 * n + 9)) + 1) := by
          omega
      _ ≤ 2 * B + ψ.length * ((10 * (k + 1) + 1) * B) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hwide) _
      _ ≤ B ^ 2 + (10 * (k + 1) + 1) * B ^ 2 := by
          have hmul : ψ.length * ((10 * (k + 1) + 1) * B) ≤
              (10 * (k + 1) + 1) * B ^ 2 := by
            rw [Nat.mul_left_comm]
            refine Nat.mul_le_mul_left _ ?_
            rw [Nat.pow_two]
            exact Nat.mul_le_mul_right _ hm
          exact Nat.add_le_add hsq hmul
      _ = (10 * k + 12) * B ^ 2 := by ring
  exact hquad.trans (Nat.mul_pow_le_pow_of_add_le hB (by omega))

/-- `(2 : ℝ) ^ (C · (s + 1)) = 2 ^ C · (2 : ℝ) ^ (C · s)`. -/
private theorem leafExponent_shift {Tg : (ℕ × CNF ℕ) → ℕ} {Cg eg : ℕ}
    (htime : ∀ y, (Tg y : ℝ) ≤ ((((encProd encUnary encCNF) y).length : ℝ) + 1) ^ eg *
      (2 : ℝ) ^ ((Cg : ℝ) * (sharpCountingExponent y.1 + 1))) (y : (ℕ × CNF ℕ)) :
    (Tg y : ℝ) ≤ ((2 ^ Cg : ℕ) : ℝ) * ((((encProd encUnary encCNF) y).length : ℝ) + 1) ^ eg *
      (2 : ℝ) ^ ((Cg : ℝ) * sharpCountingExponent y.1) := by
  set s := sharpCountingExponent y.1
  set L : ℝ := (((encProd encUnary encCNF) y).length : ℝ) + 1
  have hpow : (2 : ℝ) ^ ((Cg : ℝ) * (s + 1)) =
      ((2 ^ Cg : ℕ) : ℝ) * (2 : ℝ) ^ ((Cg : ℝ) * s) := by
    rw [mul_add, mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm,
      Real.rpow_natCast, Nat.cast_pow, Nat.cast_two]
  calc (Tg y : ℝ) ≤ L ^ eg * (2 : ℝ) ^ ((Cg : ℝ) * (s + 1)) := by simpa [s, L] using htime y
    _ = ((2 ^ Cg : ℕ) : ℝ) * L ^ eg * (2 : ℝ) ^ ((Cg : ℝ) * s) := by rw [hpow]; ring

/-- One more than the round count of the `⌈√⌈log₂ n⌉⌉` schedule is
`2 ^ (19 · sharpCountingExponent n)`, up to the constant `2 ^ 22`. -/
private theorem rounds_add_one_le_sharp {k : ℕ} {x : ℕ × CNF ℕ}
    (hv : validDeclaredInput k x.1 x.2 = true) :
    ((2 ^ (x.2.distinctVars.length / budget x.1 + 2) + 1 : ℕ) : ℝ) ≤
      ((2 ^ 22 : ℕ) : ℝ) * (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) := by
  have hform : rounds (budget x.1) x.2 =
      2 ^ (x.2.distinctVars.length / budget x.1 + 2) := by
    simp [rounds]
  rw [← hform]
  have hvars : x.2.numVars ≤ x.1 := schedule_numVars_le hv
  have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (sharpCountingExponent_nonneg _))
  by_cases h20 : 20 ≤ x.1
  · have hs := one_le_sharpCountingExponent (n := x.1) (by omega)
    have hdiv := div_mul_clog_le_sharpCountingExponent (n := x.1) (by omega)
    have ⟨hge, _⟩ := budget_sqrt (by omega : 1 ≤ x.1)
    have hsqrt : 1 ≤ Nat.sqrt (Nat.clog 2 x.1) := by
      refine Nat.succ_le_of_lt (Nat.sqrt_pos.mpr ?_)
      exact Nat.clog_pos (by decide) (by omega)
    have hquot : x.1 / budget x.1 ≤ x.1 / Nat.sqrt (Nat.clog 2 x.1) := by
      refine (Nat.le_div_iff_mul_le hsqrt).mpr ?_
      calc (x.1 / budget x.1) * Nat.sqrt (Nat.clog 2 x.1)
          ≤ (x.1 / budget x.1) * budget x.1 := Nat.mul_le_mul_left _ hge
        _ ≤ x.1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have hlog : Nat.sqrt (Nat.log 2 x.1) ≤
        Nat.sqrt (Nat.clog 2 x.1) * Nat.clog 2 (Nat.clog 2 x.1) := by
      have hclog : 1 ≤ Nat.clog 2 (Nat.clog 2 x.1) := by
        refine Nat.succ_le_of_lt (Nat.clog_pos (by decide) ?_)
        refine Nat.lt_of_not_le fun h => ?_
        have := (Nat.clog_le_iff_le_pow (by decide)).mp h
        omega
      exact (Nat.sqrt_le_sqrt (Nat.log_le_clog _ _)).trans
        (Nat.le_mul_of_pos_right _ hclog)
    have hreal : ((x.1 / budget x.1 : ℕ) : ℝ) ≤ 16 * sharpCountingExponent x.1 := by
      have hrpos : 0 < Nat.sqrt (Nat.log 2 x.1) :=
        Nat.sqrt_pos.mpr (Nat.log_pos (by decide) (by omega))
      have hcross : ((x.1 : ℝ) / Nat.sqrt (Nat.clog 2 x.1)) ≤
          ((x.1 * Nat.clog 2 (Nat.clog 2 x.1) : ℕ) : ℝ) /
            (Nat.sqrt (Nat.log 2 x.1) : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hsqrt) (by exact_mod_cast hrpos)]
        have hlogR : (Nat.sqrt (Nat.log 2 x.1) : ℝ) ≤
            (Nat.sqrt (Nat.clog 2 x.1) : ℝ) * (Nat.clog 2 (Nat.clog 2 x.1) : ℝ) := by
          exact_mod_cast hlog
        have hmul := mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg x.1)
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
      exact (Nat.cast_le.mpr hquot).trans <|
        Nat.cast_div_le.trans (hcross.trans hdiv)
    have hexp : ((x.1 / budget x.1 + 3 : ℕ) : ℝ) ≤
        19 * sharpCountingExponent x.1 := by
      have h3 : (3 : ℝ) ≤ 3 * sharpCountingExponent x.1 := by
        simpa using mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 3)
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith
    have hpow : rounds (budget x.1) x.2 + 1 ≤ 2 ^ (x.1 / budget x.1 + 3) := by
      rw [rounds, CNF.length_distinctVars]
      calc 2 ^ (x.2.numVars / budget x.1 + 2) + 1
          ≤ 2 ^ (x.2.numVars / budget x.1 + 2) + 2 ^ (x.2.numVars / budget x.1 + 2) := by
            exact Nat.add_le_add_left Nat.one_le_two_pow _
        _ = 2 ^ (x.2.numVars / budget x.1 + 3) := by
            rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
        _ ≤ 2 ^ (x.1 / budget x.1 + 3) :=
            Nat.pow_le_pow_right (by decide)
              (Nat.add_le_add_right (Nat.div_le_div_right hvars) _)
    calc ((rounds (budget x.1) x.2 + 1 : ℕ) : ℝ)
        ≤ ((2 ^ (x.1 / budget x.1 + 3) : ℕ) : ℝ) := Nat.cast_le.mpr hpow
      _ = (2 : ℝ) ^ ((x.1 / budget x.1 + 3 : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (19 * sharpCountingExponent x.1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ ((2 ^ 22 : ℕ) : ℝ) * (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _)
            (by exact_mod_cast (show 1 ≤ 2 ^ 22 by decide))
  · have hsmall : rounds (budget x.1) x.2 + 1 ≤ 2 ^ 22 := by
      rw [rounds, CNF.length_distinctVars]
      have hdiv : x.2.numVars / budget x.1 + 2 ≤ 21 := by
        have : x.2.numVars ≤ 19 := by omega
        exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans this) _
      calc 2 ^ (x.2.numVars / budget x.1 + 2) + 1 ≤ 2 ^ 21 + 1 :=
            Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hdiv) _
        _ ≤ 2 ^ 22 := by decide
    calc ((rounds (budget x.1) x.2 + 1 : ℕ) : ℝ)
        ≤ ((2 ^ 22 : ℕ) : ℝ) := Nat.cast_le.mpr hsmall
      _ ≤ ((2 ^ 22 : ℕ) : ℝ) * (2 : ℝ) ^ ((19 : ℝ) * sharpCountingExponent x.1) := by
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) hpos

/-- The schedule counter's encoding-length time bound is polynomial in `n + m` times
`2 ^ ((A + 1) · sharpCountingExponent n)`. -/
private theorem arbitraryDensityTime_le {k : ℕ} {T : ℕ × CNF ℕ → ℕ} {Aj c e : ℕ}
    (hTenc : ∀ x : ℕ × CNF ℕ, (T x : ℝ) ≤
      c * ((2 : ℝ) ^ ((Aj : ℝ) * sharpCountingExponent x.1) *
        ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e) + c)
    {x : ℕ × CNF ℕ} (hn : 20 ≤ x.1) (hv : validDeclaredInput k x.1 x.2 = true) :
    (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ (c + 2 * (10 * k + 14) * e) *
      (2 : ℝ) ^ (((Aj + 1 : ℕ) : ℝ) * sharpCountingExponent x.1) := by
  let E := 10 * k + 14
  have henc := enc_declared_le hv
  have hBound := hTenc x
  set B := x.1 + x.2.length + 1
  have hB : 2 ≤ B := by omega
  change (T x : ℝ) ≤ (B : ℝ) ^ (c + 2 * E * e) *
    (2 : ℝ) ^ (((Aj + 1 : ℕ) : ℝ) * sharpCountingExponent x.1)
  have hs := one_le_sharpCountingExponent (n := x.1) (by omega)
  have hsize : ((encProd encUnary encCNF) x).length + 1 ≤ (2 * B) ^ E :=
    henc.trans (Nat.pow_le_pow_left (by omega : x.1 + x.2.length + 2 ≤ 2 * B) _)
  set s : ℝ := sharpCountingExponent x.1
  have hmain : (T x : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * s) *
      ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e + c := by
    simpa [mul_assoc, s] using hBound
  have hpolyR : ((((encProd encUnary encCNF) x).length : ℝ) + 1) ^ e ≤ (B : ℝ) ^ (2 * E * e) := by
    have hpolyN : (((encProd encUnary encCNF) x).length + 1) ^ e ≤ B ^ (2 * E * e) := by
      calc (((encProd encUnary encCNF) x).length + 1) ^ e ≤ ((2 * B) ^ E) ^ e :=
            Nat.pow_le_pow_left hsize _
        _ = 2 ^ (E * e) * B ^ (E * e) := by rw [← Nat.pow_mul, Nat.mul_pow]
        _ ≤ B ^ (E * e) * B ^ (E * e) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB _)
        _ = B ^ (2 * E * e) := by rw [← Nat.pow_add]; ring
    exact_mod_cast hpolyN
  have hc : (c : ℝ) ≤ (B : ℝ) ^ c := by
    exact_mod_cast (by simpa [Nat.pow_zero] using
      (Nat.mul_pow_le_pow_of_add_le hB (show c + 0 ≤ c by omega)))
  have hfactor : (1 : ℝ) ≤ (2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Aj : ℝ) * s) :=
      Real.one_le_rpow (by norm_num)
        (mul_nonneg (Nat.cast_nonneg _) (sharpCountingExponent_nonneg x.1))
    have hBpow : (1 : ℝ) ≤ (B : ℝ) ^ (2 * E * e) :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
    exact (by norm_num : (1 : ℝ) ≤ 1 * 1).trans
      (mul_le_mul h2 hBpow (by positivity) (by positivity))
  have hexpLe : (Aj : ℝ) * s + 1 ≤ ((Aj + 1 : ℕ) : ℝ) * s := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [show (1 : ℝ) ≤ s by simpa [s] using hs]
  have hnonneg : (0 : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * s) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  calc (T x : ℝ)
      ≤ (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e) + (c : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hpolyR hnonneg]
    _ ≤ (2 : ℝ) * ((c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e)) := by
        have hcLe : (c : ℝ) ≤ (c : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) hfactor
        linarith
    _ ≤ (2 : ℝ) * ((B : ℝ) ^ c * (2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e)) := by
        gcongr
    _ = (B : ℝ) ^ (c + 2 * E * e) * (2 : ℝ) ^ ((Aj : ℝ) * s + 1) := by
        have hpowB : (B : ℝ) ^ c * (B : ℝ) ^ (2 * E * e) = (B : ℝ) ^ (c + 2 * E * e) := by
          rw [← pow_add]
        have hpow2 : (2 : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * s) = (2 : ℝ) ^ ((Aj : ℝ) * s + 1) := by
          rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
        calc (2 : ℝ) * ((B : ℝ) ^ c * (2 : ℝ) ^ ((Aj : ℝ) * s) * (B : ℝ) ^ (2 * E * e))
            = (B : ℝ) ^ c * (B : ℝ) ^ (2 * E * e) *
                ((2 : ℝ) * (2 : ℝ) ^ ((Aj : ℝ) * s)) := by ring
          _ = _ := by rw [hpowB, hpow2]
    _ ≤ (B : ℝ) ^ (c + 2 * E * e) * (2 : ℝ) ^ (((Aj + 1 : ℕ) : ℝ) * s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexpLe)
          (by positivity)

/-- **Arbitrary-density bound of Appendix D.3, as a step.** Not Theorem 1.1.
`ContractionCounting.exists_modelCounter` already gives the fixed-density half on `CNF.numVars`.
The declared-variable linear-density lift and one machine that meets both halves are
`Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`, which proves Theorem 1.1.
For every `k` there is a total declared counter, built at width `max 2 k`.
On a valid input it returns the model count over the declared variables, in time polynomial in
`n + m` times `2 ^ (C · sharpCountingExponent n)` once `n ≥ 20`, and in polynomial workspace. -/
theorem exists_arbitraryDensityCounter (k : ℕ) :
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (C e a b : ℕ),
      ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        CNF.modelCountOn x.2 (Finset.range x.1) else 0) ∧
      (∀ x, 20 ≤ x.1 → validDeclaredInput k x.1 x.2 = true →
        (T x : ℝ) ≤ ((x.1 + x.2.length + 1 : ℕ) : ℝ) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1)) ∧
      (∀ x, validDeclaredInput k x.1 x.2 = true →
        S x ≤ a * (x.1 + x.2.length + 1) ^ b) := by
  let K := max 2 k
  have hK2 : 2 ≤ K := Nat.le_max_left _ _
  have hKk : k ≤ K := Nat.le_max_right _ _
  obtain ⟨A, hA⟩ := exists_countingThresholdBase_le_mul_clog hK2
  let Dcap := K * (2 * A) ^ (K - 1) * 2 ^ (2 * K - 1)
  let nLeaf := 2 ^ (Dcap + 1)
  obtain ⟨g, Tg, Sg, Cg, eg, ag, bg, hg, hcorrect, htime, hspace, hcap⟩ :=
    exists_sharpLeafMachine K hK2 nLeaf
  let MOf (n : ℕ) := countingThresholdBase K (budget n)
  let D (n : ℕ) := countingDepthCoeff K (MOf n)
  let BOf (n : ℕ) := budget n
  obtain ⟨count, T, S, Aj, c, e, a, b, hcomp, hcorr, hTenc, hSenc⟩ :=
    exists_declaredCounterOfSchedule k BOf MOf D K sharpCountingExponent
      computableInPolyTime_budget (computableInPolyTime_threshold K) (by omega : 1 ≤ K)
      (fun n => two_le_countingThresholdBase K (budget n)) hKk
      (fun n => countingTreeBound_countingThresholdBase (by omega : 1 ≤ K) (le_max_left _ _))
      (polyBounded_depth K hK2) sharpCountingExponent_nonneg hg
      (fun n ψ hw hsub hlen => by
        by_cases hlt : n < nLeaf
        · exact hcorrect n ψ (fun cl hmem => (hw cl hmem).trans hKk) hsub (Or.inl hlt)
        · have hn0 : nLeaf ≤ n := not_lt.mp hlt
          have hclog : Dcap + 1 ≤ Nat.clog 2 n := by
            calc Dcap + 1 = Nat.clog 2 (2 ^ (Dcap + 1)) :=
                  (Nat.clog_pow 2 (Dcap + 1) one_lt_two).symm
              _ ≤ Nat.clog 2 n := Nat.clog_mono_right _ hn0
          have hocc : occBound K (MOf n) + 1 ≤ Nat.clog 2 (n + 2) ^ K := by
            simpa [MOf] using
              occBound_add_one_le_clog_pow K hK2 A (countingThresholdBase K) hA
                (fun _ _ => two_le_countingThresholdBase K _) hclog
          have hcapLen : ψ.length ≤ Nat.clog 2 (n + 2) ^ K * n := by
            have hn1 : 1 ≤ n := Nat.one_le_two_pow.trans hn0
            calc ψ.length ≤ occBound K (MOf n) * n + 1 := hlen
              _ ≤ (occBound K (MOf n) + 1) * n := by
                  rw [Nat.add_mul, Nat.one_mul]
                  exact Nat.add_le_add_left hn1 _
              _ ≤ Nat.clog 2 (n + 2) ^ K * n := Nat.mul_le_mul_right _ hocc
          exact hcorrect n ψ (fun cl hmem => (hw cl hmem).trans hKk) hsub (Or.inr hcapLen))
      hcap (PolyBounded.of_forall_le ag bg hspace)
      (2 ^ Cg) eg Cg 19 (2 ^ 22)
      (fun y _ => leafExponent_shift htime y)
      (fun x hv => by simpa [rounds] using rounds_add_one_le_sharp (k := k) (x := x) hv)
  let E := 10 * k + 14
  refine ⟨count, T, S, Aj + 1, c + 2 * E * e, a * 2 ^ (E * b), E * b, hcomp, hcorr, ?_, ?_⟩
  · intro x hn hv
    exact arbitraryDensityTime_le hTenc hn hv
  · intro x hv
    set B := x.1 + x.2.length + 1
    have hsize := (enc_declared_le hv).trans
      (Nat.pow_le_pow_left (by omega : x.1 + x.2.length + 2 ≤ 2 * B) E)
    calc S x ≤ a * (((encProd encUnary encCNF) x).length + 1) ^ b := hSenc x
      _ ≤ a * ((2 * B) ^ E) ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
      _ = a * 2 ^ (E * b) * B ^ (E * b) := by rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_assoc]

/-- Concrete counts: `2 ^ 20` models of the empty formula, none of an empty clause, and zero on an
input the declared guard rejects. The `ComputableInOWithOutput` conjunct is the machine, not only
the
values. -/
private example :
    ∃ count T S, ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      count (20, []) = 2 ^ 20 ∧ count (20, [[]]) = 0 ∧
        count (20, [[(20, true)]]) = 0 := by
  obtain ⟨count, T, S, _, _, _, _, hcomp, hcount, _, _⟩ :=
    exists_arbitraryDensityCounter 2
  refine ⟨count, T, S, hcomp, ?_, ?_, ?_⟩
  · have hv : validDeclaredInput 2 20 ([] : CNF ℕ) = true := by decide
    rw [hcount (20, [])]
    simp [hv, modelCountOn_nil, Finset.card_range]
  · have hv : validDeclaredInput 2 20 ([[]] : CNF ℕ) = true := by decide
    rw [hcount (20, [[]])]
    simp [hv, modelCountOn_eq_zero_of_nil_mem (by simp : [] ∈ ([[]] : CNF ℕ))]
  · have hv : validDeclaredInput 2 20 ([[(20, true)]] : CNF ℕ) = false := by decide
    rw [hcount (20, [[(20, true)]])]
    simp [hv]

end Cslib.Complexity.ArbitraryDensityCounter
