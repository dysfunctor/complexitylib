/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.LowerBound -- shake: keep
public import CslibFrontier.Computability.Catalytic.NoncommPowering.GraySylvesterProg
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Call Complexity of Clean Powering with Central Coefficients, and the Commutative `4`-Call Program

Umbrella module re-exporting `LowerBound` and `GraySylvesterProg` (including `Theorem 34.5`),
and proving from first principles (`0` custom axioms):
1. `bckls14_commutative_four_call_z_program` (`Buhrman et al., STOC 2014, §3 / Mertz 2023, Sol. 5`):
   For every `k : ℕ`, constructs an explicit passive-output, `4`-unit-call register program over
   `ℤ` computing `x^k` cleanly in **every** commutative ring `R`.
2. `noncomm_pow_call_complexity_of_central_coeffs`: for register programs whose update polynomials
   have coefficients in a commutative ring `K` acting centrally (`RegProg K m`), `k + 1` calls are
   necessary and sufficient to compute `x^k` cleanly for `k ≥ 2`. This does not settle Problem 15
   of Mertz's survey; see below.

## Model Boundaries
- The `⌈log_2(k + 1)⌉ + 1` register count in `thm_34_5_universal_z_program` is in the
  arbitrary-degree `X`-free polynomial-shear model (`grayEpochShear` has degree `k`); Ben-Or–Cleve
  compilation to elementary degree-2 instructions and coefficient bit-length bounds are not
  formalized here.
- The `k + 1` lower bound covers only updates whose coefficients are scalars from `K`. Mertz
  (*ECCC* TR23-179, Definition 4, p. 17) lets an update add "some polynomial over all the other
  registers", which hold elements of a ring `R`, and does not restrict the coefficients to central
  scalars. Over `R = Matrix n n K` the coefficients could then be matrix units, and
  `E_{pi} * a * E_{jq} = a i j • E_{pq}` lets an update read single entries of a register. The lower
  bound says nothing about such programs, so Problem 15 (p. 34), which asks for a clean program for
  `x^k` in the non-commutative setting with linear space and constantly many calls, stays open here.
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section CommutativeComparisonAndMainTheorem

private lemma fin_k2_one_ne_add_two (k m : ℕ) (hm : m + 2 < k + 2) :
    (1 : Fin (k + 2)) ≠ ⟨m + 2, hm⟩ := fun h => by
  have hv := congrArg Fin.val h
  rw [Fin.val_one] at hv
  dsimp only at hv
  omega

private lemma fin_k2_zero_ne_add_two (k m : ℕ) (hm : m + 2 < k + 2) :
    (0 : Fin (k + 2)) ≠ ⟨m + 2, hm⟩ := fun h => by
  have hv := congrArg Fin.val h
  dsimp only [Fin.val_zero] at hv
  omega

/-- Cache/uncache shear sequence for `BCKLS14`: adds `sgn • R_1^(j+1)` to `R_{j+2}` (`j < n`). -/
private def bckls14CacheProg (k : ℕ) (sgn : ℤ) : (n : ℕ) → (hn : n ≤ k) → RegProg ℤ (k + 1)
  | 0, _ => []
  | j + 1, hn =>
      let dst : Fin (k + 2) := ⟨j + 2, by omega⟩
      let src_other : OtherReg (k + 1) dst := ⟨1, fin_k2_one_ne_add_two k j (by omega)⟩
      let w := FreeMonoid.ofList (List.replicate (j + 1) src_other)
      bckls14CacheProg k sgn j (Nat.le_of_succ_le hn) ++
        [RegInstr.shear dst (MonoidAlgebra.single w sgn)]

private lemma bckls14CacheProg_props (k : ℕ) (sgn : ℤ) :
    ∀ (n : ℕ) (hn : n ≤ k),
      let P := bckls14CacheProg k sgn n hn
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = 0 ∧
      ∀ {R : Type*} [Ring R] (x : R) (regs : Fin (k + 2) → R),
        evalProgInAlg x P regs 0 = regs 0 ∧
        evalProgInAlg x P regs 1 = regs 1 ∧
        (∀ j : Fin k, evalProgInAlg x P regs ⟨j.val + 2, by omega⟩ =
          if j.val < n then regs ⟨j.val + 2, by omega⟩ + sgn • (regs 1) ^ (j.val + 1)
          else regs ⟨j.val + 2, by omega⟩)
  | 0, _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
  | n + 1, hn => by
    obtain ⟨hP, hU, hC, hEv⟩ := bckls14CacheProg_props k sgn n (Nat.le_of_succ_le hn)
    let dst : Fin (k + 2) := ⟨n + 2, by omega⟩
    let src_other : OtherReg (k + 1) dst := ⟨1, fin_k2_one_ne_add_two k n (by omega)⟩
    let w := FreeMonoid.ofList (List.replicate (n + 1) src_other)
    refine ⟨isPassive_append hP ?_, isUnitCall_append hU (isUnitCall_shear dst _),
      by simp [bckls14CacheProg, RegInstr.isCall, hC], fun x regs => ?_⟩
    · classical
      intro I hI
      rcases List.mem_singleton.mp hI with rfl
      intro u hu v hv
      have hu_eq : u = w := by
        by_contra hne
        rw [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
          Finsupp.single_eq_of_ne hne] at hu
        exact hu rfl
      subst hu_eq
      rw [FreeMonoid.toList_ofList] at hv
      rw [List.eq_of_mem_replicate hv]
      exact (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm
    · rcases hEv x regs with ⟨h0, h1, hcache⟩
      simp only [bckls14CacheProg, evalProgInAlg_append, evalProgInAlg_cons, evalProgInAlg_nil,
        evalInstrInAlg]
      set st := evalProgInAlg x (bckls14CacheProg k sgn n (Nat.le_of_succ_le hn)) regs
      have hev_shear :
          evalShearInAlg (MonoidAlgebra.single w sgn) st = sgn • (regs 1) ^ (n + 1) := by
        simp [evalShearInAlg, w, FreeMonoid.lift_ofList, src_other, h1, zsmul_eq_mul]
      rw [hev_shear]
      refine ⟨by rw [Function.update_of_ne (fin_k2_zero_ne_add_two k n dst.isLt), h0],
        by rw [Function.update_of_ne (fin_k2_one_ne_add_two k n dst.isLt), h1], fun j => ?_⟩
      by_cases hjn : j.val = n
      · have hfin : (⟨j.val + 2, by omega⟩ : Fin (k + 2)) = dst := by ext; simp [dst, hjn]
        have hst_dst : st dst = regs ⟨j.val + 2, by omega⟩ := by
          rw [← hfin, hcache j,
            ite_eq_right_iff.mpr fun h => (by omega : ¬ j.val < n) h |>.elim]
        rw [hfin, Function.update_self, hst_dst,
          ite_eq_left_iff.mpr fun h => (h (by omega : j.val < n + 1)).elim, hfin, ← hjn]
      · have hne : (⟨j.val + 2, by omega⟩ : Fin (k + 2)) ≠ dst := fun h =>
          hjn (by have := Fin.mk.inj h; omega)
        rw [Function.update_of_ne hne, hcache j]
        simp [show (j.val < n) ↔ (j.val < n + 1) by omega]

/-- Two-call cache/uncache block `[call 1 (-1)] ++ bckls14CacheProg k sgn k ++ [call 1 1]`. -/
private def bckls14CacheBlock (k : ℕ) (sgn : ℤ) : RegProg ℤ (k + 1) :=
  [RegInstr.call 1 (-1)] ++ bckls14CacheProg k sgn k le_rfl ++ [RegInstr.call 1 1]

private lemma bckls14CacheBlock_props (k : ℕ) (sgn : ℤ) :
    let B := bckls14CacheBlock k sgn
    B.IsPassive ∧ B.IsUnitCall ∧ B.numCalls = 2 ∧
    ∀ {R : Type*} [Ring R] (x : R) (regs : Fin (k + 2) → R),
      evalProgInAlg x B regs 0 = regs 0 ∧
      evalProgInAlg x B regs 1 = regs 1 ∧
      (∀ j : Fin k, evalProgInAlg x B regs ⟨j.val + 2, by omega⟩ =
        regs ⟨j.val + 2, by omega⟩ + sgn • (regs 1 - x) ^ (j.val + 1)) := by
  obtain ⟨hP, hU, hC, hEv⟩ := bckls14CacheProg_props k sgn k le_rfl
  refine ⟨isPassive_append (isPassive_append (isPassive_call 1 (-1)) hP) (isPassive_call 1 1),
    isUnitCall_append (isUnitCall_append (isUnitCall_call 1 (Or.inr rfl)) hU)
      (isUnitCall_call 1 (Or.inl rfl)),
    by simp [bckls14CacheBlock, RegInstr.isCall, hC],
    fun x regs => ?_⟩
  simp only [bckls14CacheBlock, evalProgInAlg_append, evalProgInAlg_cons, evalProgInAlg_nil]
  set st1 := evalInstrInAlg x (RegInstr.call 1 (-1 : ℤ)) regs
  have hst1_0 : st1 0 = regs 0 := by
    simp [st1, evalInstrInAlg]
  have hst1_1 : st1 1 = regs 1 - x := by
    simp [st1, evalInstrInAlg, sub_eq_add_neg]
  have hst1_c : ∀ j : Fin k, st1 ⟨j.val + 2, by omega⟩ = regs ⟨j.val + 2, by omega⟩ := fun j => by
    simp [st1, evalInstrInAlg]
  rcases hEv x st1 with ⟨h20, h21, h2c⟩
  refine ⟨?_, ?_, fun j => ?_⟩
  · simp [evalInstrInAlg, h20, hst1_0]
  · simp [evalInstrInAlg, h21, hst1_1]
  · simp [evalInstrInAlg, h2c j, j.isLt, hst1_c j, hst1_1]

/-- Output accumulation/cancellation shear polynomial for the `BCKLS14` `4`-call program. -/
private def bckls14OutPoly (k : ℕ) (includeZeroTerm : Bool) (sgn : ℤ) : ShearPoly ℤ (k + 1) 0 :=
  let r1 : OtherReg (k + 1) 0 := ⟨1, (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm⟩
  let baseTerm : ShearPoly ℤ (k + 1) 0 :=
    if includeZeroTerm then
      MonoidAlgebra.single (FreeMonoid.ofList (List.replicate k r1)) sgn
    else 0
  let sumTerms : ShearPoly ℤ (k + 1) 0 :=
    ∑ j : Fin k,
      let rCache : OtherReg (k + 1) 0 :=
        ⟨⟨j.val + 2, by omega⟩, (fin_k2_zero_ne_add_two k j.val (by omega)).symm⟩
      let w := FreeMonoid.ofList (List.replicate (k - (j.val + 1)) r1 ++ [rCache])
      let coeff_j : ℤ := sgn * (-1) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)
      MonoidAlgebra.single w coeff_j
  baseTerm + sumTerms

/-- Output shear instruction `R_0 ← R_0 + bckls14OutPoly k includeZeroTerm sgn`. -/
private def bckls14OutShear (k : ℕ) (includeZeroTerm : Bool) (sgn : ℤ) : RegInstr ℤ (k + 1) :=
  RegInstr.shear 0 (bckls14OutPoly k includeZeroTerm sgn)

/-- Complete `BCKLS14` `4`-unit-call commutative `ℤ`-program on `k + 2` registers. -/
private def bckls14Prog (k : ℕ) : RegProg ℤ (k + 1) :=
  bckls14CacheBlock k 1 ++ [bckls14OutShear k true 1] ++
    bckls14CacheBlock k (-1) ++ [bckls14OutShear k false (-1)]

private lemma bckls14Prog_cleanlyComputesPowInAlg (k : ℕ) (R : Type*) [CommRing R] :
    CleanlyComputesPowInAlg R (bckls14Prog k) k := by
  intro x tau
  obtain ⟨-, -, -, hBlk1⟩ := bckls14CacheBlock_props k 1
  obtain ⟨-, -, -, hBlk2⟩ := bckls14CacheBlock_props k (-1)
  have heval_out : ∀ (b : Bool) (s : ℤ) (regs : Fin (k + 2) → R),
      evalShearInAlg (bckls14OutPoly k b s) regs =
        (if b then s • (regs 1) ^ k else 0) +
        ∑ j : Fin k, (s * (-1) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
          ((regs 1) ^ (k - (j.val + 1)) * regs ⟨j.val + 2, by omega⟩) := by
    intro b s regs
    unfold bckls14OutPoly evalShearInAlg
    rw [map_add, map_sum]
    congr 1
    · cases b
      · simp
      · simp only [↓reduceIte, MonoidAlgebra.lift_single, FreeMonoid.lift_ofList,
          List.map_replicate, List.prod_replicate, zsmul_eq_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [MonoidAlgebra.lift_single, FreeMonoid.ofList_append, map_mul,
        FreeMonoid.lift_ofList, List.map_replicate, List.prod_replicate,
        FreeMonoid.ofList_singleton, FreeMonoid.lift_eval_of, zsmul_eq_mul]
  rcases hBlk1 x tau with ⟨hst3_0, hst3_1, hst3_c⟩
  set st3 := evalProgInAlg x (bckls14CacheBlock k 1) tau
  set st4 := evalInstrInAlg x (bckls14OutShear k true 1) st3
  have hst4_0 : st4 0 = tau 0 + ((tau 1) ^ k +
      ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
        ((tau 1) ^ (k - (j.val + 1)) *
          (tau ⟨j.val + 2, by omega⟩ + (tau 1 - x) ^ (j.val + 1)))) := by
    dsimp only [st4, bckls14OutShear, evalInstrInAlg]
    rw [Function.update_self, hst3_0, heval_out]
    simp only [↓reduceIte, hst3_1, hst3_c, one_mul, one_smul]
  have hst4_1 : st4 1 = tau 1 := by
    dsimp only [st4, bckls14OutShear, evalInstrInAlg]
    rw [Function.update_of_ne (Fin.zero_ne_one : (0 : Fin (k + 2)) ≠ 1).symm, hst3_1]
  have hst4_c : ∀ j : Fin k, st4 ⟨j.val + 2, by omega⟩ =
      tau ⟨j.val + 2, by omega⟩ + (tau 1 - x) ^ (j.val + 1) := fun j => by
    dsimp only [st4, bckls14OutShear, evalInstrInAlg]
    rw [Function.update_of_ne (fin_k2_zero_ne_add_two k j.val (by omega)).symm, hst3_c j, one_smul]
  rcases hBlk2 x st4 with ⟨hst7_0, hst7_1, hst7_c_raw⟩
  set st7 := evalProgInAlg x (bckls14CacheBlock k (-1)) st4
  have hst7_c : ∀ j : Fin k, st7 ⟨j.val + 2, by omega⟩ = tau ⟨j.val + 2, by omega⟩ := fun j => by
    rw [hst7_c_raw j, hst4_c j, hst4_1, neg_one_smul, add_neg_cancel_right]
  have htotal : evalProgInAlg x (bckls14Prog k) tau =
      evalInstrInAlg x (bckls14OutShear k false (-1)) st7 := by
    simp [bckls14Prog, evalProgInAlg_append, st3, st4, st7]
  rw [htotal]
  refine ⟨?_, fun i => ?_⟩
  · dsimp only [bckls14OutShear, evalInstrInAlg]
    rw [Function.update_self, hst7_0, hst4_0, heval_out]
    simp_rw [hst7_1, hst4_1, hst7_c]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hbinom : (tau 1) ^ k +
        ∑ j : Fin k, ((-1 : ℤ) ^ (j.val + 1) * (Nat.choose k (j.val + 1) : ℤ)) •
          ((tau 1) ^ (k - (j.val + 1)) * (tau 1 - x) ^ (j.val + 1)) = x ^ k := by
      have hsub : x = (-(tau 1 - x)) + tau 1 := by ring
      conv_rhs => rw [hsub, add_pow]
      rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right,
        Nat.cast_one, mul_one, add_comm]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_pow (tau 1 - x), zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
      ring
    rw [← hbinom]
    sum_ring [zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_one]
  · dsimp only [bckls14OutShear, evalInstrInAlg]
    rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [show ((0 : Fin (k + 1)).succ : Fin (k + 2)) = 1 by ext; rw [Fin.val_one]; rfl,
        hst7_1, hst4_1]
    · exact hst7_c j

/-- **`BCKLS14` (`STOC 2014, §3` / Mertz 2023, Solution 5 — `4`-Call Commutative `ℤ`-Program):**
    For every `k : ℕ`, there exists an explicit passive-output, `4`-unit-call register program
    `P_comm : RegProg ℤ (k + 1)` computing `x^k` cleanly in **every** commutative ring `R`. -/
theorem bckls14_commutative_four_call_z_program (k : ℕ) :
    ∃ P_comm : RegProg ℤ (k + 1),
      P_comm.IsPassive ∧ P_comm.IsUnitCall ∧ P_comm.numCalls = 4 ∧
      ∀ (R : Type*) [CommRing R] [Algebra ℤ R], CleanlyComputesPowInAlg R P_comm k := by
  obtain ⟨hP1, hU1, hC1, -⟩ := bckls14CacheBlock_props.{0} k 1
  obtain ⟨hP2, hU2, hC2, -⟩ := bckls14CacheBlock_props.{0} k (-1)
  refine ⟨bckls14Prog k,
    isPassive_append
      (isPassive_append (isPassive_append hP1 (isPassive_shear_zero _)) hP2)
      (isPassive_shear_zero _),
    isUnitCall_append
      (isUnitCall_append (isUnitCall_append hU1 (isUnitCall_shear 0 _)) hU2)
      (isUnitCall_shear 0 _),
    by simp [bckls14Prog, bckls14OutShear, RegInstr.isCall, hC1, hC2],
    fun R _ inst => cleanlyComputesPowInAlg_int_inst inst (bckls14Prog_cleanlyComputesPowInAlg k R)⟩

/-- **Exact call complexity of clean powering with central coefficients.** Programs are
    `RegProg K m`: every update polynomial has coefficients in the commutative ring `K`, which acts
    centrally on the registers. Richer updates, such as polynomials with matrix coefficients over a
    matrix ring, are not covered, so this is not a resolution of Problem 15 of Mertz's survey
    (*ECCC* TR23-179, p. 34), whose Definition 4 does not impose this restriction.
    1. Base case `k = 1`: `0` calls impossible over every nontrivial `CommRing K`; `1` unit call
       suffices over `ℤ` (and every associative ring `R`).
    2. All-ring, unbounded-space lower bound (`k ≥ 2`): over **every** nontrivial commutative ring
       `K` (in particular every field of characteristic `p ≥ 0`) and every `m ≥ 0`, no `C`-call
       clean register program (`C ≤ k`, active or passive, any finite polynomial degree) computes
       `X^k` (not even on upper-triangular matrices in `Matrix (Fin (k + 1)) (Fin (k + 1)) K`,
       where the coefficients are still scalars from `K`, not matrices).
    3. Universal division-free `(k + 1)`-call upper bound (`k ≥ 2`) & commutative separation:
       an explicit passive-output, `(k + 1)`-unit-call `ℤ`-program on `⌈log_2(k + 1)⌉ + 1` registers
       (in the arbitrary-degree `X`-free polynomial-shear model, without formalizing Ben-Or–Cleve
       degree-2 compilation or coefficient bit-length bounds) computes `x^k` cleanly over **every**
       associative ring `R` with `1` (and over `FreeAlg K _`), whereas `4` unit calls over `ℤ`
       suffice over every commutative ring `R` for all `k : ℕ`. -/
theorem noncomm_pow_call_complexity_of_central_coeffs :
    ((∀ (K : Type*) [CommRing K] [Nontrivial K] (m : ℕ) (P : RegProg K m),
        P.numCalls = 0 → ¬ CleanlyComputesPowFree P 1) ∧
      ∃ P₁ : RegProg ℤ 0, P₁.IsPassive ∧ P₁.IsUnitCall ∧ P₁.numCalls = 1 ∧
        CleanlyComputesPowFree P₁ 1 ∧
        ∀ (R : Type*) [Ring R] [Algebra ℤ R], CleanlyComputesPowInAlg R P₁ 1) ∧
    (∀ (K : Type*) [CommRing K] [Nontrivial K] {k : ℕ}, 2 ≤ k →
      (∀ (m : ℕ) (P : RegProg K m), P.numCalls ≤ k →
        ¬ CleanlyComputesPowFree P k ∧ ¬ CleanlyComputesPowUpperTri P (k + 1) k) ∧
      (∃ P_K : RegProg K (Nat.clog 2 (k + 1)),
        P_K.IsPassive ∧ P_K.IsUnitCall ∧ P_K.numCalls = k + 1 ∧
        CleanlyComputesPowFree P_K k)) ∧
    (∀ {k : ℕ}, 2 ≤ k →
      ∃ P_Z : RegProg ℤ (Nat.clog 2 (k + 1)),
        P_Z.IsPassive ∧ P_Z.IsUnitCall ∧ P_Z.numCalls = k + 1 ∧
        CleanlyComputesPowFree P_Z k ∧
        ∀ (R : Type*) [Ring R] [Algebra ℤ R], CleanlyComputesPowInAlg R P_Z k) ∧
    (∀ k : ℕ,
      ∃ P_comm : RegProg ℤ (k + 1),
        P_comm.IsPassive ∧ P_comm.IsUnitCall ∧ P_comm.numCalls = 4 ∧
        ∀ (R : Type*) [CommRing R] [Algebra ℤ R], CleanlyComputesPowInAlg R P_comm k) := by
  refine ⟨⟨fun K _ _ m P h0 => thm_1_1_1_base_case_k1.{_, 0}.1 K m P h0,
    thm_1_1_1_base_case_k1.{0, _}.2⟩,
    ?_, fun hk => thm_34_5_universal_z_program hk,
    fun k => bckls14_commutative_four_call_z_program k⟩
  intro K _ _ k hk
  refine ⟨fun m P hCk => ⟨thm_34_3_allC_lower_bound hk hCk,
    cor_34_4_upper_tri_matrix_obstruction hk hCk⟩, ?_⟩
  obtain ⟨P_Z, hP, hU, hC, -, hAllR⟩ := thm_34_5_universal_z_program hk
  refine ⟨mapProgInt K P_Z, mapProgInt_isPassive K hP, mapProgInt_isUnitCall K hU,
    (mapProgInt_numCalls K P_Z).trans hC, ?_⟩
  have hFreeK := hAllR (FreeAlg K (Nat.clog 2 (k + 1))) (genX K _) (initRegsFree K _)
  unfold CleanlyComputesPowFree evalProgFree
  rwa [evalProgInAlg_mapProgInt]

end CommutativeComparisonAndMainTheorem
end Cslib.Catalytic.NoncommPowering

end
