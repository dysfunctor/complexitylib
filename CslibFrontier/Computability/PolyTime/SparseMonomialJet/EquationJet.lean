/-
Copyright (c) 2026 Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.CNF.SparsePolyCompile
public import CslibFrontier.Computability.PolyTime.ParityFactorEval
public import Mathlib.Algebra.Polynomial.Taylor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Length
import CslibFrontier.Foundations.BooleanAnalysis.SparseClearedSpecialization
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Stage-1 cleared monomial/equation `z`-jets and Stage-2 parity-factor composition

Sections 5.3–5.4 and Appendix B.2 of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] multiply variable `z`-jets
across canonical monomials with scale `d_den ^ (k - |M|)`, sum across sparse equations, and compose
with `Cslib.evalParityFactorJet` at `Δ = d_den ^ k`.

## Main definitions

* `Cslib.SparseMonomialJet.prodMonomialJet`, `Cslib.evalClearedMonomialJet`,
  `Cslib.evalClearedEquationJet`: Stage-1 homogenized monomial and sparse equation `z`-jet
  evaluators.
* `Cslib.evalEquationParityFactorJet`: composite Stage-1 to Stage-2 parity-factor `J × ℓ` table.

## Main results

* `Cslib.getD_evalClearedMonomialJet_of_lt`, `Cslib.getD_evalClearedEquationJet_of_lt`,
  `Cslib.getD_evalClearedEquationJet_eq_taylor_coeff`, `Cslib.getD_zero_evalClearedEquationJet`,
  `Cslib.even_monomialSum_toFinset_iff_evalMonomialList_eq_false`: Stage-1 polynomial, node-`t`
  Taylor-shift, and `j = 0` parity bridges.
* `Cslib.polyNorm1_evalClearedMonomialJet_le`, `Cslib.polyNorm1_evalClearedEquationJet_le`,
  `Cslib.length_encIntBin_mem_evalClearedEquationJet_le`: Stage-1 `ℓ₁`-norm and bit-length bounds.
* `Cslib.evalEquationParityFactorJet_entry_eq_parityFactorCleared`,
  `Cslib.evalEquationParityFactorJet_entry_eq_taylor_parityFactorCleared`,
  `Cslib.evalEquationParityFactorJet_row_zero_sum`,
  `Cslib.jetL1Norm_evalEquationParityFactorJet_le`,
  `Cslib.length_encIntBin_evalEquationParityFactorJet_le`: composite Stage-1 to Stage-2
  specifications and Appendix B.2 bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §5.3–5.4 and Appendix B.2.
-/

public section

namespace Cslib

open Polynomial Turing.MultiTapeTM
open Cslib.BitString (bitVal monomial monomialSum clearedMonomialPoly clearedMonomialSumPoly
  parityBaseDigitCleared hPolyCleared parityFactorCleared coeff_parityFactorCleared
  monomialSum_zmod_two_eq_zero_iff_even eval_zero_clearedMonomialPoly
  eval_zero_clearedMonomialSumPoly)
open Cslib.Complexity (IsCanonicalMonomial IsCanonicalEquation evalMonomialList
  bitVal_evalMonomialList_eq_sum_monomial)

/-- Uniform rowwise `polyNorm1 (truncZJet J q) ≤ B₀` bound transfers to `varJets.getD v []`. -/
theorem polyNorm1_truncZJet_getD_le {J B₀ : ℕ} {varJets : List (List ℤ)}
    (hjets : ∀ q ∈ varJets, polyNorm1 (truncZJet J q) ≤ B₀) (v : ℕ) :
    polyNorm1 (truncZJet J (varJets.getD v [])) ≤ B₀ := by
  by_cases hv : v < varJets.length
  · rw [List.getD_eq_getElem _ [] hv]
    exact hjets _ (List.getElem_mem hv)
  · rw [List.getD_eq_default _ _ (by omega), polyNorm1_truncZJet, List.take_nil, polyNorm1_nil]
    exact Nat.zero_le B₀

/-! ### 1. Stage-1 homogenized monomial and equation `z`-jet evaluation -/

/-- Product of truncated variable `z`-jets across `mon` modulo `z^J`. -/
@[expose] def SparseMonomialJet.prodMonomialJet (J : ℕ) (varJets : List (List ℤ))
    (mon : List ℕ) : List ℤ :=
  mon.foldl (fun acc v => mulZJet J acc (truncZJet J (varJets.getD v []))) (truncZJet J [1])

/-- Stage-1 degree-`k` homogenized monomial `z`-jet evaluation ([OpenAI2026ETH], §5.3–5.4 and
Appendix B.2), computing `d_den ^ (k - |mon|) * ∏_{v ∈ mon} θ_v(z) mod z^J` (missing `varJets` rows
default to `[]`; `k < mon.length` uses `k - mon.length = 0`). -/
@[expose] def evalClearedMonomialJet (J k : ℕ) (dDen : ℤ) (varJets : List (List ℤ))
    (mon : List ℕ) : List ℤ :=
  mulZJet J [dDen ^ (k - mon.length)] (SparseMonomialJet.prodMonomialJet J varJets mon)

/-- Stage-1 degree-`k` homogenized sparse equation `z`-jet evaluation ([OpenAI2026ETH], §5.3–5.4
and Appendix B.2), summing `evalClearedMonomialJet` across `mon ∈ eq` modulo `z^J`. -/
@[expose] def evalClearedEquationJet (J k : ℕ) (dDen : ℤ) (varJets : List (List ℤ))
    (eq : List (List ℕ)) : List ℤ :=
  eq.foldl
    (fun acc mon => truncZJet J (polyAdd acc (evalClearedMonomialJet J k dDen varJets mon)))
    (truncZJet J [])

/-- `SparseMonomialJet.prodMonomialJet` has exact length `J`. -/
theorem length_prodMonomialJet (J : ℕ) (varJets : List (List ℤ)) (mon : List ℕ) :
    (SparseMonomialJet.prodMonomialJet J varJets mon).length = J := by
  unfold SparseMonomialJet.prodMonomialJet
  induction mon using List.reverseRecOn with
  | nil => exact length_truncZJet J [1]
  | append_singleton u v _ =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, length_mulZJet]

/-- `evalClearedMonomialJet` has exact length `J`. -/
@[simp] theorem length_evalClearedMonomialJet (J k : ℕ) (dDen : ℤ) (varJets : List (List ℤ))
    (mon : List ℕ) :
    (evalClearedMonomialJet J k dDen varJets mon).length = J :=
  length_mulZJet J _ _

/-- `evalClearedEquationJet` has exact length `J`. -/
@[simp] theorem length_evalClearedEquationJet (J k : ℕ) (dDen : ℤ) (varJets : List (List ℤ))
    (eq : List (List ℕ)) :
    (evalClearedEquationJet J k dDen varJets eq).length = J := by
  unfold evalClearedEquationJet
  induction eq using List.reverseRecOn with
  | nil => exact length_truncZJet J []
  | append_singleton u mon _ =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, length_truncZJet]

private lemma getD_prodMonomialJet_of_lt {J j : ℕ} (hj : j < J) {varJets : List (List ℤ)}
    {θ : ℕ → ℤ[X]} {mon : List ℕ}
    (hθ : ∀ v ∈ mon, ∀ i < J, rowEntry varJets v i = (θ v).coeff i) :
    (SparseMonomialJet.prodMonomialJet J varJets mon).getD j 0 = ((mon.map θ).prod).coeff j := by
  unfold SparseMonomialJet.prodMonomialJet
  induction mon using List.reverseRecOn generalizing j with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.prod_nil, getD_truncZJet_of_lt hj]
    have h1 : ofCoeffList ([1] : List ℤ) = 1 := by
      simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, map_one]
    simpa only [coeff_ofCoeffList] using congrArg (fun P => P.coeff j) h1
  | append_singleton u v ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]
    rw [← coeff_ofCoeffList, coeff_ofCoeffList_mulZJet hj]
    refine coeff_eq_below_mul (fun i hi => ?_) (fun i hi => ?_) j hj
    · rw [coeff_ofCoeffList]
      exact ih hi fun w hw => hθ w (List.mem_append_left _ hw)
    · rw [coeff_ofCoeffList, getD_truncZJet_of_lt hi]
      exact hθ v (List.mem_append_right _ (List.mem_singleton_self v)) i hi

/-- **Coefficient specification of `evalClearedMonomialJet`** against
`Cslib.BitString.clearedMonomialPoly` for `j < J`. -/
theorem getD_evalClearedMonomialJet_of_lt {J k j : ℕ} (hj : j < J) (dDen : ℤ)
    {varJets : List (List ℤ)} {θ : ℕ → ℤ[X]} {mon : List ℕ}
    (hmon : IsCanonicalMonomial mon)
    (hθ : ∀ v ∈ mon, ∀ i < J, rowEntry varJets v i = (θ v).coeff i) :
    (evalClearedMonomialJet J k dDen varJets mon).getD j 0 =
      (clearedMonomialPoly dDen k θ mon.toFinset).coeff j := by
  unfold evalClearedMonomialJet clearedMonomialPoly
  rw [← coeff_ofCoeffList, coeff_ofCoeffList_mulZJet hj, List.toFinset_card_of_nodup hmon.nodup,
    List.prod_toFinset θ hmon.nodup]
  have hc : ofCoeffList [dDen ^ (k - mon.length)] = C (dDen ^ (k - mon.length)) := by
    simp only [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero]
  rw [hc]
  exact coeff_eq_below_mul (fun _ _ => rfl)
    (fun i hi => by rw [coeff_ofCoeffList, getD_prodMonomialJet_of_lt hi hθ]) j hj

private lemma getD_evalClearedEquationJet_eq_list_sum {J k j : ℕ} (hj : j < J) (dDen : ℤ)
    (varJets : List (List ℤ)) (eq : List (List ℕ)) :
    (evalClearedEquationJet J k dDen varJets eq).getD j 0 =
      (eq.map fun mon => (evalClearedMonomialJet J k dDen varJets mon).getD j 0).sum := by
  unfold evalClearedEquationJet
  induction eq using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, getD_truncZJet_of_lt hj, List.getD_nil, List.map_nil, List.sum_nil]
  | append_singleton u mon ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, getD_truncZJet_of_lt hj,
      getD_polyAdd, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih]

/-- **Coefficient specification of `evalClearedEquationJet`** against
`Cslib.BitString.clearedMonomialSumPoly` for `j < J`. -/
theorem getD_evalClearedEquationJet_of_lt {J k j : ℕ} (hj : j < J) (dDen : ℤ)
    {varJets : List (List ℤ)} {θ : ℕ → ℤ[X]} {eq : List (List ℕ)}
    (heq : IsCanonicalEquation eq)
    (hθ : ∀ mon ∈ eq, ∀ v ∈ mon, ∀ i < J, rowEntry varJets v i = (θ v).coeff i) :
    (evalClearedEquationJet J k dDen varJets eq).getD j 0 =
      (clearedMonomialSumPoly dDen k θ (eq.map List.toFinset).toFinset).coeff j := by
  rw [getD_evalClearedEquationJet_eq_list_sum hj, clearedMonomialSumPoly,
    Polynomial.finsetSum_coeff]
  have hnd : (eq.map List.toFinset).Nodup := heq.nodup_map_toFinset
  rw [List.sum_toFinset (fun M => (clearedMonomialPoly dDen k θ M).coeff j) hnd, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun mon hmon =>
    getD_evalClearedMonomialJet_of_lt hj dDen (heq.2 mon hmon) (hθ mon hmon))

/-- `Polynomial.taylor t` commutes with `clearedMonomialPoly`. -/
theorem taylor_clearedMonomialPoly (t dDen : ℤ) (k : ℕ) (θ₀ : ℕ → ℤ[X]) (M : Finset ℕ) :
    Polynomial.taylor t (clearedMonomialPoly dDen k θ₀ M) =
      clearedMonomialPoly dDen k (fun v => Polynomial.taylor t (θ₀ v)) M := by
  unfold clearedMonomialPoly
  rw [taylor_mul, taylor_C]
  exact congrArg _ (map_prod (taylorAlgHom t) θ₀ M)

/-- `Polynomial.taylor t` commutes with `clearedMonomialSumPoly`. -/
theorem taylor_clearedMonomialSumPoly (t dDen : ℤ) (k : ℕ) (θ₀ : ℕ → ℤ[X])
    (𝓜 : Finset (Finset ℕ)) :
    Polynomial.taylor t (clearedMonomialSumPoly dDen k θ₀ 𝓜) =
      clearedMonomialSumPoly dDen k (fun v => Polynomial.taylor t (θ₀ v)) 𝓜 := by
  unfold clearedMonomialSumPoly
  rw [map_sum]
  exact Finset.sum_congr rfl fun M _ => taylor_clearedMonomialPoly t dDen k θ₀ M

/-- **Node-`t` Taylor-shift specialization of `evalClearedEquationJet`** for `j < J`. -/
theorem getD_evalClearedEquationJet_eq_taylor_coeff {J k j : ℕ} (hj : j < J) (t dDen : ℤ)
    {varJets : List (List ℤ)} {θ₀ : ℕ → ℤ[X]} {eq : List (List ℕ)}
    (heq : IsCanonicalEquation eq)
    (hθ : ∀ mon ∈ eq, ∀ v ∈ mon, ∀ i < J,
      rowEntry varJets v i = (Polynomial.taylor t (θ₀ v)).coeff i) :
    (evalClearedEquationJet J k dDen varJets eq).getD j 0 =
      (Polynomial.taylor t
        (clearedMonomialSumPoly dDen k θ₀ (eq.map List.toFinset).toFinset)).coeff j := by
  rw [taylor_clearedMonomialSumPoly]
  exact getD_evalClearedEquationJet_of_lt hj dDen heq hθ

/-- At `j = 0` (`1 ≤ J`), `evalClearedMonomialJet` evaluates to `dDen ^ k * monomial ℤ ... x`. -/
theorem getD_zero_evalClearedMonomialJet {J k : ℕ} (hJ : 1 ≤ J) (dDen : ℤ)
    {varJets : List (List ℤ)} {mon : List ℕ} (hmon : IsCanonicalMonomial mon)
    (hdeg : mon.length ≤ k) (x : ℕ → Bool)
    (hx : ∀ v ∈ mon, rowEntry varJets v 0 = dDen * bitVal ℤ (x v)) :
    (evalClearedMonomialJet J k dDen varJets mon).getD 0 0 =
      dDen ^ k * monomial ℤ mon.toFinset x := by
  have hj : 0 < J := by omega
  let θ : ℕ → ℤ[X] := fun v => ofCoeffList (truncZJet J (varJets.getD v []))
  rw [getD_evalClearedMonomialJet_of_lt hj dDen hmon (θ := θ) fun v _ i hi => by
      simp only [θ, coeff_ofCoeffList, getD_truncZJet_of_lt hi, rowEntry],
    Polynomial.coeff_zero_eq_eval_zero]
  exact eval_zero_clearedMonomialPoly dDen θ x
    ((List.toFinset_card_of_nodup hmon.nodup).trans_le hdeg) fun v hv => by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      simpa only [θ, coeff_ofCoeffList, getD_truncZJet_of_lt hj, rowEntry] using
        hx v (List.mem_toFinset.mp hv)

/-- At `j = 0` (`1 ≤ J`), `evalClearedEquationJet` gives `dDen ^ k * monomialSum ℤ ... x`. -/
theorem getD_zero_evalClearedEquationJet {J k : ℕ} (hJ : 1 ≤ J) (dDen : ℤ)
    {varJets : List (List ℤ)} {eq : List (List ℕ)} (heq : IsCanonicalEquation eq)
    (hdeg : ∀ mon ∈ eq, mon.length ≤ k) (x : ℕ → Bool)
    (hx : ∀ mon ∈ eq, ∀ v ∈ mon, rowEntry varJets v 0 = dDen * bitVal ℤ (x v)) :
    (evalClearedEquationJet J k dDen varJets eq).getD 0 0 =
      dDen ^ k * monomialSum ℤ (eq.map List.toFinset).toFinset x := by
  have hj : 0 < J := by omega
  let θ : ℕ → ℤ[X] := fun v => ofCoeffList (truncZJet J (varJets.getD v []))
  rw [getD_evalClearedEquationJet_of_lt hj dDen heq (θ := θ) fun _ _ _ _ i hi => by
      simp only [θ, coeff_ofCoeffList, getD_truncZJet_of_lt hi, rowEntry],
    Polynomial.coeff_zero_eq_eval_zero]
  refine eval_zero_clearedMonomialSumPoly dDen θ x (fun M hM => ?_) (fun M hM v hv => ?_)
  · obtain ⟨mon, hmon, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hM)
    exact (List.toFinset_card_of_nodup (heq.2 mon hmon).nodup).trans_le (hdeg mon hmon)
  · obtain ⟨mon, hmon, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hM)
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simpa only [θ, coeff_ofCoeffList, getD_truncZJet_of_lt hj, rowEntry] using
      hx mon hmon v (List.mem_toFinset.mp hv)

/-- **Boolean parity bridge** between `monomialSum ℤ` and `Cslib.Complexity.evalMonomialList`. -/
theorem even_monomialSum_toFinset_iff_evalMonomialList_eq_false {eq : List (List ℕ)}
    (heq : IsCanonicalEquation eq) (x : ℕ → Bool) :
    Even (monomialSum ℤ (eq.map List.toFinset).toFinset x) ↔ evalMonomialList eq x = false := by
  rw [← monomialSum_zmod_two_eq_zero_iff_even]
  unfold monomialSum
  rw [← bitVal_evalMonomialList_eq_sum_monomial heq x]
  cases evalMonomialList eq x <;> simp [Cslib.BitString.bitVal_false, Cslib.BitString.bitVal_true]

/-- Submultiplicative `ℓ₁`-norm bound for `SparseMonomialJet.prodMonomialJet`. -/
theorem polyNorm1_prodMonomialJet_le {J B₀ : ℕ} {varJets : List (List ℤ)} {mon : List ℕ}
    (hjets : ∀ v ∈ mon, polyNorm1 (truncZJet J (varJets.getD v [])) ≤ B₀) :
    polyNorm1 (SparseMonomialJet.prodMonomialJet J varJets mon) ≤ B₀ ^ mon.length := by
  unfold SparseMonomialJet.prodMonomialJet
  induction mon using List.reverseRecOn with
  | nil =>
    rw [List.foldl_nil, polyNorm1_truncZJet, List.length_nil, pow_zero]
    exact (polyNorm1_take_le [1] J).trans
      (by simp only [polyNorm1_cons, polyNorm1_nil, Int.natAbs_one, add_zero, le_rfl])
  | append_singleton u v ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    have hu := ih fun w hw => hjets w (List.mem_append_left _ hw)
    have hv := hjets v (List.mem_append_right _ (List.mem_singleton_self v))
    exact (polyNorm1_mulZJet_le J _ _).trans ((Nat.mul_le_mul ((polyNorm1_take_le _ J).trans hu)
      ((polyNorm1_take_le _ J).trans hv)).trans_eq (pow_succ B₀ u.length).symm)

/-- **Stage-1 monomial `ℓ₁`-norm bound** ([OpenAI2026ETH], Appendix B.2). -/
theorem polyNorm1_evalClearedMonomialJet_le {J k B₀ : ℕ} {dDen : ℤ} (hd : dDen.natAbs ≤ B₀)
    {varJets : List (List ℤ)} {mon : List ℕ} (hdeg : mon.length ≤ k)
    (hjets : ∀ v ∈ mon, polyNorm1 (truncZJet J (varJets.getD v [])) ≤ B₀) :
    polyNorm1 (evalClearedMonomialJet J k dDen varJets mon) ≤ B₀ ^ k := by
  unfold evalClearedMonomialJet
  have hscale : polyNorm1 ([dDen ^ (k - mon.length)].take J) ≤ B₀ ^ (k - mon.length) := by
    refine (polyNorm1_take_le _ J).trans ?_
    simp only [polyNorm1_cons, polyNorm1_nil, add_zero, Int.natAbs_pow]
    exact Nat.pow_le_pow_left hd _
  have hprod := (polyNorm1_take_le _ J).trans (polyNorm1_prodMonomialJet_le hjets)
  exact (polyNorm1_mulZJet_le J _ _).trans
    ((Nat.mul_le_mul hscale hprod).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hdeg]))

/-- `ℓ₁`-norm bound for folding truncated `polyAdd` across a list `w`. -/
theorem foldl_addJet_norm_le (J : ℕ) {α : Type} (f : α → List ℤ) (M : ℕ) (w : List α)
    (hf : ∀ a ∈ w, polyNorm1 (f a) ≤ M) :
    polyNorm1 (w.foldl (fun acc a => truncZJet J (polyAdd acc (f a))) (truncZJet J [])) ≤
      w.length * M := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, polyNorm1_truncZJet, List.take_nil, polyNorm1_nil, List.length_nil,
      Nat.zero_mul, le_rfl]
  | append_singleton u a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    have hu := ih fun b hb => hf b (List.mem_append_left _ hb)
    have ha := hf a (List.mem_append_right _ (List.mem_singleton_self a))
    rw [polyNorm1_truncZJet]
    exact (polyNorm1_take_le _ J).trans
      ((polyNorm1_polyAdd_le _ _).trans ((Nat.add_le_add hu ha).trans_eq (by ring)))

/-- **Stage-1 equation `ℓ₁`-norm bound** ([OpenAI2026ETH], Appendix B.2, `B = w · B_0^k`). -/
theorem polyNorm1_evalClearedEquationJet_le {J k B₀ : ℕ} {dDen : ℤ} (hd : dDen.natAbs ≤ B₀)
    {varJets : List (List ℤ)} (hjets : ∀ q ∈ varJets, polyNorm1 (truncZJet J q) ≤ B₀)
    {eq : List (List ℕ)} (hdeg : ∀ mon ∈ eq, mon.length ≤ k) :
    polyNorm1 (evalClearedEquationJet J k dDen varJets eq) ≤ eq.length * B₀ ^ k :=
  foldl_addJet_norm_le J (evalClearedMonomialJet J k dDen varJets) (B₀ ^ k) eq fun mon hmon =>
    polyNorm1_evalClearedMonomialJet_le hd (hdeg mon hmon) fun v _ =>
      polyNorm1_truncZJet_getD_le hjets v

/-- **Stage-1 entry bit-length bound** ([OpenAI2026ETH], Appendix B.2) under `encIntBin`. -/
theorem length_encIntBin_mem_evalClearedEquationJet_le {J k B₀ : ℕ} {dDen : ℤ}
    (hd : dDen.natAbs ≤ B₀) {varJets : List (List ℤ)}
    (hjets : ∀ q ∈ varJets, polyNorm1 (truncZJet J q) ≤ B₀)
    {eq : List (List ℕ)} (hdeg : ∀ mon ∈ eq, mon.length ≤ k)
    {z : ℤ} (hz : z ∈ evalClearedEquationJet J k dDen varJets eq) :
    (encIntBin z).length ≤ eq.length.size + k * B₀.size + 2 := by
  refine length_encIntBin_le_of_natAbs_le ?_
  have := (natAbs_mem_le_polyNorm1 hz).trans (polyNorm1_evalClearedEquationJet_le hd hjets hdeg)
  nat_log

/-! ### 2. Composite Stage-1 to Stage-2 parity-factor `z`-jet (`evalEquationParityFactorJet`) -/

/-- Composite Stage-1 to Stage-2 single-equation parity-factor `z`-jet evaluator
([OpenAI2026ETH], §5.4 and Appendix B.2) with common equation scale `Δ = d_den ^ k`
(unconditionally matching `parityFactorCleared`, and clearing rational denominators by
`Γ = Δ ^ (2 * ℓ - 1)` when `d_den ≠ 0`). -/
@[expose] def evalEquationParityFactorJet (J ℓ k : ℕ) (dDen : ℤ) (varJets : List (List ℤ))
    (eq : List (List ℕ)) : List (List ℤ) :=
  evalParityFactorJet J ℓ (dDen ^ k) (evalClearedEquationJet J k dDen varJets eq)

/-- `evalEquationParityFactorJet` has rectangular shape `J × ℓ` (`IsTableShape J ℓ`). -/
theorem isTableShape_evalEquationParityFactorJet (J ℓ k : ℕ) (dDen : ℤ)
    (varJets : List (List ℤ)) (eq : List (List ℕ)) :
    IsTableShape J ℓ (evalEquationParityFactorJet J ℓ k dDen varJets eq) :=
  isTableShape_evalParityFactorJet J ℓ (dDen ^ k) _

private lemma coeff_parityFactorCleared_congr_below {J ℓ s : ℕ} (Δ : ℤ) {A₁ A₂ : ℤ[X]}
    (hA : ∀ i < J, A₁.coeff i = A₂.coeff i) :
    ∀ j < J, ((parityFactorCleared ℓ (C Δ) A₁).coeff s).coeff j =
      ((parityFactorCleared ℓ (C Δ) A₂).coeff s).coeff j := by
  intro j hj
  rw [coeff_parityFactorCleared, coeff_parityFactorCleared]
  split_ifs with hs
  · have hlin : ∀ i < J, (parityBaseDigitCleared ℓ s (C Δ) A₁).coeff i =
        (parityBaseDigitCleared ℓ s (C Δ) A₂).coeff i := fun i hi => by
      unfold parityBaseDigitCleared
      have hcast (c : ℤ) : (c : ℤ[X]) = C c := (eq_intCast C c).symm
      simp only [hcast, coeff_add, coeff_C_mul, hA i hi]
    have hh : ∀ i < J, (hPolyCleared (C Δ) A₁).coeff i = (hPolyCleared (C Δ) A₂).coeff i := by
      unfold hPolyCleared
      exact coeff_eq_below_mul hA fun i hi => by rw [coeff_sub, coeff_sub, hA i hi]
    have hpow : ∀ r, ∀ i < J, (hPolyCleared (C Δ) A₁ ^ r).coeff i =
        (hPolyCleared (C Δ) A₂ ^ r).coeff i := fun r => by
      induction r with
      | zero =>
        intro _ _
        simp only [pow_zero]
      | succ r ihr =>
        intro i hi
        rw [pow_succ', pow_succ']
        exact coeff_eq_below_mul hh ihr i hi
    exact coeff_eq_below_mul (coeff_eq_below_mul (fun _ _ => rfl) hlin) (hpow s) j hj
  · rfl

/-- `Polynomial.taylor t` commutes with taking the `V^s` coefficient of `parityFactorCleared`. -/
theorem taylor_coeff_parityFactorCleared (t Δ : ℤ) (ℓ s : ℕ) (A : ℤ[X]) :
    Polynomial.taylor t ((parityFactorCleared ℓ (C Δ) A).coeff s) =
      (parityFactorCleared ℓ (C Δ) (Polynomial.taylor t A)).coeff s := by
  rw [coeff_parityFactorCleared, coeff_parityFactorCleared]
  split_ifs with hs
  · unfold parityBaseDigitCleared hPolyCleared
    simp only [← eq_intCast C, taylor_mul, taylor_pow, map_add, map_sub, taylor_C]
  · exact map_zero (Polynomial.taylor t)

/-- **Composite Stage-1 to Stage-2 specification** ([OpenAI2026ETH], §5.4 and Appendix B.2)
against `Cslib.BitString.parityFactorCleared` for `j < J`. -/
theorem evalEquationParityFactorJet_entry_eq_parityFactorCleared {J k j : ℕ} (hj : j < J)
    (ℓ s : ℕ) (dDen : ℤ) {varJets : List (List ℤ)} {θ : ℕ → ℤ[X]} {eq : List (List ℕ)}
    (heq : IsCanonicalEquation eq)
    (hθ : ∀ mon ∈ eq, ∀ v ∈ mon, ∀ i < J, rowEntry varJets v i = (θ v).coeff i) :
    rowEntry (evalEquationParityFactorJet J ℓ k dDen varJets eq) j s =
      ((parityFactorCleared ℓ (C (dDen ^ k))
        (clearedMonomialSumPoly dDen k θ (eq.map List.toFinset).toFinset)).coeff s).coeff j := by
  unfold evalEquationParityFactorJet
  rw [evalParityFactorJet_entry_eq_parityFactorCleared hj ℓ s (dDen ^ k)]
  refine coeff_parityFactorCleared_congr_below (dDen ^ k) (fun i hi => ?_) j hj
  have htake : ((evalClearedEquationJet J k dDen varJets eq).take J).getD i 0 =
      (evalClearedEquationJet J k dDen varJets eq).getD i 0 := by
    simpa only [List.drop_zero, zero_add] using
      List.getD_take_drop (evalClearedEquationJet J k dDen varJets eq) 0 hi 0
  rw [coeff_ofCoeffList, htake]
  exact getD_evalClearedEquationJet_of_lt hi dDen heq hθ

/-- **Node-`t` Taylor-shift specialization of `evalEquationParityFactorJet`** for `j < J`. -/
theorem evalEquationParityFactorJet_entry_eq_taylor_parityFactorCleared {J k j : ℕ} (hj : j < J)
    (ℓ s : ℕ) (t dDen : ℤ) {varJets : List (List ℤ)} {θ₀ : ℕ → ℤ[X]} {eq : List (List ℕ)}
    (heq : IsCanonicalEquation eq)
    (hθ : ∀ mon ∈ eq, ∀ v ∈ mon, ∀ i < J,
      rowEntry varJets v i = (Polynomial.taylor t (θ₀ v)).coeff i) :
    rowEntry (evalEquationParityFactorJet J ℓ k dDen varJets eq) j s =
      (Polynomial.taylor t ((parityFactorCleared ℓ (C (dDen ^ k))
        (clearedMonomialSumPoly dDen k θ₀ (eq.map List.toFinset).toFinset)).coeff s)).coeff j := by
  rw [taylor_coeff_parityFactorCleared, taylor_clearedMonomialSumPoly]
  exact evalEquationParityFactorJet_entry_eq_parityFactorCleared hj ℓ s dDen heq hθ

/-- Constant-in-`z` (`j = 0`) row-sum evaluation of `evalEquationParityFactorJet` (`1 ≤ J`). -/
theorem evalEquationParityFactorJet_row_zero_sum {J ℓ k : ℕ} (hJ : 1 ≤ J) (dDen : ℤ)
    {varJets : List (List ℤ)} {eq : List (List ℕ)} (heq : IsCanonicalEquation eq)
    (hdeg : ∀ mon ∈ eq, mon.length ≤ k) (x : ℕ → Bool)
    (hx : ∀ mon ∈ eq, ∀ v ∈ mon, rowEntry varJets v 0 = dDen * bitVal ℤ (x v)) :
    ((evalEquationParityFactorJet J ℓ k dDen varJets eq).getD 0 []).sum =
      (dDen ^ k) ^ (2 * ℓ - 1) *
        evalParityAmplifier ℓ (monomialSum ℤ (eq.map List.toFinset).toFinset x) :=
  evalParityFactorJet_row_zero_sum hJ (dDen ^ k) _
    (getD_zero_evalClearedEquationJet hJ dDen heq hdeg x hx)

/-- **Composite factor-table `ℓ₁`-norm bound** ([OpenAI2026ETH], Appendix B.2, bound `B_1`). -/
theorem jetL1Norm_evalEquationParityFactorJet_le {J ℓ k B₀ : ℕ} {dDen : ℤ}
    (hd : dDen.natAbs ≤ B₀) {varJets : List (List ℤ)}
    (hjets : ∀ q ∈ varJets, polyNorm1 (truncZJet J q) ≤ B₀)
    {eq : List (List ℕ)} (hdeg : ∀ mon ∈ eq, mon.length ≤ k) :
    jetL1Norm (evalEquationParityFactorJet J ℓ k dDen varJets eq) ≤
      ℓ * 2 ^ (7 * ℓ ^ 2) * (eq.length * B₀ ^ k + dDen.natAbs ^ k + 2) ^ (2 * ℓ - 1) := by
  unfold evalEquationParityFactorJet
  refine (jetL1Norm_evalParityFactorJet_le J ℓ (dDen ^ k) _).trans ?_
  have hy := (polyNorm1_take_le _ J).trans (polyNorm1_evalClearedEquationJet_le hd hjets hdeg)
  rw [Int.natAbs_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- **Composite factor-table entry and row-prefix bit-length bound** under `encIntBin`. -/
theorem length_encIntBin_evalEquationParityFactorJet_le {J ℓ k B₀ : ℕ} {dDen : ℤ}
    (hd : dDen.natAbs ≤ B₀) {varJets : List (List ℤ)}
    (hjets : ∀ q ∈ varJets, polyNorm1 (truncZJet J q) ≤ B₀)
    {eq : List (List ℕ)} (hdeg : ∀ mon ∈ eq, mon.length ≤ k)
    {r : List ℤ} (hr : r ∈ evalEquationParityFactorJet J ℓ k dDen varJets eq) (m : ℕ) :
    (encIntBin (r.take m).sum).length ≤
        8 * ℓ ^ 2 + 2 * ℓ * (eq.length * B₀ ^ k + dDen.natAbs ^ k + 2).size + 2 ∧
      ∀ z ∈ r, (encIntBin z).length ≤
        8 * ℓ ^ 2 + 2 * ℓ * (eq.length * B₀ ^ k + dDen.natAbs ^ k + 2).size + 2 := by
  obtain ⟨hsum, hmem⟩ := length_encIntBin_evalParityFactorJet_le hr m
  have hy := (polyNorm1_take_le _ J).trans (polyNorm1_evalClearedEquationJet_le hd hjets hdeg)
  have hsize : 2 * ℓ * (polyNorm1 ((evalClearedEquationJet J k dDen varJets eq).take J) +
      (dDen ^ k).natAbs + 2).size ≤ 2 * ℓ * (eq.length * B₀ ^ k + dDen.natAbs ^ k + 2).size := by
    rw [Int.natAbs_pow]
    exact Nat.mul_le_mul_left _ (Nat.size_le_size (by omega))
  exact ⟨by omega, fun z hz => by have := hmem z hz; omega⟩

end Cslib
