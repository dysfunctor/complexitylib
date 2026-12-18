/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Reduction.TruthTable
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.Schedule
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.PolyTime

/-!
# Truth-Table Derandomization of `BPP` from Exponential Circuit Lower Bounds

Establishes an **original** polynomial-time truth-table variant inspired by Impagliazzo–Wigderson
derandomization ([ImpagliazzoWigderson1997], §2.2, Theorem 2) for arbitrary languages: if a binary
language `B : Language Bool` requires De Morgan circuits of size `2 ^ (γ * n)` for all sufficiently
large slice lengths `n` (for some `γ > 0`), then every language in `BPP enc` is polynomial-time
truth-table reducible to `B`.

Whereas [ImpagliazzoWigderson1997] (Theorem 2) assumes a worst-case hard language in `E` and
concludes `BPP = P`, this adaptation drops the uniformity hypothesis on `B` (`B` need not be
decidable or lie in `E`): the reduction queries `B` non-adaptively on all `2 ^ (M * b)` bit strings
of logarithmic length `M * b = O(log |x|)`, reconstructs the Sudan–Trevisan–Vadhan low-degree
extension encoding ([SudanTrevisanVadhan2001]) from the oracle answer vector in polynomial time,
and evaluates the Nisan–Wigderson seed-enumeration decider ([NisanWigderson1994]) over the greedy
combinatorial design.

## Main results

* `Cslib.Complexity.BPP_subset_polyTimeTruthTableReducible_of_expCircuitHard`: truth-table
  adaptation of [ImpagliazzoWigderson1997] (§2.2, Theorem 2): exponential worst-case De Morgan
  circuit lower bounds on `B` imply `PolyTimeTruthTableReducible enc encBits A B` for every
  `A ∈ BPP enc`.

## References

* [ImpagliazzoWigderson1997] §2.2, Theorem 2 (`BPP = P` from worst-case exponential circuit lower
  bounds in `E`; adapted here to non-adaptive polynomial-time truth-table reductions for arbitrary
  hard languages `B`).
* [SudanTrevisanVadhan2001] (low-degree extension worst-case-to-average-case hardness amplification,
  reused via `CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification` and
  `CslibFrontier.Computability.Complexity.HardnessEncoding`).
* [NisanWigderson1994] (Nisan–Wigderson PRG over greedy designs and seed-enumeration
  derandomization, reused via `BPP.Derandomization.Generator` and
  `BPP.Derandomization.SeedEnumeration`).
-/

public section

namespace Cslib.Complexity

open Filter Finset Turing Turing.MultiTapeTM
open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Crypto.PRG.NisanWigderson Cslib.HardnessEncoding Cslib.BinaryField
open Cslib.AffineDisperser

/-! ### Oracle-table evaluation of the Sudan–Trevisan–Vadhan hardness encoding -/

/-- Evaluates the Sudan–Trevisan–Vadhan low-degree-extension encoding on input `y` using an
explicit truth-table answer vector `ans` for all `2 ^ (M * b)` bit strings of length `M * b`. -/
private def encodedFromTable (M b : ℕ) (ans y : List Bool) : Bool :=
  encodedProgramFromPts M
    (((List.range (2 ^ (M * b))).filter fun i => ans.getD i false).map fun i =>
      (BitString.enumList (M * b)).getD i []) y b

private lemma filter_range_map_getD_eq_filter (L : List (List Bool)) (pred : List Bool → Bool) :
    let ans := (List.range L.length).map fun i => pred (L.getD i [])
    (((List.range L.length).filter fun i => ans.getD i false).map fun i => L.getD i []) =
      L.filter pred := by
  intro ans
  have hcongr :
      (List.range L.length).filter (fun i => ans.getD i false) =
        (List.range L.length).filter (fun i => pred (L.getD i [])) := by
    refine List.filter_congr fun i hi => ?_
    have hlt : i < L.length := List.mem_range.mp hi
    simp [ans, List.getD_eq_getElem?_getD, hlt]
  rw [hcongr]
  change ((List.range L.length).filter (pred ∘ fun i => L.getD i [])).map
      (fun i => L.getD i []) = _
  rw [← List.filter_map]
  have hmap : (List.range L.length).map (fun i => L.getD i []) = L := by
    refine List.ext_getElem (by simp) fun i _ hi' => ?_
    simp [List.getD_eq_getElem?_getD, hi']
  rw [hmap]

private lemma encodedFromTable_eq_encodedSlice (B : Language Bool) (M ℓ : ℕ)
    (y : Fin ℓ → Bool) :
    let b := blockLength M ℓ
    let ans := (List.range (2 ^ (M * b))).map fun i =>
      @decide ((BitString.enumList (M * b)).getD i [] ∈ B) (Classical.propDecidable _)
    encodedFromTable M b ans (List.ofFn y) = encodedSlice B M ℓ y := by
  classical
  intro b ans
  have henum_len : (BitString.enumList (M * b)).length = 2 ^ (M * b) :=
    BitString.length_enumList (M * b)
  have hpts :
      (((List.range (2 ^ (M * b))).filter fun i => ans.getD i false).map fun i =>
        (BitString.enumList (M * b)).getD i []) =
      (BitString.enumList (M * b)).filter
        (fun z => decide (z.take (M * b) ∈ B)) := by
    have h1 := filter_range_map_getD_eq_filter (BitString.enumList (M * b))
      (fun z => decide (z ∈ B))
    rw [henum_len] at h1
    rw [h1]
    refine List.filter_congr fun z hz => ?_
    have hzlen : z.length = M * b := BitString.length_of_mem_enumList hz
    rw [List.take_of_length_le hzlen.le]
  have heq : encodedFromTable M b ans (List.ofFn y) =
      encodedProgram M (fun z => decide (z ∈ B)) (List.ofFn y) ℓ := by
    simp only [encodedFromTable, encodedProgram, encodedProgramAt, b]
    rw [hpts]
  rw [heq]
  have hlen : (List.ofFn y).length = ℓ := List.length_ofFn
  have hprog := encodedProgram_eq (L := B) (gL := fun z => decide (z ∈ B)) (fun _ => by simp)
    M (List.ofFn y)
  have hcast : encodedSlice B M (List.ofFn y).length (fun i => (List.ofFn y)[i]) =
      encodedSlice B M ℓ y := by
    have hfn : ∀ (n : ℕ) (h : n = ℓ) (v : List Bool) (hv : v.length = n)
        (hget : ∀ i : Fin ℓ, v[i.val]'(by omega) = y i),
        encodedSlice B M n (fun i : Fin n => v[i.val]'(by omega)) =
          encodedSlice B M ℓ y := by
      rintro _ rfl v hv hget
      congr 1
      funext i
      exact hget i
    exact hfn (List.ofFn y).length hlen (List.ofFn y) rfl (fun i => by simp)
  simpa only [hlen] using hprog.trans hcast

private theorem computableInPolyTime_encodedFromTable {γ : Type} {encIn : γ ↪ List Bool}
    (M : ℕ) {b : γ → ℕ} {ans y : γ → List Bool}
    (hb : ComputableInPolyTime b encIn encUnary)
    (hans : ComputableInPolyTime ans encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits)
    (hpowM : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ (M * b x))
    (hpow4 : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ (4 * b x + 1)) :
    ComputableInPolyTime (fun x => encodedFromTable M (b x) (ans x) (y x)) encIn encBool := by
  open ComputableInPolyTime in
  have hMb : ComputableInPolyTime (fun x => M * b x) encIn encUnary := by polytime
  have hEn : ComputableInPolyTime (fun x => BitString.enumList (M * b x))
      encIn (encList encBits) :=
    bitsEnumList_of_polyBounded hMb hpowM
  obtain ⟨CM, dM, hCM⟩ := hpowM.exists_le
  have hlen := encoding_length encIn
  have h2Mb : ComputableInPolyTime (fun x => 2 ^ (M * b x)) encIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp hMb)
      (by polytime : ComputableInPolyTime (fun x => CM * ((encIn x).length + 1) ^ dM)
        encIn encUnary) hCM
  have hpts : ComputableInPolyTime
      (fun x => ((List.range (2 ^ (M * b x))).filter fun i => (ans x).getD i false).map fun i =>
        (BitString.enumList (M * b x)).getD i []) encIn (encList encBits) := by polytime
  exact computableInPolyTime_encodedProgramFromPts M hpts hy hb hpow4

private theorem computableInPolyTime_truthTableSeedDecider {α : Type} {enc : α ↪ List Bool}
    (M : ℕ) {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    {seedLen nwBlock ov outLen encBlk : α → ℕ}
    (hseed : ComputableInPolyTime seedLen enc encUnary)
    (hnw : ComputableInPolyTime nwBlock enc encUnary)
    (hov : ComputableInPolyTime ov enc encUnary)
    (hout : ComputableInPolyTime outLen enc encUnary)
    (hblk : ComputableInPolyTime encBlk enc encUnary)
    (hpow_seed : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seedLen x)
    (hpow_qLen : PolyBounded (fun x => (enc x).length) fun x => 2 ^ (M * encBlk x))
    (hpow_4blk1 : PolyBounded (fun x => (enc x).length) fun x => 2 ^ (4 * encBlk x + 1)) :
    ComputableInPolyTime
      (fun xa : α × List Bool =>
        seedDecider (fun p' : (α × List Bool) × List Bool => V (p'.1.1, p'.2))
          (fun xa' z =>
            listGenerator (fun y => encodedFromTable M (encBlk xa'.1) xa'.2 y) (nwBlock xa'.1)
              ((greedyMasks (seedLen xa'.1) (nwBlock xa'.1) (ov xa'.1)).take (outLen xa'.1)) z)
          (fun xa' => seedLen xa'.1) xa)
      (encProd enc encBits) encBool := by
  open ComputableInPolyTime in
  let encXA := encProd enc encBits
  let encXAZ := encProd encXA encBits
  let encXAZY := encProd encXAZ encBits
  have hfst_xa : PolyBounded (fun xa : α × List Bool => (encXA xa).length)
      (fun xa => (enc xa.1).length) := by
    growth_poly
  have hfst_xaz : PolyBounded (fun p' : (α × List Bool) × List Bool => (encXAZ p').length)
      (fun p' => (enc p'.1.1).length) :=
    hfst_xa.comp (by growth_poly)
  have hfst_xazy :
      PolyBounded (fun p' : ((α × List Bool) × List Bool) × List Bool => (encXAZY p').length)
        (fun p' => (enc p'.1.1.1).length) :=
    hfst_xaz.comp (by growth_poly)
  have hV' : ComputableInPolyTime (fun p' : (α × List Bool) × List Bool => V (p'.1.1, p'.2))
      encXAZ encBool := by polytime
  have hseed_xa : ComputableInPolyTime (fun xa : α × List Bool => seedLen xa.1) encXA encUnary :=
    by polytime
  have hmasks_xaz : ComputableInPolyTime
      (fun p' : (α × List Bool) × List Bool =>
        (greedyMasks (seedLen p'.1.1) (nwBlock p'.1.1) (ov p'.1.1)).take (outLen p'.1.1))
      encXAZ (encList encBits) :=
    listTakeWithInput
      (computableInPolyTime_greedyMasks (by polytime : ComputableInPolyTime
          (fun p' : (α × List Bool) × List Bool => seedLen p'.1.1) encXAZ encUnary)
        (by polytime : ComputableInPolyTime
          (fun p' : (α × List Bool) × List Bool => nwBlock p'.1.1) encXAZ encUnary)
        (by polytime : ComputableInPolyTime
          (fun p' : (α × List Bool) × List Bool => ov p'.1.1) encXAZ encUnary)
        (hpow_seed.comp hfst_xaz))
      (by polytime)
  have hread : ComputableInPolyTime
      (fun p' : ((α × List Bool) × List Bool) × List Bool =>
        (restrictMask p'.2 p'.1.2).take (nwBlock p'.1.1.1)) encXAZY encBits := by
    polytime [restrictMask]
  have heval : ComputableInPolyTime
      (fun p' : ((α × List Bool) × List Bool) × List Bool =>
        encodedFromTable M (encBlk p'.1.1.1) p'.1.1.2
          ((restrictMask p'.2 p'.1.2).take (nwBlock p'.1.1.1))) encXAZY encBool :=
    computableInPolyTime_encodedFromTable M (by polytime) (by polytime) hread
      (hpow_qLen.comp hfst_xazy) (hpow_4blk1.comp hfst_xazy)
  exact computableInPolyTime_seedDecider hV' (mapToBitsWithInput hmasks_xaz heval)
    hseed_xa (hpow_seed.comp hfst_xa)

/-! ### Main truth-table Impagliazzo–Wigderson derandomization theorem -/

/-- **Truth-table adaptation of Impagliazzo–Wigderson derandomization**
([ImpagliazzoWigderson1997], §2.2, Theorem 2): if an arbitrary language `B : Language Bool`
(not necessarily in `E`) requires De Morgan circuits of size `2 ^ (γ * n)` for all sufficiently
large `n` (for some `γ > 0`), then every language `A ∈ BPP enc` polynomial-time truth-table
reduces to `B`. -/
theorem BPP_subset_polyTimeTruthTableReducible_of_expCircuitHard
    {B : Language Bool} {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity interpretation (single (B.slice n)))
    {α : Type} (enc : α ↪ List Bool) {A : Set α} (hA : A ∈ BPP enc) :
    PolyTimeTruthTableReducible enc encBits A B := by
  classical
  open ComputableInPolyTime in
  obtain ⟨p, V, hV, hdec⟩ := hA
  set M := blockFactor γ with hM_def
  set c := hardnessDivisor γ with hc_def
  have hc : 0 < c := by
    simp only [hc_def, hardnessDivisor, blockFactor]; positivity
  obtain ⟨n₀, hn₀⟩ :=
    eventually_atTop.1 (eventually_isAverageCaseHard_encodedSlice hγ hard)
  obtain ⟨L', hL', hVL'⟩ := PPoly.exists_of_polyTime hV
  set Tc : ℕ → ℕ := fun N =>
    complexity interpretation (single (L'.slice (2 * N + 1 + p.eval N)))
  have hTcpoly : PolynomiallyBounded Tc :=
    (mem_PPoly.1 hL').comp (g := fun N => 2 * N + 1 + p.eval N) (by fun_prop)
  set Bbound : ℕ → ℕ := fun N => p.eval N + Tc N + 5 with hBbound
  have hBpoly : PolynomiallyBounded Bbound := by simp only [hBbound]; fun_prop
  obtain ⟨e, he⟩ := hBpoly.exists_clog_le_mul_log
  set τ : ℕ → ℕ := fun N => n₀ + 3 + e * (Nat.log 2 N + 1) with hτ_def
  set bNW : ℕ := 2 ^ (8 * c + 1) with hbNW
  let seedLen (x : α) : ℕ := (bNW + 1) * τ (enc x).length
  let nwBlock (x : α) : ℕ := c * (4 * τ (enc x).length)
  let ov (x : α) : ℕ := τ (enc x).length - 1
  let outLen (x : α) : ℕ := p.eval (enc x).length
  let encBlk (x : α) : ℕ := blockLength M (nwBlock x)
  let qLen (x : α) : ℕ := M * encBlk x
  let r (x : α) : ℕ := 2 ^ qLen x
  let q (p' : α × ℕ) : List Bool := (BitString.enumList (qLen p'.1)).getD p'.2 []
  let gen (xa : α × List Bool) (z : List Bool) : List Bool :=
    listGenerator (fun y => encodedFromTable M (encBlk xa.1) xa.2 y) (nwBlock xa.1)
      ((greedyMasks (seedLen xa.1) (nwBlock xa.1) (ov xa.1)).take (outLen xa.1)) z
  let d (xa : α × List Bool) : Bool :=
    seedDecider (fun p' : (α × List Bool) × List Bool => V (p'.1.1, p'.2)) gen
      (fun xa' => seedLen xa'.1) xa
  have hpow_tau (K : ℕ) :
      PolyBounded (fun x => (enc x).length) fun x => 2 ^ (K * τ (enc x).length) := by
    dsimp only [τ]
    growth_poly
  have hqLen_le (x : α) : qLen x ≤ nwBlock x := by
    have h := encodedLength_le M (nwBlock x)
    dsimp only [qLen, encBlk]
    calc M * blockLength M (nwBlock x)
        ≤ M * (4 * blockLength M (nwBlock x)) :=
          Nat.mul_le_mul_left M (Nat.le_mul_of_pos_left _ (by omega : 0 < 4))
      _ ≤ nwBlock x := le_trans (Nat.le_add_right _ _) h
  have h4blk_le (x : α) : 4 * encBlk x ≤ nwBlock x :=
    le_trans (Nat.le_add_left _ _) (encodedLength_le M (nwBlock x))
  have hpow_nw : PolyBounded (fun x => (enc x).length) fun x => 2 ^ nwBlock x := by
    simpa only [nwBlock, ← mul_assoc] using hpow_tau (c * 4)
  have hpow_qLen : PolyBounded (fun x => (enc x).length) fun x => 2 ^ qLen x :=
    hpow_nw.mono fun x => Nat.pow_le_pow_right two_pos (hqLen_le x)
  have hpow_seed : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seedLen x :=
    hpow_tau (bNW + 1)
  have hpow_4blk1 : PolyBounded (fun x => (enc x).length) fun x => 2 ^ (4 * encBlk x + 1) :=
    (hpow_nw.mul (.const 2)).mono fun x => by
      rw [pow_succ]
      exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right two_pos (h4blk_le x))
  have hlog2 : ComputableInPolyTime (fun x : α => Nat.log 2 (enc x).length) enc encUnary := by
    polytime
  have hτ_pt : ComputableInPolyTime (fun x : α => τ (enc x).length) enc encUnary := by
    polytime [τ]
  have hblk_pt : ComputableInPolyTime encBlk enc encUnary :=
    (unary_div_const (4 * (M + 1))).comp (by polytime : ComputableInPolyTime nwBlock enc encUnary)
  have hqLen_pt : ComputableInPolyTime qLen enc encUnary := by polytime
  have hr_pt : ComputableInPolyTime r enc encUnary := by
    obtain ⟨Cr, dr, hCr⟩ := hpow_qLen.exists_le
    have hlen := encoding_length enc
    exact binary_to_unary_bounded (binary_two_pow.comp hqLen_pt)
      (by polytime : ComputableInPolyTime (fun x : α => Cr * ((enc x).length + 1) ^ dr)
        enc encUnary) hCr
  have hq_pt : ComputableInPolyTime q (encProd enc encUnary) encBits :=
    listGetDWithInput
      ((bitsEnumList_of_polyBounded hqLen_pt hpow_qLen).comp (fst enc encUnary))
      (snd enc encUnary) []
  have hd_pt : ComputableInPolyTime d (encProd enc encBits) encBool :=
    computableInPolyTime_truthTableSeedDecider M hV (by polytime) (by polytime) (by polytime)
      (by polytime) hblk_pt hpow_seed hpow_qLen hpow_4blk1
  refine ⟨r, q, d, ⟨hr_pt, hq_pt, hd_pt⟩, fun x => ?_⟩
  set N := (enc x).length
  set tVal := τ N with htVal
  set m := p.eval N
  have ht3 : n₀ + 3 ≤ tVal := by simp only [htVal, hτ_def]; omega
  have hBτ : 8 * Bbound N ≤ 2 ^ tVal := by
    rw [htVal, hτ_def, pow_add]
    exact Nat.mul_le_mul (by rw [pow_add]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
      ((Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (he N)))
  obtain ⟨hlen, hs, hεs⟩ := nw_design_and_size_bounds hc (by omega) hBτ
  have hhard : IsAverageCaseHard (encodedSlice B M (c * (4 * tVal))) (2 ^ (4 * tVal)) := by
    have hle_n0 : n₀ ≤ c * (4 * tVal) :=
      calc n₀ ≤ tVal := by omega
        _ ≤ 4 * tVal := Nat.le_mul_of_pos_left tVal (by omega)
        _ ≤ c * (4 * tVal) := Nat.le_mul_of_pos_left _ hc
    have h := hn₀ (c * (4 * tVal)) hle_n0
    rwa [Nat.mul_div_cancel_left _ hc] at h
  set test : BooleanFunction m := fun w => V (x, List.ofFn w) with htest_def
  have htest : complexity interpretation (single test) ≤ Tc N + 2 := by
    have h := complexity_le_of_append_take L' (delimit (enc x)) le_rfl (f := test) fun w => by
      rw [htest_def, List.take_of_length_le (by simp), hVL', encProd_apply, encBits_apply]
    rwa [length_delimit] at h
  have hgap := abs_card_div_sub_card_div_lt (Design.greedy _ _ _ _ hlen) hhard hs hεs test htest
  set ans := truthTableAnswers (q ⁻¹' B) r x with hans_def
  have hans_eq : ans = (List.range (2 ^ (M * encBlk x))).map fun i =>
      @decide ((BitString.enumList (M * encBlk x)).getD i [] ∈ B)
        (Classical.propDecidable _) := by
    rw [hans_def, truthTableAnswers_eq_map_range]
    rfl
  have hslice_eq : ∀ y : Fin (nwBlock x) → Bool,
      encodedFromTable M (encBlk x) ans (List.ofFn y) = encodedSlice B M (nwBlock x) y := by
    intro y
    rw [hans_eq]
    exact encodedFromTable_eq_encodedSlice B M (nwBlock x) y
  have hseeds :
      #{z : Fin (seedLen x) → Bool | V (x, gen (x, ans) (List.ofFn z)) = true} =
      #{z | test (generator (Design.greedy ((bNW + 1) * tVal) (c * (4 * tVal)) (tVal - 1) m hlen)
        (encodedSlice B M (c * (4 * tVal))) z) = true} := by
    refine congrArg _ (filter_congr fun z _ => ?_)
    dsimp only [gen, seedLen, nwBlock, ov, outLen]
    rw [htest_def, listGenerator_take_greedyMasks hlen]
    have hgen_eq :
        generator (Design.greedy ((bNW + 1) * tVal) (c * (4 * tVal)) (tVal - 1) m hlen)
          (fun y => encodedFromTable M (encBlk x) ans (List.ofFn y)) z =
        generator (Design.greedy ((bNW + 1) * tVal) (c * (4 * tVal)) (tVal - 1) m hlen)
          (encodedSlice B M (c * (4 * tVal))) z := by
      ext i
      exact hslice_eq _
    rw [hgen_eq]
  have hdec_iff :=
    seedDecider_eq_true_iff
      (A := {xa : α × List Bool | xa.1 ∈ A})
      (V := fun p' : (α × List Bool) × List Bool => V (p'.1.1, p'.2))
      (x := (x, ans)) (m := m)
      (fun hx => boundedErrorAt_true_iff.mp ((hdec x).1 hx))
      (fun hx => boundedErrorAt_false_iff.mp ((hdec x).2 hx)) gen (fun xa' => seedLen xa'.1)
      (by
        have hacc : acceptCount (fun p' : (α × List Bool) × List Bool => V (p'.1.1, p'.2))
            (x, ans) m = acceptCount V x m := rfl
        rw [hacc]
        dsimp only
        rw [hseeds]
        exact hgap)
  exact hdec_iff.symm

end Cslib.Complexity
