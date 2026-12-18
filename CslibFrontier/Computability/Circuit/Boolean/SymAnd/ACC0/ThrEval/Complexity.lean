/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BoxCore
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BoxStage23
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brute-force fallback certificate and Williams regime complexity reduction

Proves the native `MultiTapeTM` `ComputableInOWithOutput` certificate for `bruteEval` and
establishes that
the combined regime-test plus fast/brute-force runtime collapses to `O(symAndThrEvalTime c)` via
`rectMatMulTime_le_of_regime` inside Williams's rectangular matrix-multiplication regime.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.computableInO_bruteEval`: unconditional brute-force
  `MultiTapeTM` certificate for `bruteEval`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.symAndThr_combined_bound`: unified upper bound reducing
  both branches of the algorithm to `O(symAndThrEvalTime c)`.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! #### 4.7 Brute-force fallback, regime simplification, and headline theorem -/

private theorem bruteEval_cost_le (dm ds : ℕ) (x : SymAndThrInstance) :
    let D := max (max dm ds) 2
    ((encSymAndThrInstance x).length +
      ((encSymAndThrInstance x).length + 2 ^ x.n * (x.n + 1) ^ dm)) +
    ((encProd (encList (encList encIntLTFCode)) (encList encBits)
        (x.gates, allMasks x.n)).length +
      ((allMasks x.n).length + 1) *
        ((encList (encList encIntLTFCode) x.gates).length +
          listMax (fun bs => (encBits bs).length) (allMasks x.n) + 1) ^ ds) ≤
    16 * ((2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ D + 1) := by
  intro D
  set E := (encSymAndThrInstance x).length
  set W := E + x.n + 1
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  have h2n : 1 ≤ 2 ^ x.n := Nat.one_le_two_pow
  have hWD : W ≤ W ^ D := Nat.le_self_pow (by dsimp only [D]; omega) W
  have hWDm : (x.n + 1) ^ dm ≤ W ^ D :=
    (Nat.pow_le_pow_left (by dsimp only [W]; omega) dm).trans
      (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega))
  have hmax_m : listMax (fun bs => (encBits bs).length) (allMasks x.n) ≤ x.n :=
    listMax_le fun bs hbs => by
      rw [allMasks_eq, List.mem_map] at hbs
      obtain ⟨_, _, rfl⟩ := hbs
      rw [encBits_apply, length_lowBits]
  have hg_le : (encList (encList encIntLTFCode) x.gates).length ≤ E :=
    encSymAndThrInstance_gates_length_le x
  have hWds : ((encList (encList encIntLTFCode) x.gates).length +
      listMax (fun bs => (encBits bs).length) (allMasks x.n) + 1) ^ ds ≤ W ^ D :=
    (Nat.pow_le_pow_left (by dsimp only [W]; omega) ds).trans
      (Nat.pow_le_pow_right hW1 (by dsimp only [D]; omega))
  have ham_enc : (encList encBits (allMasks x.n)).length ≤ 2 ^ x.n * (2 * x.n + 1) := by
    have h1 := length_encList_le encBits (allMasks x.n) (b := x.n) fun bs hbs => by
      rw [allMasks_eq, List.mem_map] at hbs
      obtain ⟨_, _, rfl⟩ := hbs
      rw [encBits_apply, length_lowBits]
    simpa only [length_allMasks] using h1
  have hpair : (encProd (encList (encList encIntLTFCode)) (encList encBits)
      (x.gates, allMasks x.n)).length ≤ 2 * E + 2 ^ x.n * (2 * x.n + 1) + 1 := by
    enc_len
  have h1 : 2 ^ x.n * (2 * x.n + 1) ≤ 2 * ((2 ^ x.n + 1) * W ^ D) := by
    have : 2 * x.n + 1 ≤ 2 * W ^ D := by dsimp only [W] at hWD ⊢; omega
    calc 2 ^ x.n * (2 * x.n + 1) ≤ (2 ^ x.n + 1) * (2 * W ^ D) :=
          Nat.mul_le_mul (Nat.le_succ _) this
      _ = 2 * ((2 ^ x.n + 1) * W ^ D) := by ring
  have h2 : 2 ^ x.n * (x.n + 1) ^ dm ≤ (2 ^ x.n + 1) * W ^ D :=
    Nat.mul_le_mul (Nat.le_succ _) hWDm
  have h3 : ((allMasks x.n).length + 1) *
      ((encList (encList encIntLTFCode) x.gates).length +
        listMax (fun bs => (encBits bs).length) (allMasks x.n) + 1) ^ ds ≤
      (2 ^ x.n + 1) * W ^ D := by
    rw [length_allMasks]
    exact Nat.mul_le_mul_left _ hWds
  have hE : E ≤ (2 ^ x.n + 1) * W ^ D :=
    ((by dsimp only [W]; omega : E ≤ W).trans hWD).trans (Nat.le_mul_of_pos_left _ (by omega))
  have h1_le : 1 ≤ (2 ^ x.n + 1) * W ^ D :=
    Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hW1)
  dsimp only [E, W] at hpair h1 h2 h3 hE h1_le ⊢
  omega

theorem computableInO_bruteEval :
    ∃ d, ComputableInOWithOutput bruteEval encSymAndThrInstance (encList encNat)
      (fun x => (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ d)
      (fun x => (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ d) := by
  obtain ⟨dm, hm⟩ := computableInO_allMasks
  have hcnt_poly : ComputableInPolyTime
      (fun q : List (List IntLTFCode) × List Bool =>
        q.1.countP fun g => g.all (evalIntLTFCodeBits q.2))
      (encProd (encList (encList encIntLTFCode)) encBits) encNat :=
    unary_to_binary.comp (countPWithInput
      (by polytime : ComputableInPolyTime Prod.fst
        (encProd (encList (encList encIntLTFCode)) encBits) (encList (encList encIntLTFCode)))
      (allWithInput
        (by polytime : ComputableInPolyTime Prod.snd
          (encProd (encProd (encList (encList encIntLTFCode)) encBits) (encList encIntLTFCode))
          (encList encIntLTFCode))
        (polyTime_evalIntLTFCodeBits.comp (by polytime : ComputableInPolyTime
          (fun p : ((List (List IntLTFCode) × List Bool) × List IntLTFCode) × IntLTFCode =>
            (p.1.1.2, p.2))
          (encProd (encProd (encProd (encList (encList encIntLTFCode)) encBits)
            (encList encIntLTFCode)) encIntLTFCode)
          (encProd encBits encIntLTFCode)))))
  obtain ⟨ds, hs⟩ := computableInO_streamMapWith _ hcnt_poly
  have hcomp := hs.comp (encSymAndThrInstance_gates_inO.prod (hm.comp encSymAndThrInstance_n_inO))
  exact ⟨max (max dm ds) 2, (hcomp.of_enc_eq fun _ => rfl).weaken
    ⟨16, bruteEval_cost_le dm ds⟩ ⟨16, bruteEval_cost_le dm ds⟩⟩

private theorem regime_M_D_B_le {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2)) :
    let p := evalParamsOf x
    (4 * p.dIn) ^ 9 ≤ p.N₁ ∧ p.M ≤ p.N₂ ∧ p.dIn ≤ p.N₂ ∧ p.B ≤ p.N₂ := by
  intro p
  have hM : p.M = x.gates.length := evalParams_M x
  have hK : p.K = x.maxFanIn := evalParams_K x
  have hN1 : p.N₁ = 2 ^ ((x.n + 1) / 2) := rfl
  have hN2 : p.N₂ = 2 ^ (x.n / 2) := rfl
  have hB_eq : p.B = max 1 (p.M * p.K) := rfl
  have hB_pos : 0 < p.B := evalParams_B_pos x
  have hN1_le_2N2 : p.N₁ ≤ 2 * p.N₂ := by
    rw [hN1, hN2, show 2 * 2 ^ (x.n / 2) = 2 ^ (x.n / 2 + 1) by rw [pow_succ']]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hD_le_MBK : p.dIn ≤ p.M * p.B ^ p.K := by
    change innerDim p.B x.gates ≤ p.M * p.B ^ p.K
    rw [innerDim, hM, hK]
    simpa only [smul_eq_mul, List.length_map] using
      List.sum_le_length_nsmul (x.gates.map fun g => p.B ^ g.length) (p.B ^ x.maxFanIn)
        fun v hv => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
          exact Nat.pow_le_pow_right hB_pos (le_listMax (f := List.length) hg)
  have h4D_reg : (4 * p.dIn) ^ 9 ≤ p.N₁ := by
    have h1 : 4 * p.dIn ≤
        4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn := by
      have : 4 * p.dIn ≤ 4 * (p.M * p.B ^ p.K) := Nat.mul_le_mul_left 4 hD_le_MBK
      rw [hM, hK, hB_eq, hM, hK] at this
      linarith
    exact (Nat.pow_le_pow_left h1 9).trans (hN1.symm ▸ hreg)
  have hbound_le_N2 {v : ℕ}
      (hv : 4 * v ≤ 4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) :
      v ≤ p.N₂ := by
    have h2 : 4 * v ≤ p.N₁ :=
      (Nat.le_self_pow (by decide : 9 ≠ 0) _).trans
        ((Nat.pow_le_pow_left hv 9).trans (hN1.symm ▸ hreg))
    omega
  have hM_le : p.M ≤ p.N₂ := by
    rcases Nat.eq_zero_or_pos p.M with h0 | hMp
    · omega
    · exact hbound_le_N2 (by
        rw [hM]
        exact Nat.le_mul_of_pos_right _
          (Nat.pow_pos (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))))
  have hD_le : p.dIn ≤ p.N₂ := by
    have h1 : 4 * p.dIn ≤ p.N₁ := (Nat.le_self_pow (by decide : 9 ≠ 0) _).trans h4D_reg
    omega
  have hB_le : p.B ≤ p.N₂ := by
    rcases Nat.eq_zero_or_pos p.M with hM0 | hMp
    · rw [hB_eq, hM0, zero_mul, max_eq_left (Nat.zero_le 1)]
      exact evalParams_N2_pos x
    · rcases Nat.eq_zero_or_pos p.K with hK0 | hKp
      · rw [hB_eq, hK0, mul_zero, max_eq_left (Nat.zero_le 1)]
        exact evalParams_N2_pos x
      · exact hbound_le_N2 (by
          have hBp : p.B ≤ p.B ^ p.K := Nat.le_self_pow (by omega) p.B
          have h4 : 4 * p.B ≤ 4 * p.M * p.B ^ p.K := calc
            4 * p.B = 4 * 1 * p.B := by ring
            _ ≤ 4 * p.M * p.B ^ p.K := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hMp) hBp
          simpa only [hM, hK, hB_eq] using h4)
  exact ⟨h4D_reg, hM_le, hD_le, hB_le⟩

private theorem regime_param_bounds {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2)) :
    let p := evalParamsOf x
    (4 * p.dIn) ^ 9 ≤ p.N₁ ∧ p.M ≤ p.N₂ ∧ p.dIn ≤ p.N₂ ∧ p.B ≤ p.N₂ ∧
    p.lTot ≤ p.N₂ ∧ p.lTot * p.bucketSz ≤ 2 * p.N₁ ∧ p.N₁ * p.N₁ ≤ 2 * 2 ^ x.n := by
  intro p
  obtain ⟨h4D_reg, hM_le, hD_le, hB_le⟩ := regime_M_D_B_le hreg
  have h2n : p.N₁ * p.N₂ = 2 ^ x.n := evalParams_N1_mul_N2 x
  have hN1_le_2N2 : p.N₁ ≤ 2 * p.N₂ := by
    change 2 ^ ((x.n + 1) / 2) ≤ 2 * 2 ^ (x.n / 2)
    rw [show 2 * 2 ^ (x.n / 2) = 2 ^ (x.n / 2 + 1) by rw [pow_succ']]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN1_sq : p.N₁ * p.N₁ ≤ 2 * 2 ^ x.n := calc
    p.N₁ * p.N₁ ≤ (2 * p.N₂) * p.N₁ := Nat.mul_le_mul_right _ hN1_le_2N2
    _ = 2 * (p.N₁ * p.N₂) := by ring
    _ = 2 * 2 ^ x.n := by rw [h2n]
  have hL_le_MK : p.lTot ≤ p.M * p.K := by
    rw [evalParams_lTot x, evalParams_M x, evalParams_K x]
    simpa only [smul_eq_mul, List.length_map] using
      List.sum_le_length_nsmul (x.gates.map List.length) x.maxFanIn
        fun l hl => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
          exact le_listMax (f := List.length) hg
  have hL_le_B : p.lTot ≤ p.B := hL_le_MK.trans (le_max_right _ _)
  have hL_le_N2 : p.lTot ≤ p.N₂ := hL_le_B.trans hB_le
  have hLb_le : p.lTot * p.bucketSz ≤ 2 * p.N₁ := by
    have h1 : p.B * p.bucketSz ≤ p.N₁ + p.B := by
      dsimp only [p, evalParamsOf]
      have := Nat.mul_div_le (2 ^ ((x.n + 1) / 2) + max 1 ((scanMeta x).M * (scanMeta x).K) - 1)
        (max 1 ((scanMeta x).M * (scanMeta x).K))
      omega
    have hBN1 : p.B ≤ p.N₁ := hB_le.trans (evalParams_N2_le_N1 x)
    exact (Nat.mul_le_mul_right _ hL_le_B).trans (by omega)
  exact ⟨h4D_reg, hM_le, hD_le, hB_le, hL_le_N2, hLb_le, hN1_sq⟩

private theorem matPOf_entry_zero_or_one {x : SymAndThrInstance}
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    ∀ z ∈ matPOf x, z = 0 ∨ z = 1 := by
  let p := evalParamsOf x
  have hP_spec := buildP_spec x hvalid
  have hP_len : (matPOf x).length = p.N₁ * p.dIn := hP_spec.1
  intro z hz
  obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem hz
  have hidx : idx < p.N₁ * p.dIn := hP_len ▸ hi
  have hDpos : 0 < p.dIn := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
  have ha : idx / p.dIn < p.N₁ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hd : idx % p.dIn < innerDim p.B x.gates := Nat.mod_lt idx hDpos
  have hmem_r : idx % p.dIn ∈ (List.range x.gates.length).flatMap fun j =>
      (List.range (p.B ^ (x.gates.getD j []).length)).map (colOff p.B x.gates j + ·) := by
    rw [← range_innerDim_eq_flatMap]
    exact List.mem_range.mpr hd
  obtain ⟨j, hj, hσm⟩ := List.mem_flatMap.mp hmem_r
  obtain ⟨σ, hσ, hdeq⟩ := List.mem_map.mp hσm
  have hj' := List.mem_range.mp hj
  have hσ' : σ < p.B ^ x.gates[j].length := by
    have h := List.mem_range.mp hσ
    rwa [List.getD_eq_getElem _ _ hj'] at h
  have hget := hP_spec.2 (idx / p.dIn) ha j hj' σ hσ'
  dsimp only [p] at hdeq hget
  rw [hdeq, Nat.div_add_mod', List.getD_eq_getElem _ _ hi] at hget
  rw [hget]
  split_ifs <;> simp

private theorem regime_fastLen_le {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2))
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    fastLen x ≤ 12 * (2 ^ x.n + 1) := by
  let p := evalParamsOf x
  obtain ⟨_, hM_le, hD_le, _, hL_le_N2, hLb_le, hN1_sq⟩ := regime_param_bounds hreg
  have h2n : p.N₁ * p.N₂ = 2 ^ x.n := evalParams_N1_mul_N2 x
  have hbt_len : (betaTableOf x).length = p.lTot * p.N₂ := by
    rw [buildBetaTable_spec x hvalid, List.length_map, List.length_range]
  have hP_len : (matPOf x).length = p.N₁ * p.dIn := (buildP_spec x hvalid).1
  have hLN1 : p.lTot * p.N₁ ≤ 2 ^ x.n := by
    rw [← h2n, Nat.mul_comm p.N₁]
    exact Nat.mul_le_mul_right _ hL_le_N2
  have hLN2 : p.lTot * p.N₂ ≤ 2 ^ x.n := by
    rw [← h2n]
    exact Nat.mul_le_mul_right _ (hL_le_N2.trans (evalParams_N2_le_N1 x))
  have hLN2b : p.lTot * (p.N₂ * (p.bucketSz + 1)) ≤ 3 * 2 ^ x.n := by
    calc p.lTot * (p.N₂ * (p.bucketSz + 1))
        = (p.lTot * p.bucketSz) * p.N₂ + p.lTot * p.N₂ := by ring
      _ ≤ (2 * p.N₁) * p.N₂ + 2 ^ x.n := Nat.add_le_add (Nat.mul_le_mul_right _ hLb_le) hLN2
      _ = 3 * 2 ^ x.n := by rw [Nat.mul_assoc, h2n]; ring
  have hL_term : p.lTot * (p.N₁ + p.N₂ * (p.bucketSz + 1)) ≤ 4 * 2 ^ x.n := by
    rw [Nat.mul_add]
    omega
  have hNM : p.N₁ * p.M ≤ 2 ^ x.n := by
    rw [← h2n]
    exact Nat.mul_le_mul_left _ hM_le
  have hND : p.N₁ * p.dIn ≤ 2 ^ x.n := by
    rw [← h2n]
    exact Nat.mul_le_mul_left _ hD_le
  have hN1_MD : p.N₁ * (p.M + p.dIn) ≤ 2 * 2 ^ x.n := by
    rw [Nat.mul_add]
    omega
  have hMN2 : p.M * p.N₂ ≤ 2 ^ x.n := by
    rw [← h2n]
    exact Nat.mul_le_mul_right _ (hM_le.trans (evalParams_N2_le_N1 x))
  dsimp only [fastLen, p] at hbt_len hP_len hN1_sq hL_term hN1_MD hMN2 hLN2 hND ⊢
  rw [hbt_len, hP_len]
  omega

private theorem regime_maxGateEnc_le {x : SymAndThrInstance}
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let P := x.n + x.maxFanIn + x.maxWeightBits + (encSymAndThrInstance x).length.size + 1
    maxGateEnc x ≤ 25 * P ^ 3 := by
  intro P
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP_xn : x.n ≤ P := by dsimp only [P]; omega
  have hP_K : x.maxFanIn ≤ P := by dsimp only [P]; omega
  have hP_W : x.maxWeightBits ≤ P := by dsimp only [P]; omega
  have hP_sq : P ≤ P ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right P hP1
  have hP_cu : P ^ 2 ≤ P ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hP1
  refine listMax_le fun g hg => ?_
  have hgl : g.length ≤ x.maxFanIn := le_listMax (f := List.length) hg
  have hL_enc : ∀ L ∈ g, (encIntLTFCode L).length ≤ 10 * P ^ 2 := fun L hL => by
    have hwlen : L.weights.length ≤ x.n := hvalid g hg L hL
    have hWL : ltfBits L ≤ x.maxWeightBits :=
      (le_listMax (f := ltfBits) hL).trans (le_listMax (f := fun g => listMax ltfBits g) hg)
    have hw_el : ∀ w ∈ L.weights, (encIntBin w).length ≤ x.maxWeightBits := fun w hw => by
      rw [length_encIntBin]
      exact ((le_listMax (f := fun w : ℤ => w.natAbs.size + 1) hw).trans
        (le_max_right _ _)).trans hWL
    have hws := length_encList_le_mul encIntBin hwlen hw_el
    have ht : (encIntBin L.threshold).length ≤ x.maxWeightBits := by
      rw [length_encIntBin]
      exact (le_max_left _ _).trans hWL
    have h1 : (encIntLTFCode L).length ≤
        2 * (encList encIntBin L.weights).length + (encIntBin L.threshold).length + 4 := by
      enc_len [encIntLTFCode_apply, encIntLTFCodeFields]
    have hmul : x.n * (2 * x.maxWeightBits + 1) ≤ 3 * P ^ 2 := calc
      x.n * (2 * x.maxWeightBits + 1) ≤ P * (3 * P) := Nat.mul_le_mul hP_xn (by omega)
      _ = 3 * P ^ 2 := by ring
    omega
  have h1 := length_encList_le_mul encIntLTFCode hgl hL_enc
  have hmul : x.maxFanIn * (2 * (10 * P ^ 2) + 1) ≤ 21 * P ^ 3 := calc
    x.maxFanIn * (2 * (10 * P ^ 2) + 1) ≤ P * (21 * P ^ 2) := Nat.mul_le_mul hP_K (by omega)
    _ = 21 * P ^ 3 := by ring
  omega

private theorem regime_fastWidth_le {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2))
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let E := (encSymAndThrInstance x).length
    let P := x.n + x.maxFanIn + x.maxWeightBits + E.size + 1
    fastWidth x ≤ 60 * P ^ 3 := by
  intro E P
  let p := evalParamsOf x
  obtain ⟨_, _, _, hB_le, _, _, _⟩ := regime_param_bounds hreg
  have hK : p.K = x.maxFanIn := evalParams_K x
  have hW : p.W = x.maxWeightBits := evalParams_W x
  have hfl := regime_fastLen_le hreg hvalid
  have hfl_sz : (fastLen x).size ≤ x.n + 5 := by
    refine Nat.size_le.mpr (hfl.trans_lt ?_)
    have : 2 ^ (x.n + 5) = 32 * 2 ^ x.n := by rw [pow_add]; ring
    have := Nat.one_le_two_pow (n := x.n)
    omega
  have hP1 : 1 ≤ P := by dsimp only [P]; omega
  have hP_xn : x.n ≤ P := by dsimp only [P]; omega
  have hP_K : x.maxFanIn ≤ P := by dsimp only [P]; omega
  have hP_W : x.maxWeightBits ≤ P := by dsimp only [P]; omega
  have hP_sq : P ≤ P ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right P hP1
  have hP_cu : P ^ 2 ≤ P ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hP1
  have hmg : maxGateEnc x ≤ 25 * P ^ 3 := regime_maxGateEnc_le hvalid
  have hbt_max : listMax (fun β => (encNat β).length) (betaTableOf x) ≤ x.n + 2 := by
    refine listMax_le fun β hβ => ?_
    rw [buildBetaTable_spec x hvalid, List.mem_map] at hβ
    obtain ⟨idx, hi, rfl⟩ := hβ
    have ht : idx / p.N₂ < p.lTot :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.mp hi)
    have hle := (betaSpec_props x hvalid ht (a := 0) (evalParams_N1_pos x) (b := idx % p.N₂)).1
    have hBN : p.B ≤ 2 ^ x.n :=
      hB_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [length_encNat_eq_size]
    refine Nat.size_le.mpr (lt_of_le_of_lt (hle.trans hBN) ?_)
    rw [pow_succ, pow_succ]
    have := Nat.one_le_two_pow (n := x.n)
    omega
  have hP_max : listMax (fun z => (encIntBin z).length) (matPOf x) ≤ 2 :=
    listMax_le fun z hz => by
      rcases matPOf_entry_zero_or_one hvalid z hz with rfl | rfl <;> (rw [length_encIntBin]; decide)
  have hKfl : p.K * (fastLen x).size ≤ 6 * P ^ 2 := by
    rw [hK]
    calc x.maxFanIn * (fastLen x).size ≤ P * (6 * P) := Nat.mul_le_mul hP_K (by omega)
      _ = 6 * P ^ 2 := by ring
  have hE_le : (encSymAndThrInstance x).length.size ≤ P := by dsimp only [P, E]; omega
  dsimp only [fastWidth]
  dsimp only [p] at hK hW hKfl
  rw [hK] at hKfl ⊢
  rw [hW]
  omega

private theorem regime_fast_bounds {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2))
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let E := (encSymAndThrInstance x).length
    let P := x.n + x.maxFanIn + x.maxWeightBits + E.size + 1
    fastLen x ≤ 12 * (2 ^ x.n + 1) ∧
    fastWidth x ≤ 60 * P ^ 3 ∧
    (4 * p.dIn) ^ 9 ≤ p.N₁ ∧
    (matPOf x).length ≤ p.N₁ * p.dIn ∧
    (matQOf x).length ≤ p.dIn * p.N₁ ∧
    maxEntryBits (matMulInputOf x) ≤ 1 := by
  have hMEB : maxEntryBits (matMulInputOf x) ≤ 1 := by
    dsimp only [maxEntryBits, matMulInputOf]
    refine max_le (listMax_le fun z hz => ?_) (listMax_le fun z hz => ?_)
    · rcases matPOf_entry_zero_or_one hvalid z hz with rfl | rfl <;> decide
    · rcases (matQOf_bounds x).2 z hz with rfl | rfl <;> decide
  exact ⟨regime_fastLen_le hreg hvalid, regime_fastWidth_le hreg hvalid,
    (regime_param_bounds hreg).1, (buildP_spec x hvalid).1.le, (buildQ_spec x hvalid).1.le, hMEB⟩

private theorem symAndThr_rectMatMul_bound {c_rm c : ℕ} (hc : c_rm ≤ c) {x : SymAndThrInstance}
    (hreg : (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
      2 ^ ((x.n + 1) / 2))
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let E := (encSymAndThrInstance x).length
    let P := x.n + x.maxFanIn + x.maxWeightBits + E.size + 1
    rectMatMulTime c_rm (matMulInputOf x) ≤ 9 * (65 ^ c * ((2 ^ x.n + E + 1) * P ^ c)) := by
  intro E P
  obtain ⟨_, _, h4D, hPl, hQl, hMEB⟩ := regime_fast_bounds hreg hvalid
  have h1 := rectMatMulTime_le_of_regime (inp := matMulInputOf x) c_rm h4D hPl hQl
  have hN1_sq : (matMulInputOf x).N ^ 2 ≤ 2 * 2 ^ x.n := by
    simpa [matMulInputOf, sq] using (regime_param_bounds hreg).2.2.2.2.2.2
  have hN1_sz : (matMulInputOf x).N.size ≤ x.n + 1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have hpw : ((matMulInputOf x).N.size + maxEntryBits (matMulInputOf x) + 1) ^ c_rm ≤
      3 ^ c_rm * P ^ c :=
    ((Nat.pow_le_pow_left (by dsimp only [P]; omega) c_rm).trans_eq (Nat.mul_pow _ _ _)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by dsimp only [P]; omega) hc))
  have h18 : 6 ^ c_rm * 3 ^ c_rm ≤ 65 ^ c := by
    rw [← Nat.mul_pow]
    exact (Nat.pow_le_pow_left (by decide : 6 * 3 ≤ 65) c_rm).trans
      (Nat.pow_le_pow_right (by decide) hc)
  have h2 := h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (by omega : (matMulInputOf x).N ^ 2 + 1 ≤ 3 * (2 ^ x.n + E + 1)) hpw))
  calc rectMatMulTime c_rm (matMulInputOf x)
      ≤ 3 * 6 ^ c_rm * (3 * (2 ^ x.n + E + 1) * (3 ^ c_rm * P ^ c)) := h2
    _ = 9 * (6 ^ c_rm * 3 ^ c_rm) * ((2 ^ x.n + E + 1) * P ^ c) := by ring
    _ ≤ 9 * 65 ^ c * ((2 ^ x.n + E + 1) * P ^ c) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 h18)
    _ = 9 * (65 ^ c * ((2 ^ x.n + E + 1) * P ^ c)) := by ring

private theorem symAndThr_combined_bound_fast {dr df c_rm db c : ℕ}
    (hc : max (max (3 * dr + 1) (max (3 * df + 1) c_rm)) (max (db + 1) (dr + 2)) ≤ c)
    (x : SymAndThrInstance) (hreg : inFastRegime x = true) :
    ((encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ dr) +
      (fastBox df x + rectMatMulTime c_rm (matMulInputOf x)) ≤
      65 ^ c * 1000 * (symAndThrEvalTime c x + 1) := by
  let E := (encSymAndThrInstance x).length
  obtain ⟨hreg_ineq, hvalid⟩ := (inFastRegime_eq_true_iff x).mp hreg
  obtain ⟨hfl, hfw, _, _, _, _⟩ := regime_fast_bounds hreg_ineq hvalid
  let P := x.n + x.maxFanIn + x.maxWeightBits + E.size + 1
  have hP1 : 1 ≤ P := Nat.succ_pos _
  have hP3 : 1 ≤ P ^ 3 := Nat.one_le_pow _ _ hP1
  have hfw' : fastWidth x ≤ 60 * P ^ 3 := hfw
  have hmeta_M : x.gates.length ≤ 2 ^ x.n := by
    rw [← evalParams_M x]
    exact (regime_param_bounds hreg_ineq).2.1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hmw_le : metaW x + 1 ≤ 61 * P ^ 3 := by
    have hns := Nat.size_le_self x.n
    have hMs : x.gates.length.size ≤ (fastLen x).size := by
      rw [← evalParams_M x]
      exact Nat.size_le_size (fastLen_dom x).M_le
    dsimp only [metaW, fastWidth] at hfw' ⊢
    omega
  have hpow_le (k : ℕ) (hk : 3 * k ≤ c) : (61 * P ^ 3) ^ k ≤ 65 ^ c * P ^ c := by
    rw [Nat.mul_pow, ← pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by decide : 61 ≤ 65) k).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.pow_le_pow_right hP1 hk)
  let S := 65 ^ c * ((2 ^ x.n + E + 1) * P ^ c)
  have ht_reg : (x.gates.length + 1) * (metaW x + 1) ^ dr ≤ S := by
    have h1 := (Nat.pow_le_pow_left hmw_le dr).trans (hpow_le dr (by omega))
    exact (Nat.mul_le_mul (by omega : x.gates.length + 1 ≤ 2 ^ x.n + E + 1) h1).trans_eq
      (by dsimp only [S]; ring)
  have ht_fb : (fastLen x + 1) * (fastWidth x + 1) ^ df ≤ 13 * S := by
    have h1 := (Nat.pow_le_pow_left (by omega : fastWidth x + 1 ≤ 61 * P ^ 3) df).trans
      (hpow_le df (by omega))
    exact (Nat.mul_le_mul (by have := Nat.one_le_two_pow (n := x.n); omega :
      fastLen x + 1 ≤ 13 * (2 ^ x.n + E + 1)) h1).trans_eq (by dsimp only [S]; ring)
  have ht_rm : rectMatMulTime c_rm (matMulInputOf x) ≤ 9 * S :=
    symAndThr_rectMatMul_bound (by omega) hreg_ineq hvalid
  have hE_le : E ≤ S :=
    ((by omega : E ≤ 2 ^ x.n + E + 1).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hP1))
      ).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide)))
  rw [symAndThrEvalTime, ite_eq_left ⟨hreg_ineq, hvalid⟩]
  have hS_rhs : 25 * S ≤ 65 ^ c * 1000 * ((2 ^ x.n + E + 1) * P ^ c + 1) := by
    dsimp only [S]
    calc 25 * (65 ^ c * ((2 ^ x.n + E + 1) * P ^ c))
        = 65 ^ c * 25 * ((2 ^ x.n + E + 1) * P ^ c) := by ring
      _ ≤ 65 ^ c * 1000 * ((2 ^ x.n + E + 1) * P ^ c + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by decide)) (Nat.le_succ _)
  dsimp only [fastBox, linearPolyBox, E, P] at ht_reg ht_fb ht_rm hE_le hS_rhs ⊢
  omega

private theorem symAndThr_combined_bound_brute {dr df c_rm db c : ℕ}
    (hc : max (max (3 * dr + 1) (max (3 * df + 1) c_rm)) (max (db + 1) (dr + 2)) ≤ c)
    (x : SymAndThrInstance) (hreg : ¬ inFastRegime x = true) :
    ((encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ dr) +
      (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ db ≤
      65 ^ c * 1000 * (symAndThrEvalTime c x + 1) := by
  let E := (encSymAndThrInstance x).length
  rw [symAndThrEvalTime, ite_eq_right fun h => hreg ((inFastRegime_eq_true_iff x).mpr h)]
  let Q := E + x.n + 1
  have hQ1 : 1 ≤ Q := Nat.succ_pos _
  have hM_le : x.gates.length ≤ E := length_gates_le_enc x
  have hmw_le : metaW x + 1 ≤ 5 * Q := by
    have := maxGateEnc_le_enc x
    have := Nat.size_le_self x.n
    have := (Nat.size_le_self x.gates.length).trans hM_le
    have := Nat.size_le_self (encSymAndThrInstance x).length
    dsimp only [metaW, Q, E]
    omega
  let S := 65 ^ c * ((2 ^ x.n + 1) * Q ^ c)
  have ht_reg : (x.gates.length + 1) * (metaW x + 1) ^ dr ≤ S := by
    have h1 := (Nat.pow_le_pow_left hmw_le dr).trans_eq (Nat.mul_pow _ _ _)
    have h5 : 5 ^ dr ≤ 65 ^ c :=
      (Nat.pow_le_pow_left (by decide : 5 ≤ 65) dr).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hq : Q * Q ^ dr ≤ Q ^ c := pow_succ' Q dr ▸ Nat.pow_le_pow_right hQ1 (by omega)
    have h2 : (x.gates.length + 1) * (5 ^ dr * Q ^ dr) ≤ 65 ^ c * Q ^ c := by
      calc (x.gates.length + 1) * (5 ^ dr * Q ^ dr)
          = 5 ^ dr * ((x.gates.length + 1) * Q ^ dr) := by ring
        _ ≤ 65 ^ c * (Q * Q ^ dr) :=
            Nat.mul_le_mul h5 (Nat.mul_le_mul_right _ (by dsimp only [Q]; omega))
        _ ≤ 65 ^ c * Q ^ c := Nat.mul_le_mul_left _ hq
    exact (Nat.mul_le_mul_left _ h1).trans
      (h2.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  have ht_br : (2 ^ x.n + 1) * Q ^ db ≤ S :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ1 (by omega))).trans
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide)))
  have hE_le : E ≤ S :=
    ((by dsimp only [Q]; omega : E ≤ Q).trans (Nat.le_self_pow (by omega) Q)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))))
  have hS_rhs : 3 * S ≤ 65 ^ c * 1000 * ((2 ^ x.n + 1) * Q ^ c + 1) := by
    dsimp only [S]
    calc 3 * (65 ^ c * ((2 ^ x.n + 1) * Q ^ c))
        = 65 ^ c * 3 * ((2 ^ x.n + 1) * Q ^ c) := by ring
      _ ≤ 65 ^ c * 1000 * ((2 ^ x.n + 1) * Q ^ c + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by decide)) (Nat.le_succ _)
  dsimp only [Q, E] at ht_reg ht_br hE_le hS_rhs ⊢
  omega

theorem symAndThr_combined_bound {dr df c_rm db c : ℕ}
    (hc : max (max (3 * dr + 1) (max (3 * df + 1) c_rm)) (max (db + 1) (dr + 2)) ≤ c)
    (x : SymAndThrInstance) :
    ((encSymAndThrInstance x).length + (x.gates.length + 1) * (metaW x + 1) ^ dr) +
      (if inFastRegime x then fastBox df x + rectMatMulTime c_rm (matMulInputOf x)
       else (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ db) ≤
      65 ^ c * 1000 * (symAndThrEvalTime c x + 1) := by
  by_cases hreg : inFastRegime x = true
  · rw [ite_eq_left hreg]
    exact symAndThr_combined_bound_fast hc x hreg
  · rw [ite_eq_right hreg]
    exact symAndThr_combined_bound_brute hc x hreg

end Cslib.Circuits.Boolean.SymAnd.ThrEval
