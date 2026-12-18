/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrSAT.Expand
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faster-than-brute-force satisfiability for `ACC⁰[m] ∘ THR` circuits

This module formalizes the **decision (`SAT`) form** after Williams's faster-than-brute-force
algorithm for constant-depth `ACC⁰[m] ∘ THR` circuits ([Williams2014Thr], Theorem 1.2, p. 3 and
Section 2.1, pp. 10–11; conference version in STOC 2014). While [Williams2014Thr], Theorem 1.2
proves the stronger **counting (`#SAT`)** theorem in time `2 ^ (n - n ^ ε)` via `2ℓ` symmetric
`Bit_i` circuits (which remains open), `exists_accThrSAT_decider` proves the decision (`SAT`)
form via a single prefix OR-expansion: for every modulus `m : ℕ` and top-depth bound `d`, there
exist constants `0 < ε < δ < 1` and `c₀ > 0` and a native multi-tape Turing machine decider
`decideSAT` that decides satisfiability of single-output `AccThrCircuit` instances of top depth
at most `d` and weight-counting encoding length `(encAccThrCircuit 1 c).length ≤ 2 ^ (n ^ ε)` on
`n` inputs in time `O(2 ^ (n - c₀ * n ^ δ))`. This decision theorem serves as the SAT-algorithm
step toward [MurrayWilliams2018], Theorem 1.3 (the circuit lower bound itself remains open).

## Source mapping

* **Circuit size and weight convention**: [Williams2014Thr] (Section 1.1, p. 5; Section 2, p. 7
  and fn. 3) measures circuit size by wire count with `O(n log n)`-bit integer weights (reducing
  arbitrary real weights on `n` inputs to `O(n log n)`-bit integers). Here `encAccThrCircuit 1`
  is a weight-counting binary encoding whose length bounds input count, gate count, wire count,
  and all weight and threshold bit-widths; `RealAccThrCircuit.exists_length_encAccThrCircuit_le`
  (`ACC0.Threshold`) bridges arbitrary real-weight `ACC⁰ ∘ THR` circuits to `O(n log n)`-bit
  integer weights with polynomial encoding-length overhead.
* **Depth and modulus conventions**: `c.2.topDepth` counts the depth of the top `ACC⁰[m]` circuit
  over `Unbounded.extSignature` (`NOT`, unbounded `AND`/`OR`, `MOD_m`), excluding the single
  bottom `THR` layer. For `m = 0`, `MOD_0` is unbounded disjunction (`modGate_zero`), so
  `ThrSAT.modZeroToModOne` normalizes every `MOD_0` gate to an unbounded `OR` gate in polynomial
  time without increasing depth or encoding length and delegates to `m = 1`.
* **Asymptotic parameters**: `(ε, δ, c₀, M)` instantiate `ε = (4 * p_root)⁻¹`, `δ = p_root⁻¹`,
  `c₀ = 1 / 2` (with `p_root = 4 * (5 ^ ((d + 1) * (m + 2)) + 1)`), yielding
  `(T c : ℝ) ≤ M * 2 ^ (n - c₀ * n ^ δ) + M` on native multi-tape Turing machines
  (`ComputableInOWithOutput`).

## Proof outline

1. **Prefix OR-expansion (`ThrSAT.expandAccThr`)**: given `c : Σ n, AccThrCircuit n 1` and
   `ℓ = Nat.nthRoot p_root c.1`, fix the first `k = min ℓ c.1` inputs in all `N = 2 ^ k` ways.
   Bottom threshold gates absorb fixed prefix bits into their thresholds, and the top `ACC⁰[m]`
   circuit is replicated `N` times below a single top-level unbounded OR gate (depth `≤ d + 1`).
2. **Algorithmic `ACC⁰ → SYM ∘ AND` compilation (`compileSymAndFixed`)**: compile the expanded top
   circuit into an equivalent `SYM ∘ AND` circuit of fan-in `K ≤ (2 * B₀) ^ S₀` and at most
   `2 ^ ((2 * B₀) ^ S₀)` AND gates in quasi-polynomial time (`computableInO_compileSymAndFixed`).
3. **Threshold substitution (`ThrSAT.substBottomLTFs`)**: replace each positive bit-mask AND gate
   by the selected hardwired bottom threshold gates in polynomial time.
4. **Fast `SYM ∘ AND_K ∘ THR` evaluation (`ThrSAT.symAndThrSAT`)**: run
   `computableInO_symAndThrCountList` (`SymAnd.ACC0.ThrEval`) and stream `SymOutParam.eval`.
   For all sufficiently large `n`, the rectangular matrix-multiplication regime holds, and choosing
   `p_root = 4 * (S₀ + 1)` and `q_root = 4 * p_root` yields time `O(2 ^ (n - (1 / 2) * n ^ δ))`
   with `δ = 1 / p_root` and `ε = 1 / q_root`.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.exists_accThrSAT_decider`: decision (`SAT`) form after
  [Williams2014Thr], Theorem 1.2 on native multi-tape Turing machines (the `#SAT` counting
  theorem of [Williams2014Thr], Theorem 1.2 remains open).

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*,
  Theorem 1.2, p. 3 and Section 2.1, pp. 10–11][Williams2014Thr]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, Theorem 1.3][MurrayWilliams2018]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Filter Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM
open Cslib.Circuits.Boolean.SymAnd.ThrSAT

/-! ### 1. Guard, pipeline, and decider -/

private def accThrGuard (d q_root : ℕ) (c : Σ n, AccThrCircuit n 1) : Bool :=
  decide (c.2.topDepth ≤ d) &&
    decide (((encAccThrCircuit 1 c).length - 1).size ≤ Nat.nthRoot q_root c.1 + 1)

private theorem accThrGuard_eq_true_iff (d q_root : ℕ) (c : Σ n, AccThrCircuit n 1) :
    accThrGuard d q_root c = true ↔
      c.2.topDepth ≤ d ∧ (encAccThrCircuit 1 c).length ≤ 2 ^ (Nat.nthRoot q_root c.1 + 1) := by
  simp only [accThrGuard, Bool.and_eq_true, decide_eq_true_eq, Nat.size_sub_one_le_iff]

private theorem accThrGuard_of_rpow {d q_root : ℕ} (hq : q_root ≠ 0)
    (c : Σ n, AccThrCircuit n 1) (hd : c.2.topDepth ≤ d)
    (hsize : ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ((q_root : ℝ)⁻¹))) :
    accThrGuard d q_root c = true := by
  rw [accThrGuard_eq_true_iff]
  refine ⟨hd, ?_⟩
  have hlt := Real.rpow_lt_natCast_nthRoot_add_one q_root c.1 hq
  have hpow : (2 : ℝ) ^ ((c.1 : ℝ) ^ ((q_root : ℝ)⁻¹)) ≤
      ((2 ^ (Nat.nthRoot q_root c.1 + 1) : ℕ) : ℝ) := by real_log [hlt]
  exact_mod_cast hsize.trans hpow

private theorem polyTime_accThrGuard (d q_root : ℕ) :
    ComputableInPolyTime (accThrGuard d q_root) (encAccThrCircuit 1) encBool := by
  have _ : ComputableInPolyTime (fun c : Σ n, AccThrCircuit n 1 => c.2.topDepth)
      (encAccThrCircuit 1) encUnary :=
    (Circuit.computableInPolyTime_circuitDepth (σ := Unbounded.extSignature)
      Unbounded.encExtOp 1).comp polyTime_accThr_topCircuit
  have _ := polyTime_accThr_n
  have _ : ComputableInPolyTime
      (fun c : Σ n, AccThrCircuit n 1 => ((encAccThrCircuit 1 c).length - 1).size)
      (encAccThrCircuit 1) encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))
  have _ : ComputableInPolyTime
      (fun c : Σ n, AccThrCircuit n 1 => Nat.nthRoot q_root c.1 + 1)
      (encAccThrCircuit 1) encUnary := by polytime
  polytime [accThrGuard]

private def accThrDecider (d m p_root q_root : ℕ) (c : Σ n, AccThrCircuit n 1) : Bool :=
  if accThrGuard d q_root c then symAndThrSAT (accThrCompiled d m p_root c) else false

/-! ### 2. Structural bounds, regime threshold, and analytic complexity -/

private def thrS0 (d m : ℕ) : ℕ := 5 ^ ((d + 1) * (m + 2))
private def thrKComp (d m : ℕ) : ℕ := thrS0 d m + 1
private def thrRootP (d m : ℕ) : ℕ := 4 * thrKComp d m
private def thrRootQ (d m : ℕ) : ℕ := 4 * thrRootP d m

private theorem one_le_thrS0 (d m : ℕ) : 1 ≤ thrS0 d m :=
  Nat.one_le_pow _ _ (by decide)

private theorem two_le_thrKComp (d m : ℕ) : 2 ≤ thrKComp d m := by
  have := one_le_thrS0 d m
  unfold thrKComp
  omega

private theorem thrRootP_gt_one (d m : ℕ) : 1 < thrRootP d m := by
  have := two_le_thrKComp d m
  unfold thrRootP
  omega

private theorem thrRoot_chain (d m n : ℕ) :
    Nat.nthRoot (thrRootQ d m) n ≤ Nat.nthRoot (2 * thrRootP d m) n ∧
      Nat.nthRoot (2 * thrRootP d m) n ≤ Nat.nthRoot (thrRootP d m) n ∧
      Nat.nthRoot (thrRootP d m) n ≤ n := by
  have hp : 0 < thrRootP d m := lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)
  have hq : Nat.nthRoot (thrRootQ d m) n ^ 2 ≤ Nat.nthRoot (2 * thrRootP d m) n := by
    rw [show thrRootQ d m = 2 * (2 * thrRootP d m) by unfold thrRootQ; ring]
    exact Nat.nthRoot_pow_le_nthRoot two_ne_zero (by omega) n
  have ha : Nat.nthRoot (2 * thrRootP d m) n ^ 2 ≤ Nat.nthRoot (thrRootP d m) n :=
    Nat.nthRoot_pow_le_nthRoot two_ne_zero hp.ne' n
  exact ⟨(Nat.le_self_pow two_ne_zero _).trans hq, (Nat.le_self_pow two_ne_zero _).trans ha,
    Nat.nthRoot_le_self hp n⟩

private theorem exists_bound_of_enc_length_le {α : Type*} (enc : α ↪ List Bool) (f : α → ℕ)
    (L : ℕ) : ∃ M : ℕ, ∀ a, (enc a).length ≤ L → f a ≤ M := by
  classical
  have hfin : {w : List Bool | w.length ≤ L}.Finite :=
    (Set.finite_iUnion fun k : Fin (L + 1) =>
      Set.finite_range (List.ofFn : (Fin k.val → Bool) → List Bool)).subset fun w hw =>
      Set.mem_iUnion.mpr ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, fun i => w[i.val], List.ofFn_getElem⟩
  have ha : {a : α | (enc a).length ≤ L}.Finite := hfin.preimage enc.injective.injOn
  exact ⟨ha.toFinset.sup f, fun a h => Finset.le_sup (f := f) (ha.mem_toFinset.mpr h)⟩

private theorem compiled_core_bounds (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, AccThrCircuit n 1) (hguard : accThrGuard d (thrRootQ d m) c = true) :
    let ℓ := Nat.nthRoot (thrRootP d m) c.1
    let S₀ := thrS0 d m
    let B_c := 3 * ((m + 1) ^ 2 + 4)
    let F := (2 * B_c * (ℓ + 1)) ^ S₀
    let thr := accThrCompiled d m (thrRootP d m) c
    let exp := expandAccThr ℓ c
    Nat.log 2 (exp.top.1 + exp.top.2.size) + 1 ≤ 2 * ℓ + 2 ∧
      thr.1.n = c.1 - ℓ ∧
      (∀ gs ∈ thr.1.gates, ∀ L ∈ gs, L.weights.length ≤ thr.1.n) ∧
      thr.1.gates.length ≤ 2 ^ F ∧
      thr.1.maxFanIn ≤ F ∧
      thr.1.maxWeightBits ≤ 2 ^ (Nat.nthRoot (thrRootQ d m) c.1 + 1) + (c.1 + 1) := by
  intro ℓ S₀ B_c F thr exp
  obtain ⟨_, hL_bound⟩ := (accThrGuard_eq_true_iff d (thrRootQ d m) c).mp hguard
  obtain ⟨hb_a, ha_ℓ, hℓ_n⟩ := thrRoot_chain d m c.1
  have hmin : min ℓ c.1 = ℓ := Nat.min_eq_left hℓ_n
  have hL_le : (encAccThrCircuit 1 c).length ≤ 2 ^ (ℓ + 1) :=
    hL_bound.trans (Nat.pow_le_pow_right (by decide) (by omega))
  set sym := compileSymAndFixed (d + 1) m exp.top
  have hexp_sum : exp.top.1 + exp.top.2.size < 2 ^ (2 * ℓ + 2) := by
    have hsz : c.2.size ≤ 2 ^ (ℓ + 1) := (size_le_length_encAccThrCircuit c).trans hL_le
    rw [expandAccThr_top_sum, hmin]
    have hmul : 2 ^ ℓ * c.2.size ≤ 2 ^ (2 * ℓ + 1) :=
      (Nat.mul_le_mul_left _ hsz).trans_eq (by rw [← pow_add]; congr 1; omega)
    have hpos : 1 < 2 ^ (2 * ℓ + 1) :=
      lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ']
    omega
  have hℓ'_le : Nat.log 2 (exp.top.1 + exp.top.2.size) + 1 ≤ 2 * ℓ + 2 := by
    have hpos : 0 < exp.top.1 + exp.top.2.size := by rw [expandAccThr_top_sum]; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) hpos.ne').mpr hexp_sum
    omega
  set B₀ := 3 * ((m + 1) ^ 2 + (Nat.log 2 (exp.top.1 + exp.top.2.size) + 1) + 1)
  have hB₀_le : B₀ ≤ B_c * (ℓ + 1) := by dsimp only [B₀, B_c]; nlinarith only [hℓ'_le]
  have hF_le : (2 * B₀) ^ S₀ ≤ F := Nat.pow_le_pow_left (by nlinarith only [hB₀_le]) S₀
  have hbounds := compileSymAndFixed_bounds (d + 1) hm exp.top
  dsimp only at hbounds
  have hbot_len : exp.botHalf.bot.length = sym.1.n :=
    (expandAccThr_bot_length ℓ c).trans hbounds.1.symm
  have hmask_len : ∀ g ∈ sym.1.gates, g.length = sym.1.n := fun g hg =>
    (hbounds.2.1 g hg).trans hbounds.1.symm
  have hfan : thr.1.maxFanIn ≤ F :=
    maxFanIn_substBottomLTFs_le hbot_len hmask_len fun g hg =>
      (compileSymAndFixed_fanIn_le (d + 1) hm exp.top g hg).trans hF_le
  have hgates : thr.1.gates.length ≤ 2 ^ F := by
    rw [show thr.1.gates.length = sym.1.gates.length from
      substBottomLTFs_gates_length exp.botHalf sym]
    exact hbounds.2.2.1.trans (Nat.pow_le_pow_right (by decide) hF_le)
  have hW : thr.1.maxWeightBits ≤ 2 ^ (Nat.nthRoot (thrRootQ d m) c.1 + 1) + (c.1 + 1) := by
    have hmw : c.2.maxWeightBits ≤ 2 ^ (Nat.nthRoot (thrRootQ d m) c.1 + 1) :=
      (maxWeightBits_le_length_encAccThrCircuit c).trans hL_bound
    have hsz_k : (min ℓ c.1 + 1).size ≤ c.1 + 1 := (Nat.size_le_self _).trans (by omega)
    exact maxWeightBits_substBottomLTFs_le fun L hL => by
      obtain ⟨_, ht, hw⟩ := expandAccThr_bot_bounds ℓ c L hL
      exact ⟨by omega, fun w hmw' => (hw w hmw').trans (by omega)⟩
  have hwlen : ∀ gs ∈ thr.1.gates, ∀ L ∈ gs, L.weights.length ≤ thr.1.n :=
    weights_length_substBottomLTFs_le fun L hL => (expandAccThr_bot_bounds ℓ c L hL).1
  have htn : thr.1.n = c.1 - ℓ := by
    rw [show thr.1.n = exp.botHalf.n' from substBottomLTFs_n exp.botHalf sym, expandAccThr_n', hmin]
  exact ⟨hℓ'_le, htn, hwlen, hgates, hfan, hW⟩

private theorem compiled_poly_bound (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, AccThrCircuit n 1) (hguard : accThrGuard d (thrRootQ d m) c = true) :
    let B_c := 3 * ((m + 1) ^ 2 + 4)
    let K_comp := thrKComp d m
    let thr := accThrCompiled d m (thrRootP d m) c
    let P_const := 24 + (d + 1) * (m + 2) * (2 * ((B_c + 2) * (2 * B_c) ^ K_comp + 1) + 1) +
      2 * (2 * B_c) ^ K_comp + 4
    thr.1.n + thr.1.maxFanIn + (encSymOutParam thr.2).length + thr.1.gates.length.size + 1 ≤
      P_const * (c.1 + 1) ^ K_comp := by
  intro B_c K_comp thr P_const
  set ℓ := Nat.nthRoot (thrRootP d m) c.1
  set S₀ := thrS0 d m
  set F := (2 * B_c * (ℓ + 1)) ^ S₀
  set exp := expandAccThr ℓ c
  obtain ⟨hℓ'_le, htn, _, hgates, hfan, _⟩ := compiled_core_bounds d hm c hguard
  obtain ⟨_, _, hℓ_n⟩ := thrRoot_chain d m c.1
  have hbounds := compileSymAndFixed_bounds (d + 1) hm exp.top
  dsimp only at hbounds
  set B₀ := 3 * ((m + 1) ^ 2 + (Nat.log 2 (exp.top.1 + exp.top.2.size) + 1) + 1)
  have hB₀_le : B₀ ≤ B_c * (ℓ + 1) := by dsimp only [B₀, B_c]; nlinarith only [hℓ'_le]
  have hK2 : 2 ≤ K_comp := two_le_thrKComp d m
  have h1_nK : 1 ≤ (c.1 + 1) ^ K_comp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hn1_K : c.1 + 1 ≤ (c.1 + 1) ^ K_comp := Nat.le_self_pow (by omega) _
  have hF_s0 : F ≤ (2 * B_c) ^ K_comp * (c.1 + 1) ^ S₀ :=
    (Nat.mul_pow (2 * B_c) (ℓ + 1) S₀).le.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by dsimp only [B_c]; omega) (Nat.le_succ S₀))
      (Nat.pow_le_pow_left (by omega) S₀))
  have hF_nK : F ≤ (2 * B_c) ^ K_comp * (c.1 + 1) ^ K_comp :=
    hF_s0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ S₀)))
  have hsize_pow2 : ∀ u v : ℕ, u ≤ 2 ^ v → u.size ≤ v + 1 := fun u v huv =>
    Nat.size_le.mpr (huv.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self v)))
  have hthr2 : thr.2 = (compileSymAndFixed (d + 1) m exp.top).2 := substBottomLTFs_snd _ _
  have hgates_sz : thr.1.gates.length.size ≤ ((2 * B_c) ^ K_comp + 1) * (c.1 + 1) ^ K_comp := by
    have h1 : thr.1.gates.length.size ≤ F + 1 := hsize_pow2 _ _ hgates
    nlinarith only [h1, hF_nK, h1_nK]
  have hth_sz : thr.2.thresh.size ≤ 9 * (c.1 + 1) ^ K_comp := by
    have h1 : thr.2.thresh.size ≤ 2 * (Nat.log 2 (exp.top.1 + exp.top.2.size) + 1) + 2 + 1 :=
      hthr2.symm ▸ hsize_pow2 _ _ hbounds.2.2.2.1.le
    nlinarith only [h1, hℓ'_le, hℓ_n, hn1_K, h1_nK]
  have hmods_sz : ∀ M₀ ∈ thr.2.mods,
      M₀.size ≤ ((B_c + 2) * (2 * B_c) ^ K_comp + 1) * (c.1 + 1) ^ K_comp := fun M₀ hM₀ => by
    have h1 : M₀.size ≤ (B₀ + 2) * (2 * B₀) ^ S₀ + 1 :=
      hsize_pow2 _ _ (hbounds.2.2.2.2.2 M₀ (hthr2 ▸ hM₀))
    have hB2 : B₀ + 2 ≤ (B_c + 2) * (c.1 + 1) := by nlinarith only [hB₀_le, hℓ_n]
    have hmul : (B₀ + 2) * (2 * B₀) ^ S₀ ≤ (B_c + 2) * (2 * B_c) ^ K_comp * (c.1 + 1) ^ K_comp :=
      (Nat.mul_le_mul hB2
        ((Nat.pow_le_pow_left (by nlinarith only [hB₀_le]) S₀).trans hF_s0)).trans_eq
          (by change _ = (B_c + 2) * (2 * B_c) ^ K_comp * (c.1 + 1) ^ (S₀ + 1); rw [pow_succ]; ring)
    nlinarith only [h1, hmul, h1_nK]
  have hout_len : (encSymOutParam thr.2).length ≤
      (19 + (d + 1) * (m + 2) * (2 * ((B_c + 2) * (2 * B_c) ^ K_comp + 1) + 1)) *
        (c.1 + 1) ^ K_comp := by
    have h1 := length_encSymOutParam_le thr.2 hmods_sz
    have hinner : 2 * (((B_c + 2) * (2 * B_c) ^ K_comp + 1) * (c.1 + 1) ^ K_comp) + 1 ≤
        (2 * ((B_c + 2) * (2 * B_c) ^ K_comp + 1) + 1) * (c.1 + 1) ^ K_comp := by
      nlinarith only [h1_nK]
    have h2 : thr.2.mods.length *
        (2 * (((B_c + 2) * (2 * B_c) ^ K_comp + 1) * (c.1 + 1) ^ K_comp) + 1) ≤
        (d + 1) * (m + 2) * (2 * ((B_c + 2) * (2 * B_c) ^ K_comp + 1) + 1) * (c.1 + 1) ^ K_comp :=
      (Nat.mul_le_mul (hthr2.symm ▸ hbounds.2.2.2.2.1) hinner).trans_eq (by ring)
    nlinarith only [h1, hth_sz, h2, h1_nK]
  have htn_K : thr.1.n ≤ (c.1 + 1) ^ K_comp :=
    (htn.le.trans (Nat.sub_le _ _)).trans ((Nat.le_succ _).trans hn1_K)
  have hfan_K : thr.1.maxFanIn ≤ (2 * B_c) ^ K_comp * (c.1 + 1) ^ K_comp := hfan.trans hF_nK
  dsimp only [P_const]
  nlinarith only [htn_K, hfan_K, hout_len, hgates_sz, h1_nK]

private theorem regime_of_large_n (d m : ℕ) :
    let S₀ := thrS0 d m
    let B_c := 3 * ((m + 1) ^ 2 + 4)
    ∃ N_reg : ℕ, ∀ (n M K : ℕ), N_reg ≤ n →
      let ℓ := Nat.nthRoot (thrRootP d m) n
      let F := (2 * B_c * (ℓ + 1)) ^ S₀
      M ≤ 2 ^ F → K ≤ F →
      (4 * M * (max 1 (M * K)) ^ K) ^ 9 ≤ 2 ^ ((n - ℓ + 1) / 2) := by
  intro S₀ B_c
  let C_reg := 45 * (2 * B_c) ^ (2 * S₀)
  let p_root := thrRootP d m
  let C₁ := 4 * C_reg * 2 ^ (2 * S₀) + 4
  refine ⟨C₁ ^ p_root, ?_⟩
  intro n M K hn ℓ F hM hK
  have hp_pos : 0 < p_root := lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)
  have hC1_le : C₁ ≤ ℓ := (Nat.le_nthRoot_iff hp_pos.ne').mpr hn
  have hℓ_pow : ℓ ^ p_root ≤ n := Nat.pow_nthRoot_le (Or.inl hp_pos.ne')
  have hF1 : 1 ≤ F := Nat.one_le_pow _ _ (by positivity)
  have hMK : max 1 (M * K) ≤ 2 ^ (2 * F) :=
    max_le Nat.one_le_two_pow
      ((Nat.mul_le_mul hM (hK.trans Nat.lt_two_pow_self.le)).trans_eq (by rw [← pow_add, two_mul]))
  have hpow9 : (4 * M * (max 1 (M * K)) ^ K) ^ 9 ≤ 2 ^ (45 * F ^ 2) := by
    have h1 : (max 1 (M * K)) ^ K ≤ 2 ^ (2 * F ^ 2) :=
      ((Nat.pow_le_pow_left hMK K).trans (Nat.pow_le_pow_right Nat.one_le_two_pow hK)).trans_eq
        (by rw [← pow_mul, mul_assoc, sq])
    have h2 : 4 * M * (max 1 (M * K)) ^ K ≤ 2 ^ (5 * F ^ 2) := by
      have h3 : 4 * M * (max 1 (M * K)) ^ K ≤ 2 ^ (2 + F + 2 * F ^ 2) :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hM) h1).trans_eq (by
          change 2 ^ 2 * 2 ^ F * 2 ^ (2 * F ^ 2) = _
          rw [← pow_add, ← pow_add])
      have hFF : F ≤ F ^ 2 := Nat.le_self_pow two_ne_zero F
      exact h3.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hF1, hFF]))
    exact (Nat.pow_le_pow_left h2 9).trans_eq
      (by rw [← pow_mul, show 5 * F ^ 2 * 9 = 45 * F ^ 2 by ring])
  have h45 : 45 * F ^ 2 = C_reg * (ℓ + 1) ^ (2 * S₀) := by
    dsimp only [F, C_reg]
    rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul, mul_comm S₀ 2, Nat.mul_assoc]
  have h4A : 4 * (C_reg * (ℓ + 1) ^ (2 * S₀)) ≤ n := by
    have hℓ1 : ℓ + 1 ≤ 2 * ℓ := by dsimp only [C₁] at hC1_le; omega
    have h1 : 4 * (C_reg * (ℓ + 1) ^ (2 * S₀)) ≤ (4 * C_reg * 2 ^ (2 * S₀)) * ℓ ^ (2 * S₀) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓ1 _))).trans_eq
        (by rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.mul_assoc, mul_right_comm 4 C_reg])
    have h2 : 4 * C_reg * 2 ^ (2 * S₀) ≤ ℓ ^ (2 * S₀ + 4) :=
      ((by dsimp only [C₁]; omega : 4 * C_reg * 2 ^ (2 * S₀) ≤ C₁).trans hC1_le).trans
        (Nat.le_self_pow (by omega) ℓ)
    have h3 : ℓ ^ (2 * S₀ + 4) * ℓ ^ (2 * S₀) = ℓ ^ p_root := by
      rw [← pow_add]
      congr 1
      dsimp only [p_root, S₀]
      unfold thrRootP thrKComp
      omega
    exact h1.trans ((Nat.mul_le_mul_right _ h2).trans (h3.le.trans hℓ_pow))
  have h2ℓ : 2 * ℓ ≤ n := by
    have hℓ4 : 4 ≤ ℓ := (by dsimp only [C₁]; omega : 4 ≤ C₁).trans hC1_le
    exact ((by nlinarith only [hℓ4] : 2 * ℓ ≤ ℓ ^ 2).trans
      (Nat.pow_le_pow_right (by omega) (thrRootP_gt_one d m))).trans hℓ_pow
  exact hpow9.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem pre_stage_exp_bound (K_comp dg dr C_exp C_comp d_pre c_expLen : ℕ)
    (hK2 : 2 ≤ K_comp) :
    ∃ E_pre : ℕ, ∀ (ℓ L s top_len : ℕ),
      L ≤ 2 ^ (ℓ + 1) → s ≤ L →
      let T_exp := L + (L + 1) ^ dr + (L + 2 ^ ℓ + ℓ + 1) ^ C_exp
      top_len ≤ c_expLen * (T_exp + 1) →
      let T_comp := (top_len + 1) ^ C_comp *
        2 ^ (C_comp * (Nat.log 2 (2 ^ ℓ * s + 1) + 2) ^ K_comp)
      (L + 1) ^ dg + (T_exp + T_comp + 1) ^ d_pre ≤ 2 ^ (E_pre * (ℓ + 1) ^ K_comp) := by
  let E₁ := 2 * (dr + C_exp + 2)
  let E_top := c_expLen.size + E₁ + 1
  let E₂ := C_comp * E_top + C_comp * 4 ^ K_comp + E₁ + 1
  let E_pre := 2 * dg + d_pre * E₂ + 1
  refine ⟨E_pre, ?_⟩
  intro ℓ L s top_len hL hs T_exp htop T_comp
  have hmono : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide)
  have hadd2 : ∀ {a b e : ℕ}, a ≤ 2 ^ e → b ≤ 2 ^ e → a + b ≤ 2 ^ (e + 1) :=
    fun ha hb => (Nat.add_le_add ha hb).trans_eq (by rw [← two_mul, ← pow_succ'])
  have hpow2 : ∀ {x k e : ℕ}, x ≤ 2 ^ e → x ^ k ≤ 2 ^ (k * e) :=
    fun hx => (Nat.pow_le_pow_left hx _).trans_eq (by rw [← pow_mul, mul_comm])
  have hL2 : L + 2 ^ ℓ + ℓ + 1 ≤ 2 ^ (ℓ + 2) := by
    have h1 : 2 ^ ℓ + (ℓ + 1) ≤ 2 ^ (ℓ + 1) := hadd2 le_rfl Nat.lt_two_pow_self
    simpa only [Nat.add_assoc] using hadd2 hL h1
  have hL1 : L + 1 ≤ 2 ^ (ℓ + 2) := hadd2 hL Nat.one_le_two_pow
  have hℓ2 : ℓ + 2 ≤ 2 * (ℓ + 1) := by omega
  have hT_exp1 : T_exp + 1 ≤ 2 ^ (E₁ * (ℓ + 1)) := by
    let A := 2 * (dr + C_exp + 1) * (ℓ + 1)
    have h1 : L ≤ 2 ^ A := hL.trans (hmono (by dsimp only [A]; nlinarith))
    have h2 : (L + 1) ^ dr ≤ 2 ^ A := (hpow2 hL1).trans (hmono (by dsimp only [A]; nlinarith))
    have h3 : (L + 2 ^ ℓ + ℓ + 1) ^ C_exp ≤ 2 ^ A :=
      (hpow2 hL2).trans (hmono (by dsimp only [A]; nlinarith))
    have hsum : T_exp + 1 ≤ 2 ^ (A + 2) := by
      have h4 := hadd2 (hadd2 h1 h2) (hadd2 h3 Nat.one_le_two_pow)
      dsimp only [T_exp]
      omega
    exact hsum.trans (hmono (by dsimp only [A, E₁]; nlinarith))
  have htop1 : top_len + 1 ≤ 2 ^ (E_top * (ℓ + 1)) := by
    have h1 : top_len ≤ 2 ^ (c_expLen.size + E₁ * (ℓ + 1)) :=
      (htop.trans (Nat.mul_le_mul (Nat.lt_size_self c_expLen).le hT_exp1)).trans_eq
        (pow_add 2 _ _).symm
    exact (hadd2 h1 Nat.one_le_two_pow).trans (hmono (by dsimp only [E_top]; nlinarith))
  have hℓK : ℓ + 1 ≤ (ℓ + 1) ^ K_comp := Nat.le_self_pow (by omega) _
  have h1K : 1 ≤ (ℓ + 1) ^ K_comp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlog : Nat.log 2 (2 ^ ℓ * s + 1) + 2 ≤ 4 * (ℓ + 1) := by
    have hmul : 2 ^ ℓ * s ≤ 2 ^ (2 * ℓ + 1) :=
      (Nat.mul_le_mul_left _ (hs.trans hL)).trans_eq
        (by rw [← pow_add, show ℓ + (ℓ + 1) = 2 * ℓ + 1 by omega])
    have hlt : 2 ^ ℓ * s + 1 < 2 ^ (2 * ℓ + 2) :=
      (Nat.add_lt_add_of_le_of_lt hmul
        (Nat.one_lt_two_pow (n := 2 * ℓ + 1) (Nat.succ_ne_zero _))).trans_eq
        (by rw [← two_mul, ← pow_succ'])
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : 2 ^ ℓ * s + 1 ≠ 0)).mpr hlt
    omega
  have hT_comp : T_comp ≤ 2 ^ ((C_comp * E_top + C_comp * 4 ^ K_comp) * (ℓ + 1) ^ K_comp) := by
    have h1 : (top_len + 1) ^ C_comp ≤ 2 ^ (C_comp * E_top * (ℓ + 1) ^ K_comp) :=
      (hpow2 htop1).trans (hmono (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hℓK))
    have h2 : C_comp * (Nat.log 2 (2 ^ ℓ * s + 1) + 2) ^ K_comp ≤
        C_comp * 4 ^ K_comp * (ℓ + 1) ^ K_comp := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hlog K_comp).trans_eq (Nat.mul_pow _ _ _))
    exact (Nat.mul_le_mul h1 (hmono h2)).trans_eq (by rw [← pow_add, ← Nat.add_mul])
  have hsum : T_exp + T_comp + 1 ≤ 2 ^ (E₂ * (ℓ + 1) ^ K_comp) := by
    have hA := hT_exp1.trans (hmono (Nat.mul_le_mul
      (by omega : E₁ ≤ C_comp * E_top + C_comp * 4 ^ K_comp + E₁) hℓK))
    have hB := hT_comp.trans (hmono (Nat.mul_le_mul_right _ (Nat.le_add_right _ E₁)))
    have hC := hadd2 hA hB
    exact (by omega : T_exp + T_comp + 1 ≤ (T_exp + 1) + T_comp).trans
      (hC.trans (hmono (by dsimp only [E₂]; nlinarith only [h1K])))
  have hpre : (T_exp + T_comp + 1) ^ d_pre ≤ 2 ^ ((2 * dg + d_pre * E₂) * (ℓ + 1) ^ K_comp) :=
    (hpow2 hsum).trans (hmono (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  have hdg : (L + 1) ^ dg ≤ 2 ^ ((2 * dg + d_pre * E₂) * (ℓ + 1) ^ K_comp) :=
    (hpow2 (hL1.trans (hmono hℓ2))).trans (hmono (by
      rw [← Nat.mul_assoc, mul_comm dg 2]
      exact Nat.mul_le_mul (Nat.le_add_right _ _) hℓK))
  exact (hadd2 hdg hpre).trans (hmono (by dsimp only [E_pre]; nlinarith only [h1K]))

private theorem two_pow_sub_half_nthRoot_le_real {p_root : ℕ} (hp : 0 < p_root) (n : ℕ) :
    ((2 ^ (n - Nat.nthRoot p_root n / 2) : ℕ) : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹)) := by
  set ℓ := Nat.nthRoot p_root n
  have hℓ_n : ℓ / 2 ≤ n := (Nat.div_le_self ℓ 2).trans (Nat.nthRoot_le_self hp n)
  have hlt := Real.rpow_lt_natCast_nthRoot_add_one p_root n hp.ne'
  have hdiv : (ℓ : ℝ) ≤ 2 * ((ℓ / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : ℓ ≤ 2 * (ℓ / 2) + 1)
  have hexp : ((n - ℓ / 2 : ℕ) : ℝ) ≤
      (n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) ^ ((p_root : ℝ)⁻¹) + 1 := by
    rw [Nat.cast_sub hℓ_n]
    linarith
  real_log [hexp]

private theorem pre_exp_eventually_le_two_pow_sub (d m E_pre : ℕ) :
    ∃ N_pre : ℕ, ∀ n : ℕ, N_pre ≤ n →
      let ℓ := Nat.nthRoot (thrRootP d m) n
      2 ^ (E_pre * (ℓ + 1) ^ thrKComp d m) ≤ 2 ^ (n - ℓ / 2) := by
  let K_comp := thrKComp d m
  let p_root := thrRootP d m
  let C₁ := E_pre * 2 ^ K_comp + 4
  refine ⟨C₁ ^ p_root, ?_⟩
  intro n hn ℓ
  have hp_pos : 0 < p_root := lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)
  have hK2 : 2 ≤ K_comp := two_le_thrKComp d m
  have hC1_le : C₁ ≤ ℓ := (Nat.le_nthRoot_iff hp_pos.ne').mpr hn
  have hℓ_pow : ℓ ^ p_root ≤ n := Nat.pow_nthRoot_le (Or.inl hp_pos.ne')
  have hℓ1 : ℓ + 1 ≤ 2 * ℓ := by dsimp only [C₁] at hC1_le; omega
  have h1 : E_pre * (ℓ + 1) ^ K_comp ≤ (E_pre * 2 ^ K_comp) * ℓ ^ K_comp :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓ1 _)).trans_eq (by rw [Nat.mul_pow]; ring)
  have h2 : ℓ ≤ ℓ ^ K_comp := Nat.le_self_pow (by omega) ℓ
  have h3 : (1 + E_pre * 2 ^ K_comp) * ℓ ^ K_comp ≤ ℓ ^ p_root :=
    ((Nat.mul_le_mul_right _
      (by dsimp only [C₁] at hC1_le; omega : 1 + E_pre * 2 ^ K_comp ≤ ℓ)).trans_eq
      (pow_succ' ℓ K_comp).symm).trans
      (Nat.pow_le_pow_right (by dsimp only [C₁] at hC1_le; omega)
        (by dsimp only [p_root, K_comp]; unfold thrRootP; omega))
  have hexp_le : E_pre * (ℓ + 1) ^ thrKComp d m + ℓ ≤ n := by
    dsimp only [K_comp] at h1 h2 h3
    nlinarith only [h1, h2, h3, hℓ_pow]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem sat_stage_eventually_le (d : ℕ) {m : ℕ} (hm : 0 < m) (C_sat : ℕ) :
    ∃ N_sat : ℕ, ∀ c : Σ n, AccThrCircuit n 1,
      accThrGuard d (thrRootQ d m) c = true → N_sat ≤ c.1 →
      let thr := accThrCompiled d m (thrRootP d m) c
      symAndThrEvalTime C_sat thr.1 +
        (2 ^ thr.1.n + 1) * ((encSymOutParam thr.2).length + thr.1.gates.length.size + 1) ^ C_sat ≤
        2 ^ (c.1 - Nat.nthRoot (thrRootP d m) c.1 / 2) := by
  let K_comp := thrKComp d m
  let p_root := thrRootP d m
  let q_root := thrRootQ d m
  let B_c := 3 * ((m + 1) ^ 2 + 4)
  let P_const := 24 + (d + 1) * (m + 2) * (2 * ((B_c + 2) * (2 * B_c) ^ K_comp + 1) + 1) +
    2 * (2 * B_c) ^ K_comp + 4
  let C_fac := 94 * 11 ^ C_sat * (P_const + 3) ^ (C_sat + 1)
  obtain ⟨N_reg, hN_reg⟩ := regime_of_large_n d m
  have hp_pos : 0 < p_root := lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)
  have hr_pos : 0 < 2 * p_root := by omega
  have hr_lt : 2 * p_root < q_root := by
    dsimp only [p_root, q_root, thrRootQ]
    omega
  obtain ⟨N_ev, hN_ev⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_pow_mul_two_pow_nthRoot_le hr_pos hr_lt
      C_fac (K_comp * (C_sat + 1)) (C_sat + 1))
  refine ⟨max N_reg (max N_ev (2 ^ (2 * p_root))), ?_⟩
  intro c hguard hn thr
  obtain ⟨_, htn, hwlen, hgates, hfan, hW⟩ := compiled_core_bounds d hm c hguard
  have hP := compiled_poly_bound d hm c hguard
  obtain ⟨_, _, hℓ_n⟩ := thrRoot_chain d m c.1
  set ℓ := Nat.nthRoot p_root c.1
  set a := Nat.nthRoot (2 * p_root) c.1
  set b := Nat.nthRoot q_root c.1
  have hreg : (4 * thr.1.gates.length *
      (max 1 (thr.1.gates.length * thr.1.maxFanIn)) ^ thr.1.maxFanIn) ^ 9 ≤
      2 ^ ((thr.1.n + 1) / 2) := by
    rw [htn]
    exact hN_reg c.1 thr.1.gates.length thr.1.maxFanIn ((le_max_left _ _).trans hn) hgates hfan
  have htime := symAndThrEvalTime_le_of_regime C_sat hreg hwlen
  set Q := thr.1.n + thr.1.maxFanIn + thr.1.maxWeightBits +
    (encSymOutParam thr.2).length + thr.1.gates.length.size + 1
  have hcomb : symAndThrEvalTime C_sat thr.1 +
      (2 ^ thr.1.n + 1) * ((encSymOutParam thr.2).length + thr.1.gates.length.size + 1) ^ C_sat ≤
      47 * 11 ^ C_sat * ((2 ^ thr.1.n + 1) * Q ^ (C_sat + 1)) := by
    have h1 := Nat.pow_le_pow_left
      (by dsimp only [Q]; omega : thr.1.n + thr.1.maxFanIn + thr.1.maxWeightBits + 1 ≤ Q)
      (C_sat + 1)
    have h2 : ((encSymOutParam thr.2).length + thr.1.gates.length.size + 1) ^ C_sat ≤
        Q ^ (C_sat + 1) :=
      (Nat.pow_le_pow_left
        (by dsimp only [Q]; omega :
          (encSymOutParam thr.2).length + thr.1.gates.length.size + 1 ≤ Q) C_sat).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _ : 1 ≤ Q) (Nat.le_succ _))
    have h3 := (Nat.mul_le_mul_left (2 ^ thr.1.n + 1) h2).trans
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow C_sat 11 (by decide)))
    have h4 := htime.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))
    nlinarith only [h3, h4]
  have hQ_le : Q ≤ (P_const + 3) * (c.1 + 1) ^ K_comp * 2 ^ b := by
    have hK2 := two_le_thrKComp d m
    have h1n : 1 ≤ (c.1 + 1) ^ K_comp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hn1 : c.1 + 1 ≤ (c.1 + 1) ^ K_comp := Nat.le_self_pow (by omega) _
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hW' : thr.1.maxWeightBits ≤ 2 * 2 ^ b + (c.1 + 1) := by
      simpa only [pow_succ'] using hW
    have hP' : thr.1.n + thr.1.maxFanIn + (encSymOutParam thr.2).length +
        thr.1.gates.length.size + 1 ≤ P_const * (c.1 + 1) ^ K_comp := hP
    dsimp only [Q]
    nlinarith only [hP', hW', h1n, hn1, h2b]
  have hQpow : Q ^ (C_sat + 1) ≤
      (P_const + 3) ^ (C_sat + 1) * (c.1 + 1) ^ (K_comp * (C_sat + 1)) * 2 ^ ((C_sat + 1) * b) :=
    (Nat.pow_le_pow_left hQ_le _).trans_eq
      (by rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul, mul_comm b])
  have h2n1 : 2 ^ thr.1.n + 1 ≤ 2 * 2 ^ (c.1 - ℓ) := by
    rw [htn]
    have := Nat.one_le_two_pow (n := c.1 - ℓ)
    omega
  have hev_c : C_fac * (c.1 + 1) ^ (K_comp * (C_sat + 1)) * 2 ^ ((C_sat + 1) * b) ≤ 2 ^ a :=
    hN_ev c.1 (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have ha_le : a ≤ ℓ / 2 := by
    have ha2 : 2 ≤ a :=
      (Nat.le_nthRoot_iff hr_pos.ne').mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    have hsq : a ^ 2 ≤ ℓ := Nat.nthRoot_pow_le_nthRoot two_ne_zero hp_pos.ne' c.1
    have : 2 * a ≤ a ^ 2 := by nlinarith only [ha2]
    omega
  calc symAndThrEvalTime C_sat thr.1 +
        (2 ^ thr.1.n + 1) * ((encSymOutParam thr.2).length + thr.1.gates.length.size + 1) ^ C_sat
      ≤ 47 * 11 ^ C_sat * ((2 * 2 ^ (c.1 - ℓ)) *
          ((P_const + 3) ^ (C_sat + 1) * (c.1 + 1) ^ (K_comp * (C_sat + 1)) *
            2 ^ ((C_sat + 1) * b))) :=
        hcomb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2n1 hQpow))
    _ = 2 ^ (c.1 - ℓ) * (C_fac * (c.1 + 1) ^ (K_comp * (C_sat + 1)) *
          2 ^ ((C_sat + 1) * b)) := by dsimp only [C_fac]; ring
    _ ≤ 2 ^ (c.1 - ℓ) * 2 ^ a := Nat.mul_le_mul_left _ hev_c
    _ = 2 ^ (c.1 - ℓ + a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (c.1 - ℓ / 2) := Nat.pow_le_pow_right (by decide) (by omega)

/-! ### 3. Main theorem (`exists_accThrSAT_decider`) -/

private theorem computableInO_accThrDecider (d : ℕ) {m : ℕ} (hm : 0 < m) :
    let p_root := thrRootP d m
    let q_root := thrRootQ d m
    ∃ (T : (Σ n, AccThrCircuit n 1) → ℕ) (M : ℕ),
      ComputableInOWithOutput (accThrDecider d m p_root q_root) (encAccThrCircuit 1) encBool T T ∧
      ∀ c, accThrGuard d q_root c = true →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - (1 / 2 : ℝ) * (c.1 : ℝ) ^ ((p_root : ℝ)⁻¹)) + M := by
  let p_root := thrRootP d m
  let q_root := thrRootQ d m
  obtain ⟨dg, _, hguardDeg⟩ := (polyTime_accThrGuard d q_root).exists_degree
  obtain ⟨dr, C_exp, C_comp, d_pre, c_expLen, _, hstage3, hexpLen_top⟩ :=
    computableInO_accThrCompiled d m p_root
  let T_exp : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    (encAccThrCircuit 1 c).length + ((encAccThrCircuit 1 c).length + 1) ^ dr +
      ((encAccThrCircuit 1 c).length + 2 ^ min (Nat.nthRoot p_root c.1) c.1 +
        Nat.nthRoot p_root c.1 + 1) ^ C_exp
  let T_comp : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    let exp := expandAccThr (Nat.nthRoot p_root c.1) c
    ((Unbounded.encExtCircuit 1 exp.top).length + 1) ^ C_comp *
      2 ^ (C_comp * (Nat.log 2 (exp.top.1 + exp.top.2.size) + 2) ^ thrKComp d m)
  obtain ⟨C_sat, _, hsat⟩ := computableInO_symAndThrSAT
  let T_sat : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    let thr := accThrCompiled d m p_root c
    symAndThrEvalTime C_sat thr.1 +
      (2 ^ thr.1.n + 1) * ((encSymOutParam thr.2).length + thr.1.gates.length.size + 1) ^ C_sat
  let T : (Σ n, AccThrCircuit n 1) → ℕ := fun c =>
    ((encAccThrCircuit 1 c).length + 1) ^ dg +
      if accThrGuard d q_root c then (T_exp c + T_comp c + 1) ^ d_pre + T_sat c
      else (encAccThrCircuit 1 c).length
  have hT_machine : ComputableInOWithOutput (accThrDecider d m p_root q_root)
      (encAccThrCircuit 1) encBool T T :=
    (hguardDeg.inO.ite ((hsat.comp hstage3).of_enc_eq fun _ => rfl)
      (ComputableInOWithOutput.const false)).of_enc_eq fun _ => rfl
  obtain ⟨E_pre, hpre_exp⟩ :=
    pre_stage_exp_bound (thrKComp d m) dg dr C_exp C_comp d_pre c_expLen (two_le_thrKComp d m)
  obtain ⟨N_pre, hN_pre⟩ := pre_exp_eventually_le_two_pow_sub d m E_pre
  obtain ⟨N_sat, hN_sat⟩ := sat_stage_eventually_le d hm C_sat
  let N_all := max N_pre N_sat
  obtain ⟨M_small, hM_small⟩ :=
    exists_bound_of_enc_length_le (encAccThrCircuit 1) T (2 ^ (N_all + 1))
  refine ⟨T, max 4 M_small, hT_machine, fun c hguard => ?_⟩
  obtain ⟨_, hL_bound⟩ := (accThrGuard_eq_true_iff d q_root c).mp hguard
  obtain ⟨hb_a, ha_ℓ, hℓ_n⟩ := thrRoot_chain d m c.1
  by_cases hlt : c.1 < N_all
  · have hL_small : (encAccThrCircuit 1 c).length ≤ 2 ^ (N_all + 1) :=
      hL_bound.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [q_root]; omega))
    have hsR : (T c : ℝ) ≤ (max 4 M_small : ℕ) := by
      exact_mod_cast (hM_small c hL_small).trans (le_max_right 4 M_small)
    have hpos : (0 : ℝ) ≤ (max 4 M_small : ℕ) *
        (2 : ℝ) ^ ((c.1 : ℝ) - (1 / 2 : ℝ) * (c.1 : ℝ) ^ ((p_root : ℝ)⁻¹)) := by positivity
    linarith
  · push Not at hlt
    have hmin : min (Nat.nthRoot p_root c.1) c.1 = Nat.nthRoot p_root c.1 := Nat.min_eq_left hℓ_n
    have hL_le : (encAccThrCircuit 1 c).length ≤ 2 ^ (Nat.nthRoot p_root c.1 + 1) :=
      hL_bound.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [p_root, q_root]; omega))
    have hsum_top : (expandAccThr (Nat.nthRoot p_root c.1) c).top.1 +
        (expandAccThr (Nat.nthRoot p_root c.1) c).top.2.size =
        2 ^ Nat.nthRoot p_root c.1 * c.2.size + 1 := by
      rw [expandAccThr_top_sum, hmin]
    have hpre_c : ((encAccThrCircuit 1 c).length + 1) ^ dg + (T_exp c + T_comp c + 1) ^ d_pre ≤
        2 ^ (c.1 - Nat.nthRoot p_root c.1 / 2) := by
      have h1 := hpre_exp (Nat.nthRoot p_root c.1) (encAccThrCircuit 1 c).length c.2.size
        (Unbounded.encExtCircuit 1 (expandAccThr (Nat.nthRoot p_root c.1) c).top).length
        hL_le (size_le_length_encAccThrCircuit c) (by simpa only [T_exp, hmin] using hexpLen_top c)
      dsimp only [T_exp, T_comp]
      rw [hmin, hsum_top]
      exact h1.trans (hN_pre c.1 ((le_max_left _ _).trans hlt))
    have hsat_c : T_sat c ≤ 2 ^ (c.1 - Nat.nthRoot p_root c.1 / 2) :=
      hN_sat c hguard ((le_max_right _ _).trans hlt)
    have hnat : T c ≤ 2 * 2 ^ (c.1 - Nat.nthRoot p_root c.1 / 2) := by
      simp only [T, q_root, hguard, ↓reduceIte]
      omega
    have hreal := two_pow_sub_half_nthRoot_le_real
      (lt_trans Nat.zero_lt_one (thrRootP_gt_one d m)) c.1
    have h1 : (T c : ℝ) ≤ 2 * ((2 ^ (c.1 - Nat.nthRoot p_root c.1 / 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hM4 : (4 : ℝ) ≤ (max 4 M_small : ℕ) := by exact_mod_cast le_max_left 4 M_small
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((c.1 : ℝ) - (1 / 2 : ℝ) * (c.1 : ℝ) ^ ((p_root : ℝ)⁻¹)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    nlinarith only [h1, hreal, hM4, h2pos, Nat.cast_nonneg (α := ℝ) (max 4 M_small)]

private theorem exists_accThrSAT_decider_pos {m : ℕ} (hm : 0 < m) (d : ℕ) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : (Σ n, AccThrCircuit n 1) → Bool)
        (T S : (Σ n, AccThrCircuit n 1) → ℕ),
        ComputableInOWithOutput decideSAT (encAccThrCircuit 1) encBool T S ∧
        (∀ c, c.2.topDepth ≤ d →
          ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (decideSAT c = true ↔ ∃ x : BitString c.1, c.2.eval m x 0 = true)) ∧
        ∃ M : ℕ, ∀ c, c.2.topDepth ≤ d →
          ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  have hp_gt1 : 1 < thrRootP d m := thrRootP_gt_one d m
  have hp_pos : (0 : ℝ) < thrRootP d m := by exact_mod_cast (by omega : 0 < thrRootP d m)
  have hq_nat : 0 < thrRootQ d m := by unfold thrRootQ; omega
  have hq_pos : (0 : ℝ) < thrRootQ d m := by exact_mod_cast hq_nat
  have hp_lt_q : (thrRootP d m : ℝ) < thrRootQ d m := by
    exact_mod_cast (by unfold thrRootQ; omega : thrRootP d m < thrRootQ d m)
  obtain ⟨T, M, hcomp, hT_guard⟩ := computableInO_accThrDecider d hm
  refine ⟨(thrRootQ d m : ℝ)⁻¹, (thrRootP d m : ℝ)⁻¹, 1 / 2,
    inv_pos.mpr hq_pos, inv_strictAnti₀ hp_pos hp_lt_q,
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_gt1), by norm_num,
    accThrDecider d m (thrRootP d m) (thrRootQ d m), T, T, hcomp,
    fun c hd hsize => ?_, M,
    fun c hd hsize => hT_guard c (accThrGuard_of_rpow hq_nat.ne' c hd hsize)⟩
  have hguard := accThrGuard_of_rpow hq_nat.ne' c hd hsize
  simp only [accThrDecider, hguard, ↓reduceIte]
  exact symAndThrSAT_accThrCompiled_iff d hm (thrRootP d m) c hd

private theorem exists_poly_le_two_pow_sub {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ : δ < 1)
    (c₀ : ℝ) (dp : ℕ) :
    ∃ M : ℕ, ∀ n L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) →
      (((L + 1) ^ dp : ℕ) : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M := by
  let B : ℝ := max 1 ((dp : ℝ) + c₀)
  let N₀ : ℕ := max 1 ⌈B ^ ((1 - δ)⁻¹)⌉₊
  let M : ℕ := max (2 ^ dp) ⌈((2 : ℝ) ^ ((N₀ : ℝ) ^ ε) + 1) ^ dp⌉₊
  refine ⟨M, fun n L hL => ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  by_cases hlt : n < N₀
  · have hpow : (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ (2 : ℝ) ^ ((N₀ : ℝ) ^ ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hlt.le) hε.le)
    have h1 : (((L + 1) ^ dp : ℕ) : ℝ) ≤ ((2 : ℝ) ^ ((N₀ : ℝ) ^ ε) + 1) ^ dp := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) dp
    have hM : ((2 : ℝ) ^ ((N₀ : ℝ) ^ ε) + 1) ^ dp ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    nlinarith only [h1, hM, h2pos, Nat.cast_nonneg (α := ℝ) M]
  · push Not at hlt
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left 1 _ : 1 ≤ N₀).trans hlt
    have h1δ : (0 : ℝ) < 1 - δ := by linarith
    have hB1 : (1 : ℝ) ≤ B := le_max_left 1 _
    have hB_le : (dp : ℝ) + c₀ ≤ (n : ℝ) ^ (1 - δ) := by
      have hN : B ^ ((1 - δ)⁻¹) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hlt))
      calc (dp : ℝ) + c₀ ≤ B := le_max_right 1 _
        _ = (B ^ ((1 - δ)⁻¹)) ^ (1 - δ) := by
            rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ h1δ.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ (1 - δ) := Real.rpow_le_rpow (by positivity) hN h1δ.le
    have hε_le : (n : ℝ) ^ ε ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le hn1 hεδ.le
    have hexp : (dp : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) - c₀ * (n : ℝ) ^ δ := by
      have hmul : ((dp : ℝ) + c₀) * (n : ℝ) ^ δ ≤ (n : ℝ) := by
        calc ((dp : ℝ) + c₀) * (n : ℝ) ^ δ ≤ (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_right hB_le (by positivity)
          _ = (n : ℝ) := by rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
      nlinarith only [hε_le, hmul, Nat.cast_nonneg (α := ℝ) dp]
    have hL1 : (L : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hpow : (((L + 1) ^ dp : ℕ) : ℝ) ≤
        (2 ^ dp : ℕ) * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) := by
      calc (((L + 1) ^ dp : ℕ) : ℝ) = ((L : ℝ) + 1) ^ dp := by push_cast; rfl
        _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) ^ ε)) ^ dp := pow_le_pow_left₀ (by positivity) hL1 dp
        _ = (2 ^ dp : ℕ) * (2 : ℝ) ^ ((dp : ℝ) * (n : ℝ) ^ ε) := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
              mul_comm ((n : ℝ) ^ ε)]
            push_cast
            rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
    have hM : ((2 ^ dp : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    nlinarith only [hpow, hM, h2pos, Nat.cast_nonneg (α := ℝ) M]

/-- **Decision (`SAT`) form after Williams's faster-than-brute-force algorithm for `ACC⁰[m] ∘ THR`
circuits** ([Williams2014Thr], Theorem 1.2, p. 3 and Section 2.1, pp. 10–11; conference version in
STOC 2014): for every modulus `m : ℕ` and top-depth bound `d` (`AccThrCircuit.topDepth`, excluding
the bottom `THR` layer), there exist constants `0 < ε < δ < 1` and `c₀ > 0` and a native
multi-tape Turing machine decider `decideSAT` (running in time `O(T)` and space `O(S)`) that
decides satisfiability of single-output `ACC⁰[m] ∘ THR` circuits of top depth at most `d` and
weight-counting encoding length `(encAccThrCircuit 1 c).length ≤ 2 ^ (n ^ ε)` on `n` inputs in
time `(T c : ℝ) ≤ M * 2 ^ (n - c₀ * n ^ δ) + M`.

Note: [Williams2014Thr], Theorem 1.2 proves the stronger **counting (`#SAT`)** theorem via `2ℓ`
symmetric `Bit_i` circuits, which remains open; this theorem proves the decision (`SAT`) form via
a single prefix OR-expansion, serving as the SAT-algorithm step toward [MurrayWilliams2018],
Theorem 1.3 (the circuit lower bound itself remains open). Arbitrary real-weight `ACC⁰ ∘ THR`
circuits reduce to `O(n log n)`-bit integer weights with polynomial encoding-length overhead via
`RealAccThrCircuit.exists_length_encAccThrCircuit_le`. -/
theorem exists_accThrSAT_decider (m d : ℕ) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : (Σ n, AccThrCircuit n 1) → Bool)
        (T S : (Σ n, AccThrCircuit n 1) → ℕ),
        ComputableInOWithOutput decideSAT (encAccThrCircuit 1) encBool T S ∧
        (∀ c, c.2.topDepth ≤ d →
          ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (decideSAT c = true ↔ ∃ x : BitString c.1, c.2.eval m x 0 = true)) ∧
        ∃ M : ℕ, ∀ c, c.2.topDepth ≤ d →
          ((encAccThrCircuit 1 c).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := by
  cases m with
  | succ m' => exact exists_accThrSAT_decider_pos (Nat.succ_pos m') d
  | zero =>
    obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, dec₁, T₁, S₁, hcomp₁, hcorr₁, M₁, hT₁⟩ :=
      exists_accThrSAT_decider_pos Nat.one_pos d
    obtain ⟨dp, _, hdp⟩ := polyTime_modZeroToModOne.exists_degree
    obtain ⟨M₂, hM₂⟩ := exists_poly_le_two_pow_sub hε hεδ hδ c₀ dp
    let norm : (Σ n, AccThrCircuit n 1) → Σ n, AccThrCircuit n 1 :=
      fun c => ⟨c.1, modZeroToModOne c.2⟩
    refine ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, dec₁ ∘ norm,
      fun c => ((encAccThrCircuit 1 c).length + 1) ^ dp + T₁ (norm c),
      fun c => ((encAccThrCircuit 1 c).length + 1) ^ dp + S₁ (norm c),
      hcomp₁.comp hdp.inO, fun c hd hsize => ?_, M₁ + M₂, fun c hd hsize => ?_⟩
    · have hd' : (norm c).2.topDepth ≤ d := by rwa [modZeroToModOne_topDepth]
      have hsize' : ((encAccThrCircuit 1 (norm c)).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) :=
        (Nat.cast_le.mpr (length_encAccThrCircuit_modZeroToModOne_le c)).trans hsize
      simpa only [Function.comp_apply, norm, modZeroToModOne_eval] using hcorr₁ (norm c) hd' hsize'
    · have hd' : (norm c).2.topDepth ≤ d := by rwa [modZeroToModOne_topDepth]
      have hsize' : ((encAccThrCircuit 1 (norm c)).length : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) :=
        (Nat.cast_le.mpr (length_encAccThrCircuit_modZeroToModOne_le c)).trans hsize
      have h1 := hT₁ (norm c) hd' hsize'
      have h2 := hM₂ c.1 (encAccThrCircuit 1 c).length hsize
      rw [Nat.cast_add, Nat.cast_add]
      linarith

/-! ### Checked boundary and semantics witnesses -/

/-- Concrete satisfiable and unsatisfiable `ACC⁰[2] ∘ THR` circuits exercising negative weights
and `MOD_0 → OR` normalization. -/
private example :
    let gSat : IntLTF 2 := ⟨![2, -1], 1⟩
    let gUnsat : IntLTF 2 := ⟨![-1, -1], 1⟩
    let cSat : Σ n, AccThrCircuit n 1 := ⟨2, ⟨1, ![gSat], Circuit.oneGate (.ac (.and 1)) id⟩⟩
    let cUnsat : Σ n, AccThrCircuit n 1 := ⟨2, ⟨1, ![gUnsat], Circuit.oneGate (.ac (.and 1)) id⟩⟩
    let cMod0 : AccThrCircuit 2 1 := ⟨1, ![gSat], Circuit.oneGate (.gate 1) id⟩
    cSat.2.topDepth ≤ 1 ∧
      cUnsat.2.topDepth ≤ 1 ∧
      (∃ x : BitString 2, cSat.2.eval 2 x 0 = true) ∧
      (¬ ∃ x : BitString 2, cUnsat.2.eval 2 x 0 = true) ∧
      cMod0.eval 0 ![true, false] 0 = true ∧
      (modZeroToModOne cMod0).eval 1 ![true, false] 0 = true ∧
      cMod0.eval 0 ![false, true] 0 = false := by
  refine ⟨by decide, by decide, ⟨![true, false], by decide⟩, ?_, by decide, ?_, by decide⟩
  · rintro ⟨x, hx⟩
    cases h0 : x 0 <;> cases h1 : x 1
    all_goals
      have hx' : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
      rw [hx', h0, h1] at hx
      exact Bool.noConfusion (hx.symm.trans (by decide : _ = false))
  · rw [modZeroToModOne_eval]
    decide

end Cslib.Circuits.Boolean.SymAnd
