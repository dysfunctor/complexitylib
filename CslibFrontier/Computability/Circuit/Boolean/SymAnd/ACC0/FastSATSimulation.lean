/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic `NTIME` witness simulation from faster-than-brute-force circuit SAT

This module extracts the circuit-class-agnostic core of Williams's SAT-to-`NTIME` simulation
([Williams2014], Theorem 3.2): given any encoded circuit class `(α, encC)` with input count `vars`,
validity predicate `Valid` (such as a depth bound), satisfiability set `SAT`, and a promise-form
faster-than-brute-force satisfiability decider (`HasFastSAT`), any language defined by existence of
a subexponential-length witness `w` making a polynomial-time-compiled valid quasilinear-variable
circuit `g (x, w)` unsatisfiable lies in `NTIME(⌊2 ^ (n - c₀ * n ^ δ)⌋₊)`
(`exists_ntime_of_padded_unsat_of_fastSAT`).

Both `CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier` (for `ACC⁰[m]`) and
`CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrWitnessVerifier` (for `ACC⁰[m] ∘ THR`)
instantiate this module without importing the heavy `SAT` compilation pipeline.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.HasFastSAT`: promise-form faster-than-brute-force satisfiability
  hypothesis for an arbitrary encoded circuit class.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.exists_computableInO_two_pow_nthRoot`: computes the unary witness
  budget `k * 2 ^ Nat.nthRoot r_w |x| + b` in time
  `O((|x| + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w |x|))`.
* `Cslib.Circuits.Boolean.SymAnd.exists_ntime_of_padded_unsat_of_fastSAT`: circuit-class-agnostic
  `NTIME` simulation of padded unsatisfiability checks from `HasFastSAT`.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Theorem 3.2]
  [Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Complexity Filter

/-- Promise-form faster-than-brute-force satisfiability algorithm for an encoded circuit class
`(α, encC)` with input count `vars`, validity predicate `Valid` (e.g. a depth bound), and
satisfiability predicate `SAT`: there exist `0 < ε < δ < 1`, `c₀ > 0`, and a multi-tape Turing
machine decider `decideSAT` deciding `SAT` on valid circuits of encoding length at most
`2 ^ (n ^ ε)` in time `O(2 ^ (n - c₀ * n ^ δ))`. -/
@[expose] def HasFastSAT {α : Type*} (encC : α ↪ List Bool) (vars : α → ℕ)
    (Valid : α → Prop) (SAT : Set α) : Prop :=
  ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : α → Bool) (T S : α → ℕ),
      ComputableInOWithOutput decideSAT encC encBool T S ∧
      (∀ c, Valid c → ((encC c).length : ℝ) ≤ (2 : ℝ) ^ ((vars c : ℝ) ^ ε) →
        (decideSAT c = true ↔ c ∈ SAT)) ∧
      ∃ M : ℕ, ∀ c, Valid c → ((encC c).length : ℝ) ≤ (2 : ℝ) ^ ((vars c : ℝ) ^ ε) →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((vars c : ℝ) - c₀ * (vars c : ℝ) ^ δ) + M

/-- For `(r_w : ℝ)⁻¹ < ε`, any `C * (n + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w n)` is eventually
bounded by `2 ^ (n ^ ε)`. -/
private theorem eventually_poly_mul_two_pow_nthRoot_le {r_w : ℕ} (hr : 0 < r_w) {ε : ℝ}
    (hlt : (r_w : ℝ)⁻¹ < ε) (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((C * (n + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w n) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  have hε : 0 < ε := lt_trans (by positivity) hlt
  filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 1 1
      (K := (2 * (C.size + d + 1) : ℝ)) (by positivity) hε,
    eventually_mul_rpow_le_rpow hlt (2 * ((d : ℝ) + 1))] with n hln hsn
  have hnat : C * (n + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w n) ≤
      2 ^ (C.size + d * (Nat.log 2 (n + 1) + 1) + d * Nat.nthRoot r_w n) := by
    rw [pow_add _ (C.size + _)]
    exact Nat.mul_le_mul_right _ (Nat.mul_pow_succ_le_two_pow C d n)
  have hcast : ((C * (n + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((C.size + d * (Nat.log 2 (n + 1) + 1) + d * Nat.nthRoot r_w n : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  refine hcast.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [pow_one] at hln
  have hmul : 2 * ((d : ℝ) + 1) * (Nat.nthRoot r_w n : ℝ) ≤ (n : ℝ) ^ ε :=
    (mul_le_mul_of_nonneg_left (Nat.cast_nthRoot_le_rpow r_w n hr.ne') (by positivity)).trans hsn
  cast_nlinarith

/-- The unary witness-budget length `k * 2 ^ Nat.nthRoot r_w |x| + b` is computable with time at
most `C * (|x| + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w |x|)`. -/
theorem exists_computableInO_two_pow_nthRoot (r_w k b : ℕ) :
    ∃ (T S : List Bool → ℕ) (C d : ℕ),
      ComputableInOWithOutput (fun x : List Bool => k * 2 ^ Nat.nthRoot r_w x.length + b)
        encBits encUnary T S ∧
      ∀ x : List Bool, T x ≤ C * (x.length + 1) ^ d * 2 ^ (d * Nat.nthRoot r_w x.length) := by
  have hnr (m : ℕ) : Nat.nthRoot r_w m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos r_w with rfl | hr
    · simp
    · exact ((Nat.le_self_pow hr.ne' _).trans
        (Nat.pow_nthRoot_le (n := r_w) (a := m) (Or.inl hr.ne'))).trans (Nat.le_succ _)
  have hroot : ComputableInPolyTime (fun x : List Bool => Nat.nthRoot r_w x.length)
      encBits encUnary :=
    (ComputableInPolyTime.unary_nthRoot r_w).comp (by polytime)
  obtain ⟨Tr, Sr, hTr, -, hrootO⟩ := hroot.exists_computableInO
  obtain ⟨Cr, dr, hTr_le⟩ := hTr.exists_le
  obtain ⟨Tm, Sm, hTm, -, hmO⟩ := (by fun_prop : ComputableInPolyTime
    (fun t : ℕ => k * t + b) encUnary encUnary).exists_computableInO
  obtain ⟨Cm, dm, hTm_le⟩ := hTm.exists_le
  refine ⟨_, _, Cr + 2 + Cm * 2 ^ dm, dr + dm + 1,
    hmO.comp (ComputableInOWithOutput.unary_two_pow.comp hrootO), fun x => ?_⟩
  set n := x.length with hn
  set P := 2 ^ Nat.nthRoot r_w n with hP
  set E := (n + 1) ^ (dr + dm + 1) * 2 ^ ((dr + dm + 1) * Nat.nthRoot r_w n)
  have h2P : P ≤ 2 ^ ((dr + dm + 1) * Nat.nthRoot r_w n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
  have hTr_b : Tr x ≤ Cr * E :=
    (hn ▸ hTr_le x).trans (Nat.mul_le_mul_left Cr
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)))
  have hExp_b : (Nat.nthRoot r_w n + 1) * P ≤ 2 * E := by
    have h1 : Nat.nthRoot r_w n + 1 ≤ 2 * (n + 1) ^ (dr + dm + 1) :=
      (by have := hnr n; omega : Nat.nthRoot r_w n + 1 ≤ 2 * (n + 1)).trans
        (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by omega) _))
    exact (Nat.mul_le_mul h1 h2P).trans_eq (Nat.mul_assoc _ _ _)
  have hTm_b : Tm P ≤ Cm * 2 ^ dm * E := by
    have hP2 : (P + 1) ^ dm ≤ 2 ^ dm * P ^ dm := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by have : 1 ≤ P := Nat.one_le_two_pow; omega) dm
    have hPdm : P ^ dm ≤ E := by
      have h4 : P ^ dm ≤ 2 ^ ((dr + dm + 1) * Nat.nthRoot r_w n) := by
        rw [hP, ← pow_mul, Nat.mul_comm (Nat.nthRoot r_w n)]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
      exact h4.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n)))
    calc Tm P ≤ Cm * (P + 1) ^ dm := by simpa [encUnary_apply] using hTm_le P
      _ ≤ Cm * (2 ^ dm * P ^ dm) := Nat.mul_le_mul_left Cm hP2
      _ = Cm * 2 ^ dm * P ^ dm := by ring
      _ ≤ Cm * 2 ^ dm * E := Nat.mul_le_mul_left _ hPdm
  have heq : (Cr + 2 + Cm * 2 ^ dm) * E = Cr * E + 2 * E + Cm * 2 ^ dm * E := by ring
  rw [Nat.mul_assoc]
  change Tr x + (Nat.nthRoot r_w n + 1) * P + Tm P ≤ (Cr + 2 + Cm * 2 ^ dm) * E
  omega

/-- **Shared `NTIME` simulation of padded unsatisfiability checks from `HasFastSAT`**: given a
promise-form faster-than-brute-force satisfiability decider for `(α, encC, vars, Valid, SAT)`,
there exist `r_w > 0`, `0 < δ < 1`, and `c₀ > 0` such that any language `L` characterized by
existence of a witness `w` of length `ℓ x` making a polynomial-time-compiled valid
quasilinear-variable circuit `g (x, w)` unsatisfiable lies in `NTIME(⌊2 ^ (n - c₀ * n ^ δ)⌋₊)`,
whenever `ℓ` and `|encProd (x, w)| + 1` fit within
`a * ((|x| + 1) ^ a * 2 ^ (a * Nat.nthRoot r_w |x|))`. -/
theorem exists_ntime_of_padded_unsat_of_fastSAT {α : Type*} {encC : α ↪ List Bool}
    {vars : α → ℕ} {Valid : α → Prop} {SAT : Set α}
    (hSAT : HasFastSAT encC vars Valid SAT) :
    ∃ (r_w : ℕ) (δ c₀ : ℝ), 0 < r_w ∧ 0 < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∀ {ℓ Sℓ : List Bool → ℕ} (g : List Bool × List Bool → α)
        (L : Set (List Bool)) (a c : ℕ),
        ComputableInOWithOutput ℓ encBits encUnary
          (fun x => a * ((x.length + 1) ^ a * 2 ^ (a * Nat.nthRoot r_w x.length))) Sℓ →
        ComputableInPolyTime g (encProd encBits encBits) encC →
        (∀ x w, w.length = ℓ x → (encProd encBits encBits (x, w)).length + 1 ≤
          a * ((x.length + 1) ^ a * 2 ^ (a * Nat.nthRoot r_w x.length))) →
        (∀ x w, Valid (g (x, w))) →
        (∀ x w, x.length ≤ vars (g (x, w))) →
        (∀ x w, vars (g (x, w)) ≤ x.length + c * Nat.log 2 (x.length + 2) + c) →
        (∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = ℓ x ∧ g (x, w) ∉ SAT) →
        L ∈ NTIME encBits fun n => ⌊(2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ)⌋₊ := by
  classical
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ1, hc₀, decideSAT, T_sat, S_sat,
    hSAT_O, hSAT_corr, M_sat, hSAT_time⟩ := hSAT
  set r_w : ℕ := Nat.ceil (2 / ε) + 1
  have hrw_pos : 0 < r_w := Nat.succ_pos _
  have hrw_lt : (r_w : ℝ)⁻¹ < ε := by
    rw [inv_lt_comm₀ (by positivity) hε]
    have h1 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have h2 : 1 / ε < 2 / ε := div_lt_div_of_pos_right (by norm_num) hε
    dsimp only [r_w]
    cast_linarith [one_div ε]
  refine ⟨r_w, δ, c₀ / 2, hrw_pos, lt_trans hε hεδ, hδ1, by positivity, ?_⟩
  intro ℓ Sℓ g L a c hℓO hg_poly hpair hvalid hn_le hq_le hL
  have ha : 0 < a := Nat.pos_of_ne_zero fun h => by
    have := hpair [] (List.replicate (ℓ []) false) List.length_replicate
    simp [h] at this
  let Φ (n : ℕ) := (n + 1) ^ a * 2 ^ (a * Nat.nthRoot r_w n)
  have hΦpow (n k : ℕ) : Φ n ^ k = (n + 1) ^ (a * k) * 2 ^ ((a * k) * Nat.nthRoot r_w n) := by
    simp only [Φ, mul_pow, ← pow_mul, Nat.mul_right_comm a (Nat.nthRoot r_w n) k]
  obtain ⟨Tc, Sc, hTc, -, hpadO⟩ := hg_poly.exists_computableInO
  obtain ⟨_, d_out, -, C_out, hC_out⟩ := hg_poly.exists_degree
  obtain ⟨Ct, dt, hTc_le⟩ := hTc.exists_le
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (eventually_poly_mul_two_pow_nthRoot_le hrw_pos hrw_lt (C_out * a ^ d_out) (a * d_out))
  have hguarded (x w : List Bool) (hx : M₀ ≤ x.length) (hw : w.length = ℓ x) :
      Valid (g (x, w)) ∧
        ((encC (g (x, w))).length : ℝ) ≤ (2 : ℝ) ^ ((vars (g (x, w)) : ℝ) ^ ε) := by
    refine ⟨hvalid x w, ?_⟩
    have hnat : (encC (g (x, w))).length ≤ C_out * a ^ d_out * (x.length + 1) ^ (a * d_out) *
        2 ^ ((a * d_out) * Nat.nthRoot r_w x.length) := by
      calc (encC (g (x, w))).length
          ≤ C_out * ((encProd encBits encBits (x, w)).length + 1) ^ d_out := hC_out (x, w)
        _ ≤ C_out * (a * Φ x.length) ^ d_out :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hpair x w hw) d_out)
        _ = C_out * a ^ d_out * Φ x.length ^ d_out := by rw [Nat.mul_pow, Nat.mul_assoc]
        _ = _ := by rw [hΦpow, ← Nat.mul_assoc]
    exact ((show ((encC (g (x, w))).length : ℝ) ≤ _ by exact_mod_cast hnat).trans
      (hM₀ x.length hx)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_le x w) hε.le))
  obtain ⟨lookup, hlookup, hlookup_mem⟩ := Cslib.Complexity.mem_P.mp
    (((List.finite_length_lt Bool M₀).inter_of_left L).mem_P (enc := encBits))
  let V : List Bool × List Bool → Bool :=
    fun p => if p.1.length < M₀ then lookup p.1 else !decideSAT (g p)
  obtain ⟨Tg, Sg, hTg, -, hguardO⟩ := (by fun_prop : ComputableInPolyTime
    (fun p : List Bool × List Bool => decide (p.1.length < M₀))
    (encProd encBits encBits) encBool).exists_computableInO
  obtain ⟨Cg, dg, hTg_le⟩ := hTg.exists_le
  obtain ⟨Tf, Sf, -, -, hfinO⟩ :=
    (hlookup.comp (ComputableInPolyTime.fst encBits encBits)).exists_computableInO
  let verifyTime (p : List Bool × List Bool) :=
    Tg p + if p.1.length < M₀ then Tf p else Tc p + T_sat (g p)
  have hVO := hguardO.iteDecide hfinO (hSAT_O.comp hpadO).not'
  simp only [decide_eq_true_eq] at hVO
  change ComputableInOWithOutput V _ _ verifyTime _ at hVO
  have hlang : {x | ∃ w : List Bool, w.length = ℓ x ∧ V (x, w) = true} = L := by
    ext x
    by_cases hx : x.length < M₀
    · simp only [Set.mem_ofPred_eq, V, hx, ↓reduceIte, ← hlookup_mem, Set.mem_inter_iff, true_and]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨List.replicate (ℓ x) false, by simp, h⟩⟩
    · simp only [Set.mem_ofPred_eq, V, hx, ↓reduceIte, Bool.not_eq_true', hL x]
      exact exists_congr fun w => and_congr_right fun hw => by
        obtain ⟨hd, hl⟩ := hguarded x w (Nat.le_of_not_lt hx) hw
        simp [← hSAT_corr _ hd hl]
  let D_all : ℕ := dg + dt + 1
  let C_poly : ℕ := a + 1 + Cg * a ^ dg + Ct * a ^ dt
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    ((eventually_poly_mul_two_pow_nthRoot_le hrw_pos hrw_lt C_poly (a * D_all)).and
      ((Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 1 1
          (K := (2 * ((c : ℝ) + 1)) / c₀) (by positivity) (lt_trans hε hεδ)).and
        ((eventually_mul_rpow_le_rpow (lt_trans hεδ hδ1) (2 : ℝ)).and
          (eventually_mul_rpow_le_rpow hδ1 (c₀ + 1)))))
  let tBound (n : ℕ) := ⌊(2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ)⌋₊
  change L ∈ NTIME encBits tBound
  rw [← hlang]
  refine setOf_exists_mem_NTIME_of_eventually (M₀ := max M₀ M₁) (C₀ := 2 * M_sat + 2)
    hℓO hVO fun x w hbig hw => ?_
  set n := x.length with hn
  obtain ⟨hge0, hge1⟩ := max_le_iff.1 (by simpa only [encBits_apply, ← hn] using hbig)
  have hpoly_sum : n + a * Φ n + (Tg (x, w) + Tc (x, w)) ≤ C_poly * Φ n ^ D_all := by
    have hΦpos : 1 ≤ Φ n := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) Nat.one_le_two_pow
    have hnΦ : n ≤ Φ n := (Nat.le_succ n).trans
      ((Nat.le_self_pow ha.ne' _).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))
    have hΦX : Φ n ≤ Φ n ^ D_all := Nat.le_self_pow (Nat.succ_ne_zero _) _
    have hPairB {T : List Bool × List Bool → ℕ} {C d : ℕ}
        (hT : ∀ p, T p ≤ C * ((encProd encBits encBits p).length + 1) ^ d) (hd : d ≤ D_all) :
        T (x, w) ≤ C * a ^ d * Φ n ^ D_all := by
      rw [Nat.mul_assoc]
      exact (hT (x, w)).trans (Nat.mul_le_mul_left C
        (((Nat.pow_le_pow_left (hn ▸ hpair x w hw) d).trans_eq (Nat.mul_pow _ _ _)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hΦpos hd))))
    have hTg_b := hPairB hTg_le (by omega)
    have hTc_b := hPairB hTc_le (by omega)
    have haX := Nat.mul_le_mul_left a hΦX
    simp only [C_poly, Nat.add_mul, Nat.one_mul]
    omega
  simp only [encBits_apply, verifyTime, ← hn, Nat.not_lt.mpr hge0, ↓reduceIte]
  obtain ⟨hpolyR, hln, hr1, hr2⟩ := hM₁ n hge1
  simp only [Real.rpow_one, pow_one] at hln hr1 hr2
  have hlog_le : (c : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) ≤ (c₀ / 2) * (n : ℝ) ^ δ := by
    have hmul := mul_le_mul_of_nonneg_left hln (show (0 : ℝ) ≤ c₀ / 2 by positivity)
    rw [← mul_assoc,
      show (c₀ / 2) * (2 * ((c : ℝ) + 1) / c₀) = (c : ℝ) + 1 by field_simp] at hmul
    nlinarith [show (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) + 1 by positivity]
  have hε_le : (n : ℝ) ^ ε ≤ (n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ := by
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) δ]
  set target : ℝ := (2 : ℝ) ^ ((n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ)
  have htarget_le_floor : target ≤ 2 * (tBound n : ℝ) := by
    have hge1' : (1 : ℝ) ≤ target :=
      Real.one_le_rpow (by norm_num) (by linarith [Real.rpow_nonneg (Nat.cast_nonneg n) ε])
    linarith only [show target / 2 < (tBound n : ℝ) from Nat.div_two_lt_floor hge1']
  have hpoly_le_target : ((C_poly * Φ n ^ D_all : ℕ) : ℝ) ≤ target :=
    (by simpa only [hΦpow, Nat.mul_assoc] using hpolyR :
      ((C_poly * Φ n ^ D_all : ℕ) : ℝ) ≤ _).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hε_le)
  obtain ⟨hd, hl⟩ := hguarded x w hge0 hw
  have hexp_sat : (vars (g (x, w)) : ℝ) - c₀ * (vars (g (x, w)) : ℝ) ^ δ ≤
      (n : ℝ) - (c₀ / 2) * (n : ℝ) ^ δ := by
    have h1 : (vars (g (x, w)) : ℝ) ≤ (n : ℝ) + (c : ℝ) * ((Nat.log 2 (n + 2) : ℝ) + 1) := by
      have := hn ▸ hq_le x w
      cast_linarith
    linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n)
      (show (n : ℝ) ≤ (vars (g (x, w)) : ℝ) by exact_mod_cast hn ▸ hn_le x w)
      (lt_trans hε hεδ).le) hc₀.le]
  have hsum_nat : C_poly * Φ n ^ D_all + T_sat (g (x, w)) ≤ (2 * M_sat + 2) * tBound n + M_sat := by
    have hsat_r := hSAT_time (g (x, w)) hd hl
    have h2 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_sat)
      (Nat.cast_nonneg (α := ℝ) M_sat)
    exact_mod_cast (by nlinarith only [hpoly_le_target, hsat_r, h2, htarget_le_floor,
      mul_le_mul_of_nonneg_left htarget_le_floor (Nat.cast_nonneg (α := ℝ) M_sat)] :
      ((C_poly * Φ n ^ D_all : ℕ) : ℝ) + T_sat (g (x, w)) ≤
        (2 * (M_sat : ℝ) + 2) * tBound n + M_sat)
  change n + a * Φ n + (Tg (x, w) + (Tc (x, w) + T_sat (g (x, w)))) ≤
    (2 * M_sat + 2) * tBound n + (2 * M_sat + 2)
  omega

end Cslib.Circuits.Boolean.SymAnd
