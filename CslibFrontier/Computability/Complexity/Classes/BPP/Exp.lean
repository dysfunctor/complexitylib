/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Padding.Language
public import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.BPP.Internal.OracleSim
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Complexity.Classes.Padding.BPTIME
import CslibFrontier.Computability.Complexity.Classes.Promise.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Bounded-error probabilistic exponential and quasipolynomial time (`BPE`, `BPEXP`, `BPQP`)

This module defines the bounded-error probabilistic classes `BPE`, `BPEXP`, and `BPQP` on native
fair-coin multi-tape machines (`Cslib.Complexity.BPTIME`), mirroring `E` and `EXP` in
`CslibFrontier.Computability.Complexity.Classes.EXP` and `MAEXP` in
`CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp`.

## Main definitions

* `Cslib.Complexity.BPE`: bounded-error probabilistic linear-exponential time
  `⋃ k, BPTIME enc (2 ^ (k * n))`.
* `Cslib.Complexity.BPEXP`: bounded-error probabilistic exponential time
  `⋃ k, BPTIME enc (2 ^ n ^ k)` [FortnowKlivans2009].
* `Cslib.Complexity.BPQP`: bounded-error probabilistic quasipolynomial time
  `⋃ k, BPTIME enc (Cslib.quasipolyBound k)`.

## Main results

* `Cslib.Complexity.DTIME_subset_BPTIME`, `Cslib.Complexity.E_subset_BPE`,
  `Cslib.Complexity.EXP_subset_BPEXP`, `Cslib.Complexity.BPP_subset_BPQP`,
  `Cslib.Complexity.BPQP_subset_BPE`, `Cslib.Complexity.BPP_subset_BPE`,
  `Cslib.Complexity.BPE_subset_BPEXP`: standard inclusions.
* `Cslib.Complexity.mem_BPE_of_expPad_mem_BPP`, `Cslib.Complexity.mem_BPEXP_of_expPad_mem_BPQP`:
  unpadding exponential-length inputs (`Cslib.Complexity.expPadded`) from `BPP` to `BPE` and from
  `BPQP` to `BPEXP`.
* `Cslib.Complexity.PWithOracle_subset_BPQP`: `P^{BPQP} ⊆ BPQP` for every instance encoding,
  simulating a deterministic polynomial-time oracle computation with a `BPQP` oracle inside `BPQP`.

## References

* [L. Fortnow, A. R. Klivans, *Efficient learning algorithms yield circuit lower bounds*]
  [FortnowKlivans2009]
* [I. C. Oliveira, R. Santhanam, *Conspiracies between learning algorithms, circuit lower bounds,
  and pseudorandomness*][OliveiraSanthanam2017]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Filter Finset _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM
open scoped ENNReal

variable {α : Type*} {enc : α ↪ List Bool} {A : Set α}

/-! ### Definitions and basic inclusions -/

/-- Bounded-error probabilistic linear-exponential time: problems decidable with bounded error
within time `O(2 ^ (k * n))` for some `k` on encoded inputs of length `n`. -/
@[expose] def BPE (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, BPTIME enc fun n => 2 ^ (k * n)

theorem mem_BPE_iff : A ∈ BPE enc ↔ ∃ k, A ∈ BPTIME enc fun n => 2 ^ (k * n) :=
  Set.mem_iUnion

/-- Bounded-error probabilistic exponential time: problems decidable with bounded error within time
`O(2 ^ n ^ k)` for some `k` on encoded inputs of length `n` [FortnowKlivans2009]. -/
@[expose] def BPEXP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, BPTIME enc fun n => 2 ^ n ^ k

theorem mem_BPEXP_iff : A ∈ BPEXP enc ↔ ∃ k, A ∈ BPTIME enc fun n => 2 ^ n ^ k :=
  Set.mem_iUnion

/-- Bounded-error probabilistic quasipolynomial time: problems decidable with bounded error within
time `O(2 ^ (k * (⌊log₂(n + 2)⌋ + 1) ^ k))` for some `k` on encoded inputs of length `n`. -/
@[expose] def BPQP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, BPTIME enc (quasipolyBound k)

theorem mem_BPQP_iff : A ∈ BPQP enc ↔ ∃ k, A ∈ BPTIME enc (quasipolyBound k) :=
  Set.mem_iUnion

/-- Every deterministic time class lies inside the corresponding bounded-error probabilistic time
class via `MultiTapePTM.ofDeterministic`. -/
theorem DTIME_subset_BPTIME {t : ℕ → ℕ} : DTIME enc t ⊆ BPTIME enc t := by
  rintro A ⟨c₁, c₂, hA⟩
  obtain ⟨f, ⟨k, State, hfinite, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hA
  refine ⟨c₁, c₂, k, State, hfinite, MultiTapePTM.ofDeterministic tm, fun a => ?_⟩
  obtain ⟨⟨u, hhalt, hout⟩, htime, -⟩ := htm a
  have hstate : (tm.runFrom (tm.initCfg (enc a)) (c₁ * t (enc a).length + c₂)).state = none :=
    MultiTapeTM.runsInTime_iff_halted.mp htime
  have hout' : (tm.runFrom (tm.initCfg (enc a)) (c₁ * t (enc a).length + c₂)).output =
      encBool (f a) := by
    rcases le_total u (c₁ * t (enc a).length + c₂) with hle | hle
    · rw [tm.runFrom_eq_of_halt (tm.initCfg (enc a)) hle hhalt]; exact hout
    · rw [← hout, tm.runFrom_eq_of_halt (tm.initCfg (enc a)) hle hstate]
  constructor
  · intro final hfinal
    rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hfinal
    exact hfinal ▸ hstate
  · rw [MultiTapePTM.eval_runClosed_ofDeterministic]
    change 2 / 3 ≤ (PMF.pure (tm.runFrom (tm.initCfg (enc a)) (c₁ * t (enc a).length + c₂)).output)
      [MultiTapeTM.indicator A a]
    rw [hout']
    have hind : encBool (f a) = [MultiTapeTM.indicator A a] := by
      rw [encBool_apply, List.cons.injEq]
      refine ⟨?_, rfl⟩
      by_cases ha : a ∈ A
      · simp only [MultiTapeTM.indicator, ha, ↓reduceIte]
        exact (hf a).mp ha
      · simp only [MultiTapeTM.indicator, ha, ↓reduceIte]
        cases hfa : f a
        · rfl
        · exact absurd ((hf a).mpr hfa) ha
    rw [hind, PMF.pure_apply_self]
    rw [ENNReal.div_le_iff_le_mul (.inl (by norm_num)) (.inl (by norm_num))]
    norm_num

/-- `E ⊆ BPE`. -/
theorem E_subset_BPE : E enc ⊆ BPE enc := fun _ hA =>
  let ⟨k, hk⟩ := mem_E_iff.mp hA
  mem_BPE_iff.mpr ⟨k, DTIME_subset_BPTIME hk⟩

/-- `EXP ⊆ BPEXP`. -/
theorem EXP_subset_BPEXP : EXP enc ⊆ BPEXP enc := fun _ hA =>
  let ⟨k, hk⟩ := mem_EXP_iff.mp hA
  mem_BPEXP_iff.mpr ⟨k, DTIME_subset_BPTIME hk⟩

/-- `BPP ⊆ BPQP`. -/
theorem BPP_subset_BPQP {α : Type} {enc : α ↪ List Bool} : BPP enc ⊆ BPQP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_BPP_iff_exists_mem_BPTIME.mp hA
  obtain ⟨Kout, hKout⟩ := (QuasipolynomiallyBounded.of_polynomiallyBounded
    (f := fun n => n ^ k) (by fun_prop)).exists_le_quasipolyBound
  exact mem_BPQP_iff.mpr ⟨Kout, BPTIME_mono hKout hk⟩

/-- `BPQP ⊆ BPE`. -/
theorem BPQP_subset_BPE : BPQP enc ⊆ BPE enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_BPQP_iff.mp hA
  refine mem_BPE_iff.mpr ⟨1, BPTIME_mono_of_eventually_le ?_ hk⟩
  have hqb : QuasipolynomiallyBounded (quasipolyBound k) := ⟨k, k, fun _ => le_rfl⟩
  filter_upwards [QuasipolynomiallyBounded.eventually_le_two_pow_nthRoot hqb Nat.one_pos] with n hn
  refine hn.trans (Nat.pow_le_pow_right Nat.one_lt_two.le ?_)
  simpa only [one_mul, pow_one] using
    (Nat.pow_nthRoot_le_iff.2 (Or.inl one_ne_zero) : (Nat.nthRoot 1 n) ^ 1 ≤ n)

/-- `BPP ⊆ BPE`. -/
theorem BPP_subset_BPE {α : Type} {enc : α ↪ List Bool} : BPP enc ⊆ BPE enc :=
  BPP_subset_BPQP.trans BPQP_subset_BPE

/-- `BPE ⊆ BPEXP`. -/
theorem BPE_subset_BPEXP : BPE enc ⊆ BPEXP enc := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_BPE_iff.mp hA
  refine mem_BPEXP_iff.mpr ⟨2, BPTIME_mono_of_eventually_le ?_ hk⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Nat.pow_le_pow_right (by norm_num) (by rw [sq]; exact Nat.mul_le_mul_right n hn)

/-! ### Exponential unpadding (`BPP → BPE` and `BPQP → BPEXP`) -/

/-- **Exponential unpadding (`BPP → BPE`):** if `expPadded L 1 ∈ BPP`, then `L ∈ BPE`. -/
theorem mem_BPE_of_expPad_mem_BPP {L : Set (List Bool)} (hpad : expPadded L 1 ∈ BPP encBits) :
    L ∈ BPE encBits := by
  obtain ⟨k, hk⟩ := mem_BPP_iff_exists_mem_BPTIME.mp hpad
  obtain ⟨d, S, hg⟩ := exists_computableInO_delimit_append_two_pow (enc := encBits) (f := id)
    .id' fun _ => le_rfl
  let g : List Bool → List Bool := fun x => delimit x ++ List.replicate (2 ^ x.length) true
  have hpre : L = g ⁻¹' expPadded L 1 := Set.ext fun x =>
    (delimit_append_replicate_mem_expPadded_iff (d := 1) (by rw [pow_one])).symm
  rw [hpre]
  refine mem_BPE_iff.mpr ⟨max d k, preimage_mem_BPTIME (C := 1 + 4 ^ k) hk hg fun x => ?_⟩
  have hlen : (g x).length ≤ 4 * 2 ^ x.length := by
    have := Nat.lt_two_pow_self (n := x.length)
    enc_len [g]
  have hpow : (g x).length ^ k ≤ 4 ^ k * 2 ^ (max d k * x.length) :=
    calc (g x).length ^ k ≤ (4 * 2 ^ x.length) ^ k := Nat.pow_le_pow_left hlen k
      _ = 4 ^ k * 2 ^ (k * x.length) := by rw [Nat.mul_pow, ← pow_mul, mul_comm x.length k]
      _ ≤ 4 ^ k * 2 ^ (max d k * x.length) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos
          (Nat.mul_le_mul_right _ (le_max_right d k)))
  have hd : 2 ^ (d * x.length) ≤ 2 ^ (max d k * x.length) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left d k))
  simp only [encBits_apply, id_eq, Nat.add_mul, one_mul]
  exact (Nat.add_le_add hd hpow).trans (Nat.le_add_right _ _)

/-- **Exponential unpadding (`BPQP → BPEXP`):** if `expPadded L d ∈ BPQP`, then `L ∈ BPEXP`. -/
theorem mem_BPEXP_of_expPad_mem_BPQP {L : Set (List Bool)} {d : ℕ}
    (hpad : expPadded L d ∈ BPQP encBits) : L ∈ BPEXP encBits := by
  obtain ⟨K, hK⟩ := mem_BPQP_iff.mp hpad
  let f : ℕ → ℕ := fun n => n ^ d + n
  have hf : ComputableInPolyTime f encUnary encUnary := by
    have _ : ComputableInPolyTime (fun n : ℕ => n ^ d) encUnary encUnary := .unary_pow d
    realize_ppt [f]
  obtain ⟨c, S, hg⟩ := exists_computableInO_delimit_append_two_pow (enc := encBits) hf
    fun n => Nat.le_add_left n (n ^ d)
  let g : List Bool → List Bool := fun x => delimit x ++ List.replicate (2 ^ f x.length) true
  have hpre : L = g ⁻¹' expPadded L d := Set.ext fun x =>
    (delimit_append_replicate_mem_expPadded_iff
      (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))).symm
  let e : ℕ → ℕ := fun n => c * f n + K * (f n + 3) ^ K
  have hmem : L ∈ BPTIME encBits (fun n => 2 ^ e n) := by
    rw [hpre]
    refine preimage_mem_BPTIME (C := 2) hK hg fun x => ?_
    have hlt : (g x).length + 2 < 2 ^ (f x.length + 3) := by
      have h1 : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
      have h2 : 2 ^ x.length ≤ 2 ^ f x.length :=
        Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
      simp only [g, List.length_append, length_delimit, List.length_replicate, pow_add]
      norm_num; omega
    have hlog : Nat.log 2 ((g x).length + 2) + 1 ≤ f x.length + 3 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 hlt
    have hq : quasipolyBound K (g x).length ≤ 2 ^ e x.length :=
      Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left K
        (Nat.pow_le_pow_left hlog K)).trans (Nat.le_add_left _ _))
    have hc : 2 ^ (c * f x.length) ≤ 2 ^ e x.length :=
      Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
    simp only [encBits_apply]
    omega
  obtain ⟨kExp, hkExp⟩ := (show PolynomiallyBounded e by dsimp only [e, f]; fun_prop)
  refine mem_BPEXP_iff.mpr ⟨kExp, BPTIME_mono_of_eventually_le ?_ hmem⟩
  filter_upwards [hkExp] with n hn
  exact Nat.pow_le_pow_right two_pos hn

/-! ### Simulating polynomial-time oracle computations with a `BPQP` oracle -/

/-- Amplified oracle simulation for a `BPQP` oracle verifier `VA`, reading `2 * R` majority blocks
of width `M` from `s`. -/
private def simOracleBPQP (VA : List Bool × List Bool → Bool)
    (par : (ℕ × ℕ) × List Bool) (q : List Bool) : Bool :=
  decide (par.1.1 < (List.range (2 * par.1.1)).countP fun j =>
    VA (q, BitString.listRow par.1.2 j par.2))

section BPQPSim

private theorem computableInPolyTime_simOracleBPQP {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime
      (fun z : ((ℕ × ℕ) × List Bool) × List Bool => simOracleBPQP VA z.1 z.2)
      (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool := by
  realize_ppt [simOracleBPQP]

private def simVerifierBPQP {α : Type} (enc : α ↪ List Bool) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (Tpoly : Polynomial ℕ)
    (VA : List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  let N := Tpoly.eval (enc x.1).length
  let R := 6 * (N + 4)
  let M := x.2.length / (2 * R)
  let step := machine.answerStep fun q => [simOracleBPQP VA ((R, M), x.2) q.2]
  let init := FiniteConfig.init machine.initial (enc x.1)
  (step^[N] init).tapes.output.headD false

private theorem computableInPolyTime_simVerifierBPQP {α : Type} (enc : α ↪ List Bool) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (Tpoly : Polynomial ℕ)
    {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime (simVerifierBPQP enc machine Tpoly VA) (encProd enc encBits) encBool := by
  have hM : ComputableInPolyTime
      (fun x : α × List Bool => x.2.length / (2 * (6 * (Tpoly.eval (enc x.1).length + 4))))
      (encProd enc encBits) encUnary :=
    ComputableInPolyTime.unary_div' (by realize_ppt) (by realize_ppt)
  exact BPP.Internal.computableInPolyTime_iterate_answerStep_output machine
    (par := fun x : α × List Bool =>
      ((6 * (Tpoly.eval (enc x.1).length + 4),
        x.2.length / (2 * (6 * (Tpoly.eval (enc x.1).length + 4)))), x.2))
    (count := fun x : α × List Bool => Tpoly.eval (enc x.1).length)
    (initWord := fun x : α × List Bool => enc x.1) (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.encoding_comp (.fst enc encBits)) (computableInPolyTime_simOracleBPQP hVA)
    (Polynomial.X + Tpoly + 2) fun x i hi => by
      have hlen : (enc x.1).length ≤ (encProd enc encBits x).length := by enc_len
      have hT : Tpoly.eval (enc x.1).length ≤ Tpoly.eval (encProd enc encBits x).length :=
        Polynomial.monotone_eval Tpoly hlen
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega

open Classical in
/-- Single-query majority amplification bound for `simOracleBPQP`: errs with probability at most
`2 ^ -(N + 4)` on every query `q` of length `≤ N`. -/
private theorem simOracleBPQP_err_bound {A : Set (List Bool)} {VA : List Bool × List Bool → Bool}
    {K cA N M : ℕ}
    (hVA_dec : ∀ q L, cA * quasipolyBound K q.length + cA ≤ L →
      (q ∈ A → 2 * 2 ^ L ≤ 3 * acceptCount VA q L) ∧
      (q ∉ A → 2 * 2 ^ L ≤ 3 * acceptCount (fun p => !VA p) q L))
    (hM_ge : cA * quasipolyBound K N + cA ≤ M) (q : List Bool) (hq : q.length ≤ N) :
    let R := 6 * (N + 4)
    2 ^ (N + 4) * (univ.filter fun s : BitString (2 * R * M) =>
      simOracleBPQP VA ((R, M), List.ofFn s) q = !decide (q ∈ A)).card ≤ 2 ^ (2 * R * M) := by
  intro R
  have hM_q : cA * quasipolyBound K q.length + cA ≤ M :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left cA (quasipolyBound_mono K hq)) cA).trans hM_ge
  have hgood_single : 2 * 2 ^ M ≤
      3 * (univ.filter fun u : BitString M => VA (q, List.ofFn u) = decide (q ∈ A)).card := by
    by_cases hqA : q ∈ A
    · simpa only [decide_eq_true hqA, acceptCount] using (hVA_dec q M hM_q).1 hqA
    · simpa only [decide_eq_false hqA, acceptCount, Bool.not_eq_true'] using
        (hVA_dec q M hM_q).2 hqA
  convert BPP.Internal.majorityListRows_error_bound (e := N + 4) (R := R) (M := M)
    (f := fun w => VA (q, w)) (target := decide (q ∈ A)) rfl
    (by convert hgood_single) using 4
  rfl

/-- Quasipolynomial clock domination for the `BPQP`-oracle simulation verifier. -/
private theorem exists_bpqp_sim_clock (K cA c d Cℓ Dℓ cW dW : ℕ) :
    ∃ Kout : ℕ, ∀ n : ℕ,
      let N := c * (n + 1) ^ d
      let ν := K * (Nat.log 2 (N + 2) + 1) ^ K
      let ℓ := 2 * (6 * (N + 4)) * (cA * 2 ^ ν + cA)
      n + Cℓ * 2 ^ (Dℓ * ν) * (n + 1) ^ Dℓ + cW * (2 * n + 1 + ℓ + 1) ^ dW ≤
        quasipolyBound Kout n := by
  let N : ℕ → ℕ := fun n => c * (n + 1) ^ d
  let ν : ℕ → ℕ := fun n => K * (Nat.log 2 (N n + 2) + 1) ^ K
  let ℓ : ℕ → ℕ := fun n => 2 * (6 * (N n + 4)) * (cA * 2 ^ ν n + cA)
  have h2ν : QuasipolynomiallyBounded fun n => 2 ^ ν n :=
    QuasipolynomiallyBounded.comp (f := quasipolyBound K) (g := N)
      ⟨K, K, fun _ => le_rfl⟩ (.of_polynomiallyBounded (by dsimp only [N]; fun_prop))
  have h2Dν : QuasipolynomiallyBounded fun n => 2 ^ (Dℓ * ν n) :=
    (h2ν.pow Dℓ).of_le fun n => by rw [← pow_mul, mul_comm _ Dℓ]
  have hℓ : QuasipolynomiallyBounded ℓ :=
    (QuasipolynomiallyBounded.of_polynomiallyBounded (by dsimp only [N]; fun_prop)).mul
      (((QuasipolynomiallyBounded.const cA).mul h2ν).add (.const cA))
  have h1 : QuasipolynomiallyBounded fun n => Cℓ * 2 ^ (Dℓ * ν n) * (n + 1) ^ Dℓ :=
    ((QuasipolynomiallyBounded.const Cℓ).mul h2Dν).mul (.of_polynomiallyBounded (by fun_prop))
  have h2 : QuasipolynomiallyBounded fun n => cW * (2 * n + 1 + ℓ n + 1) ^ dW :=
    (QuasipolynomiallyBounded.const cW).mul
      ((((QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).add hℓ).add
        (.const 1)).pow dW)
  exact (((QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).add h1).add
    h2).exists_le_quasipolyBound

/-- **`P^{BPQP} ⊆ BPQP`**: simulating a deterministic polynomial-time oracle computation with a
`BPQP` oracle stays inside `BPQP` for every instance encoding, using majority amplification and the
shared Zachos replay bound (`BPP.Internal.answerStep_sim_match_bound`). -/
theorem PWithOracle_subset_BPQP {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    (hA : A ∈ BPQP encBits) : PWithOracle A enc ⊆ BPQP enc := by
  classical
  rintro L ⟨f, ⟨program, hcert, hprogram⟩, hL⟩
  obtain ⟨K, hAK⟩ := mem_BPQP_iff.mp hA
  obtain ⟨VA, cA, hVA_O, hVA_dec⟩ :=
    exists_verifier_of_mem_PromiseBPTIME (ofSet_mem_PromiseBPTIME.mpr hAK)
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let Tpoly : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hTpoly_eval (n : ℕ) : Tpoly.eval n = c * (n + 1) ^ d := by simp [Tpoly]
  have hVA_pt : ComputableInPolyTime VA (encProd encBits encBits) encBool :=
    let h := PolyBounded.self
    hVA_O.computableInPolyTime h h
  obtain ⟨TW, SW, hTW, -, hWsim_O⟩ :=
    (computableInPolyTime_simVerifierBPQP enc machine Tpoly hVA_pt).exists_computableInO
  obtain ⟨cW, dW, hTW_le⟩ := hTW.exists_le
  let ν : α → ℕ := fun a => K * (Nat.log 2 (Tpoly.eval (enc a).length + 2) + 1) ^ K
  have hν_poly : ComputableInPolyTime ν enc encUnary := by
    have _ : ComputableInPolyTime (fun m : ℕ => m ^ K) encUnary encUnary := .unary_pow K
    have _ : ComputableInPolyTime (fun m : ℕ => Nat.log 2 m) encUnary encUnary := .unary_log_two
    realize_ppt [ν]
  let ℓ : α → ℕ := fun a => 2 * (6 * (Tpoly.eval (enc a).length + 4)) * (cA * 2 ^ ν a + cA)
  obtain ⟨Cℓ, Dℓ, hℓO⟩ := (by realize_ppt : ComputableInPolyTime
    (fun p : α × ℕ => 2 * (6 * (Tpoly.eval (enc p.1).length + 4)) * (cA * p.2 + cA))
    (encProd enc encUnary) encUnary).exists_computableInO_pad hν_poly
  obtain ⟨Kout, hKout⟩ := exists_bpqp_sim_clock K cA c d Cℓ Dℓ cW dW
  have hmatch (a : α) :
      15 * 2 ^ ℓ a ≤
        16 * acceptCount (fun p => simVerifierBPQP enc machine Tpoly VA p == f a) a (ℓ a) := by
    have htrue_out := BPP.Internal.answerStep_headD_of_interpret_run machine
      (fun w => decide (w ∈ A)) (enc a) (by
        have hr := hrun a (languageOracle A)
        rw [hprogram a, ← hTpoly_eval (enc a).length] at hr
        rwa [show languageOracle A = fun q : Unit × List Bool => [decide (q.2 ∈ A)] from
          funext fun ⟨_, _⟩ => rfl] at hr)
    refine (BPP.Internal.answerStep_sim_match_bound machine (enc a) (fun w => decide (w ∈ A))
      (fun s q => simOracleBPQP VA ((6 * (Tpoly.eval (enc a).length + 4), cA * 2 ^ ν a + cA),
        List.ofFn s) q)
      (fun s => simVerifierBPQP enc machine Tpoly VA (a, List.ofFn s))
      (fun s => by
        simp only [simVerifierBPQP, List.length_ofFn,
          Nat.mul_div_cancel_left (cA * 2 ^ ν a + cA)
            (show 0 < 2 * (6 * (Tpoly.eval (enc a).length + 4)) by omega)])
      htrue_out (simOracleBPQP_err_bound hVA_dec le_rfl)).trans_eq ?_
    exact congrArg (16 * Finset.card ·) (Finset.filter_congr fun _ _ => by simp)
  refine mem_BPQP_iff.mpr ⟨Kout, ofSet_mem_PromiseBPTIME.mp (mem_PromiseBPTIME_of_verifier
    (ℓ := ℓ) (C := 1) hℓO hWsim_O (fun a w hw => ?_) (fun a ha => ?_) (fun a ha => ?_))⟩
  · have hTWa := hTW_le (a, w)
    have hlen : (encProd enc encBits (a, w)).length + 1 = 2 * (enc a).length + 1 + ℓ a + 1 := by
      enc_len [hw]
    have hb := hKout (enc a).length
    simp only [hlen, ← hTpoly_eval (enc a).length, ν, ℓ] at hTWa hb ⊢
    omega
  · have hm : 15 * 2 ^ ℓ a ≤ 16 * acceptCount (simVerifierBPQP enc machine Tpoly VA) a (ℓ a) := by
      simpa only [(hL a).mp ha, beq_true] using hmatch a
    omega
  · have hm := hmatch a
    have hf : f a = false := Bool.eq_false_iff.mpr (mt (hL a).mpr ha)
    simp only [hf, beq_false] at hm
    omega

end BPQPSim

end Cslib.Complexity
