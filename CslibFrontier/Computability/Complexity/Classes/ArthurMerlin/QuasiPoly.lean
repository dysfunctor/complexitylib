/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.QuasiPPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.CircuitLowerBound
public import CslibFrontier.Computability.Complexity.Classes.HardTable
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.MCSP.NP
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Quasipolynomial Merlin–Arthur (`MAQP`), `QPSPACE`, and Shannon-Hard Space Languages

This module develops the quasipolynomial Merlin–Arthur and space hierarchy on canonical
`Turing.MultiTapeTM` and non-uniform De Morgan circuit (`SIZE` / `PPoly` / `QuasiPPoly`) models,
supplying the uniform classes, Shannon-hard space lower bounds, and padding bridges supporting
super-quasipolynomial Buhrman–Fortnow–Thierauf lower bounds such as `MAEXP ⊄ QP/poly`:

1. **Uniform quasipolynomial classes:**
   * `Cslib.Complexity.MAQP`: uniform quasipolynomial-time Merlin–Arthur
     `⋃ k, MATIME enc (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k)`.
   * `Cslib.Complexity.QPSPACE`: deterministic quasipolynomial space
     `⋃ k, DSPACE enc (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k)`.
2. **Explicit Shannon-hard `QPSPACE` languages (`qShannonHardLanguage k`) & `EXPSPACE ⊄ QP/poly`:**
   at length `n`, evaluates on the first `m = (Nat.log 2 (n + 2)) ^ (k + 1)` bits the
   lexicographically first `m`-input truth table exceeding `2 ^ m / (m + 1)` De Morgan gates,
   yielding unconditional `not_QPSPACE_subset_PPolyOn` (`QPSPACE ⊄ P/poly`),
   `forall_exists_mem_QPSPACE_notMem_SIZE_quasipoly` (every fixed quasipolynomial exponent `k` is
   defeated by a `QPSPACE` language), and `not_EXPSPACE_subset_QuasiPPolyOn` (`EXPSPACE ⊄ QP/poly`).
3. **Padding bridges:**
   * `QPSPACE_subset_MAQP_of_PSPACE_subset_MAQP` and `EXPSPACE_subset_MAEXP_of_PSPACE_subset_MAQP`.

## Main definitions

* `Cslib.Complexity.MAQP`, `Cslib.Complexity.QPSPACE`,
  `Cslib.Complexity.qShannonHardLanguage`.

## Main results

* `Cslib.Complexity.P_subset_MAQP`, `Cslib.Complexity.PolyTimeReducible.mem_MAQP`,
  `Cslib.Complexity.MAQP_subset_MAEXP`, `Cslib.Complexity.PSPACE_subset_QPSPACE`,
  `Cslib.Complexity.QPSPACE_subset_EXPSPACE`.
* `Cslib.Complexity.setOf_mem_QPSPACE_of_mem_PSPACE_pad`,
  `Cslib.Complexity.firstHardTableLanguage_mem_QPSPACE`: generic quasipolynomial space padding and
  `Σ₃^P ⊆ PSPACE` membership for lexicographically-first hard truth-table languages.
* `Cslib.Complexity.not_QPSPACE_subset_PPolyOn`,
  `Cslib.Complexity.forall_exists_mem_QPSPACE_notMem_SIZE_quasipoly`,
  `Cslib.Complexity.not_EXPSPACE_subset_QuasiPPolyOn`.
* `Cslib.Complexity.QPSPACE_subset_MAQP_of_PSPACE_subset_MAQP`,
  `Cslib.Complexity.EXPSPACE_subset_MAEXP_of_PSPACE_subset_MAQP`.

## References

* [H. Buhrman, L. Fortnow, T. Thierauf, *Nonrelativizing Separations*][BuhrmanFortnowThierauf1998],
  pp. 8–12.
* [C. E. Shannon, *The Synthesis of Two-Terminal Switching Circuits*][Shannon1949]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Finset Filter _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### Uniform quasipolynomial Merlin–Arthur (`MAQP`) and quasipolynomial space (`QPSPACE`) -/

/-- **Uniform quasipolynomial-time Merlin–Arthur (`MAQP`)**: the union of
`MATIME enc (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k)` over `k : ℕ`, matching `MAEXP`. -/
@[expose] def MAQP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, MATIME enc fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k

/-- Membership characterization of `MAQP`. -/
theorem mem_MAQP_iff : A ∈ MAQP enc ↔ ∃ k, A ∈ MATIME enc fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k :=
  Set.mem_iUnion

/-- **Deterministic quasipolynomial space (`QPSPACE`)**: the union of
`DSPACE enc (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k)` over `k : ℕ`. -/
@[expose] def QPSPACE (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, DSPACE enc fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k

/-- Membership characterization of `QPSPACE`. -/
theorem mem_QPSPACE_iff :
    A ∈ QPSPACE enc ↔ ∃ k, A ∈ DSPACE enc fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k :=
  Set.mem_iUnion

/-- Any `MATIME` class bounded by `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` lies in `MAQP`. -/
theorem MATIME_quasipoly_subset_MAQP (c d k : ℕ) :
    MATIME enc (fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)) ⊆ MAQP enc := fun _ hA =>
  mem_MAQP_iff.mpr ⟨k + 1,
    MATIME_mono_of_eventually_le (eventually_mul_two_pow_mul_log_pow_le c d k) hA⟩

/-- Any `DSPACE` class bounded by `c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)` lies in `QPSPACE`. -/
theorem DSPACE_quasipoly_subset_QPSPACE (c d k : ℕ) :
    DSPACE enc (fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k)) ⊆ QPSPACE enc := fun _ hA =>
  mem_QPSPACE_iff.mpr ⟨k + 1,
    DSPACE_mono_of_eventually_le (eventually_mul_two_pow_mul_log_pow_le c d k) hA⟩

private theorem MATIME_of_quasipolynomiallyBounded {t : ℕ → ℕ}
    (ht : QuasipolynomiallyBounded t) (hA : A ∈ MATIME enc t) : A ∈ MAQP enc :=
  let ⟨k, hk⟩ := ht.eventually_le_two_pow_log_pow
  mem_MAQP_iff.mpr ⟨k, MATIME_mono_of_eventually_le hk hA⟩

private theorem DSPACE_of_quasipolynomiallyBounded {s : ℕ → ℕ}
    (hs : QuasipolynomiallyBounded s) (hA : A ∈ DSPACE enc s) : A ∈ QPSPACE enc :=
  let ⟨k, hk⟩ := hs.eventually_le_two_pow_log_pow
  mem_QPSPACE_iff.mpr ⟨k, DSPACE_mono_of_eventually_le hk hA⟩

/-- Eventually `2 ^ (Nat.log 2 (n + 2)) ^ k ≤ 2 ^ n ^ k`. -/
private theorem eventually_two_pow_log_pow_le (k : ℕ) :
    ∀ᶠ n in atTop, 2 ^ (Nat.log 2 (n + 2)) ^ k ≤ 2 ^ n ^ k := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : Nat.log 2 (n + 2) ≤ n := by
    have hlt : n + 2 < 2 ^ (n + 1) := by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ']; omega
    have := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).2 hlt
    omega
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left hlog k)

/-- **`P ⊆ MAQP`**: every polynomial-time language lies in quasipolynomial Merlin–Arthur time. -/
theorem P_subset_MAQP : P enc ⊆ MAQP enc := fun _ hA => by
  obtain ⟨k, hk⟩ := mem_P_iff_exists_mem_DTIME.mp hA
  exact MATIME_of_quasipolynomiallyBounded (.of_polynomiallyBounded (by fun_prop))
    (DTIME_subset_MATIME hk)

/-- **`MAQP ⊆ MAEXP`**: every quasipolynomial Merlin–Arthur time bound is subexponential. -/
theorem MAQP_subset_MAEXP : MAQP enc ⊆ MAEXP enc := fun _ hA => by
  obtain ⟨k, hk⟩ := mem_MAQP_iff.mp hA
  exact mem_MAEXP_iff.mpr ⟨k, MATIME_mono_of_eventually_le (eventually_two_pow_log_pow_le k) hk⟩

/-- **`PSPACE ⊆ QPSPACE`**. -/
theorem PSPACE_subset_QPSPACE : PSPACE enc ⊆ QPSPACE enc := fun _ hA => by
  obtain ⟨k, hk⟩ := mem_PSPACE_iff_exists_mem_DSPACE.mp hA
  exact DSPACE_of_quasipolynomiallyBounded (.of_polynomiallyBounded (by fun_prop)) hk

/-- **`QPSPACE ⊆ EXPSPACE`**. -/
theorem QPSPACE_subset_EXPSPACE : QPSPACE enc ⊆ EXPSPACE enc := fun _ hA => by
  obtain ⟨k, hk⟩ := mem_QPSPACE_iff.mp hA
  exact mem_EXPSPACE_iff.mpr ⟨k, DSPACE_mono_of_eventually_le (eventually_two_pow_log_pow_le k) hk⟩

/-- **`MAQP` is closed under polynomial-time many-one reductions**. -/
theorem PolyTimeReducible.mem_MAQP {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (h : PolyTimeReducible enc encB A B) (hB : B ∈ MAQP encB) : A ∈ MAQP enc := by
  obtain ⟨f, hf, hAB⟩ := h
  obtain ⟨k, hBk⟩ := mem_MAQP_iff.mp hB
  obtain ⟨V, c, hV, hVB⟩ := mem_MATIME_iff.mp hBk
  let encTripleA := encProd enc (encProd encBits encBits)
  let encTripleB := encProd encB (encProd encBits encBits)
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hf.exists_computableInO
  obtain ⟨cf, df, hcf⟩ := hTf.exists_le
  obtain ⟨cl, dl, hcl⟩ := hf.polyBounded_length.exists_le
  have hfst := (ComputableInDegree.fst enc (encProd encBits encBits)).inO_one
  have hsnd := (ComputableInDegree.snd enc (encProd encBits encBits)).inO_one
  have hcomp := hV.comp ((hfO.comp hfst).prod hsnd)
  let t : ℕ → ℕ := fun n =>
    cf * (n + 1) ^ df + 2 * (cl * (n + 1) ^ dl) +
      c * 2 ^ (Nat.log 2 (cl * (n + 1) ^ dl + 2)) ^ k + c
  have hqb_env : QuasipolynomiallyBounded fun n => 2 ^ (Nat.log 2 (cl * (n + 1) ^ dl + 2)) ^ k :=
    (QuasipolynomiallyBounded.comp_two_pow_log_pow
      (QuasipolynomiallyBounded.of_polynomiallyBounded
        (f := fun n => cl * (n + 1) ^ dl) (by fun_prop)) 1 k).of_le fun n =>
      Nat.pow_le_pow_right two_pos (by rw [one_mul]; exact Nat.le_succ _)
  have ht_qb : QuasipolynomiallyBounded t :=
    (((QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).add
      (QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop))).add
      ((QuasipolynomiallyBounded.const c).mul hqb_env)).add (.const c)
  refine MATIME_of_quasipolynomiallyBounded ht_qb
    (mem_MATIME_of_time_le (t := t) (c := 1) (K := 16) hcomp ?_ ?_)
  · intro a L hL u v huL hvL
    have hlenA : (encTripleA (a, (u, v))).length = 2 * (enc a).length + 1 + (2 * L + 1 + L) := by
      simp only [encTripleA, length_encProd, encBits_apply, huL, hvL]
    have hlenB : (encTripleB (f a, (u, v))).length =
        2 * (encB (f a)).length + 1 + (2 * L + 1 + L) := by
      simp only [encTripleB, length_encProd, encBits_apply, huL, hvL]
    have hTf_le := hcf a
    have hfl_le := hcl a
    dsimp only [Function.comp_apply, t] at hL ⊢
    change _ ≤ 16 * (encTripleA (a, (u, v))).length + 16
    rw [hlenA, hlenB]
    omega
  · intro a L hL
    have hlog_le : (Nat.log 2 ((encB (f a)).length + 2)) ^ k ≤
        (Nat.log 2 (cl * ((enc a).length + 1) ^ dl + 2)) ^ k :=
      Nat.pow_le_pow_left (Nat.log_mono_right (Nat.add_le_add_right (hcl a) 2)) k
    have hthresh : c * 2 ^ (Nat.log 2 ((encB (f a)).length + 2)) ^ k + c ≤ L := by
      have hmul := Nat.mul_le_mul_left c (Nat.pow_le_pow_right two_pos hlog_le)
      dsimp only [t] at hL
      omega
    have hspec := hVB (f a) L hthresh
    exact ⟨fun ha => hspec.1 ((hAB a).1 ha), fun ha => hspec.2 (mt (hAB a).2 ha)⟩

/-! ### Shannon-hard `QPSPACE` languages (`QPSPACE ⊄ P/poly`, fixed-`k`, `EXPSPACE ⊄ QP/poly`) -/

/-- The truth-table arity `(Nat.log 2 (n + 2)) ^ (k + 1)` for `qShannonHardLanguage k`. -/
private def qArity (k n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ (k + 1)

private theorem eventually_qArity_le (k : ℕ) : ∀ᶠ n in atTop, qArity k n ≤ n := by
  have h := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 0 (k + 1)
    (K := (1 : ℝ)) one_pos one_pos
  filter_upwards [h] with n hn
  simp only [one_mul, Nat.cast_zero, add_zero, Real.rpow_one] at hn
  exact_mod_cast hn

private theorem eventually_le_qArity (k N : ℕ) : ∀ᶠ n in atTop, N ≤ qArity k n := by
  filter_upwards [eventually_ge_atTop (2 ^ N)] with n hn
  have hlog : N ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (hn.trans (by omega))
  exact hlog.trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)

private def IsQHard (k n N : ℕ) (T : List Bool) : Prop :=
  T.length = N ∧
    N / (qArity k n + 1) < complexity interpretation (single (MCSP.tableFunction (qArity k n) T))

private theorem eventually_exists_isQHard (k : ℕ) :
    ∀ᶠ n in atTop, ∃ T, IsQHard k n (2 ^ qArity k n) T := by
  obtain ⟨M₀, hM₀⟩ := exists_shannonHard_div_of_ge (c := 1) le_rfl
  filter_upwards [eventually_le_qArity k M₀] with n hm
  obtain ⟨T, hlen, hhard⟩ := hM₀ (qArity k n) hm
  exact ⟨T, hlen, by simpa only [one_mul] using hhard⟩

/-- **Explicit Shannon-hard `QPSPACE` language at exponent `k`**: at each input length `n`,
evaluates on the first `m = (Nat.log 2 (n + 2)) ^ (k + 1)` bits the lexicographically first
`m`-input truth table whose De Morgan circuit complexity exceeds `2 ^ m / (m + 1)`. -/
def qShannonHardLanguage (k : ℕ) : Language Bool :=
  {x | ∃ T, IsFirstHardTable (IsQHard k x.length (2 ^ qArity k x.length)) T ∧
    MCSP.tableValue T (x.take (qArity k x.length)) = true}

private theorem computableInPolyTime_log_pow (k : ℕ) :
    ComputableInPolyTime (fun x : List Bool => (Nat.log 2 (x.length + 2)) ^ k)
      encBits encUnary := by
  have _ : ComputableInPolyTime (fun m : ℕ => m ^ k) encUnary encUnary :=
    ComputableInPolyTime.unary_pow k
  have _ : ComputableInPolyTime (fun m : ℕ => Nat.log 2 m) encUnary encUnary :=
    ComputableInPolyTime.unary_log_two
  realize_ppt

/-- Quasipolynomial space padding from `PSPACE`: for any polynomial-time unary-computable
exponent `ν : List Bool → ℕ` bounded by `ν x ≤ (Nat.log 2 (x.length + 2)) ^ r`, substituting
`N = 2 ^ ν x` into a `PSPACE` language on `qPadInEnc` lands in `QPSPACE encBits`. -/
theorem setOf_mem_QPSPACE_of_mem_PSPACE_pad {B : Set (List Bool × ℕ)} {ν : List Bool → ℕ} {r : ℕ}
    (hν : ComputableInPolyTime ν encBits encUnary)
    (hν_le : ∀ x : List Bool, ν x ≤ (Nat.log 2 (x.length + 2)) ^ r)
    (hB : B ∈ PSPACE qPadInEnc) :
    {x : List Bool | (x, 2 ^ ν x) ∈ B} ∈ QPSPACE encBits := by
  obtain ⟨K, E, t, hdec⟩ := exists_decidableInTimeAndSpace_of_mem_PSPACE_pad hν hB
  let s : ℕ → ℕ := fun n => (n + 1) ^ E * 2 ^ (E * (Nat.log 2 (n + 2)) ^ r)
  have hs_qb : QuasipolynomiallyBounded s :=
    (QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).mul
      ⟨E, r, fun n => Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left E (Nat.pow_le_pow_left (Nat.le_succ _) r))⟩
  refine DSPACE_of_quasipolynomiallyBounded hs_qb
    (mem_DSPACE_iff.mpr ⟨K, 0, t, hdec.mono (fun _ => le_rfl) fun x => ?_⟩)
  simpa only [add_zero, encBits_apply, s] using
    Nat.mul_le_mul_left K (Nat.mul_le_mul_left ((x.length + 1) ^ E)
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left E (hν_le x))))

/-- **First-hard-table languages lie in `QPSPACE`**: given a polynomially computable arity
`arity n ≤ (Nat.log 2 (n + 2)) ^ r`, threshold `thresh n N`, hardness predicate `Hard n N`
supported on length-`N` truth tables, and polynomial-time refuter `ver` that is sound and complete
on certificates of length at most `certLength L L` (where `L` is the padded input length), the
language evaluating the lexicographically least `Hard`-table on the first `arity |x|` bits of `x`
belongs to `QPSPACE encBits`. -/
theorem firstHardTableLanguage_mem_QPSPACE
    {arity : ℕ → ℕ} {r : ℕ} {thresh : ℕ → ℕ → ℕ}
    {Hard : ℕ → ℕ → List Bool → Prop}
    {ver : (List Bool × ℕ) × List Bool → Bool}
    (harity_pt : ComputableInPolyTime (fun x : List Bool => arity x.length) encBits encUnary)
    (harity_le : ∀ n, arity n ≤ (Nat.log 2 (n + 2)) ^ r)
    (hthresh_pt : ComputableInPolyTime (fun p : List Bool × ℕ => thresh p.1.length p.2)
      qPadInEnc encNat)
    (hver_pt : ComputableInPolyTime ver (encProd (encProd encBits encNat) encBits) encBool)
    (hHard_len : ∀ n N T, Hard n N T → T.length = N)
    (hsound : ∀ n T w, T.length = 2 ^ arity n →
      ver ((T, thresh n (2 ^ arity n)), w) = true → ¬ Hard n (2 ^ arity n) T)
    (hcomplete : ∀ x T, T.length = 2 ^ arity x.length →
      ¬ Hard x.length (2 ^ arity x.length) T →
      ∃ u : List Bool,
        u.length ≤ certLength (qPadInEnc (x, 2 ^ arity x.length)).length
          (qPadInEnc (x, 2 ^ arity x.length)).length ∧
        ∀ extra, ver ((T, thresh x.length (2 ^ arity x.length)), u ++ extra) = true) :
    ({x : List Bool | ∃ T, IsFirstHardTable (Hard x.length (2 ^ arity x.length)) T ∧
      MCSP.tableValue T (x.take (arity x.length)) = true} : Set (List Bool)) ∈
      QPSPACE encBits := by
  have hPSPACE := paddedFirstHardLanguage_mem_PSPACE harity_pt hthresh_pt hver_pt hHard_len hsound
    hcomplete
  have heq : ({x : List Bool | ∃ T, IsFirstHardTable (Hard x.length (2 ^ arity x.length)) T ∧
      MCSP.tableValue T (x.take (arity x.length)) = true} : Set (List Bool)) =
      {x : List Bool | (x, 2 ^ arity x.length) ∈
        {p : List Bool × ℕ | p.2 = 2 ^ arity p.1.length ∧
          ∃ T, IsFirstHardTable (Hard p.1.length p.2) T ∧
            MCSP.tableValue T (p.1.take (arity p.1.length)) = true}} := by
    ext x; simp
  rw [heq]
  exact setOf_mem_QPSPACE_of_mem_PSPACE_pad harity_pt (fun x => harity_le x.length) hPSPACE

/-- **`qShannonHardLanguage k` lies in `QPSPACE encBits`** for every `k : ℕ`. -/
theorem qShannonHardLanguage_mem_QPSPACE (k : ℕ) :
    (qShannonHardLanguage k : Set (List Bool)) ∈ QPSPACE encBits := by
  refine firstHardTableLanguage_mem_QPSPACE (r := k + 1)
    (thresh := fun n N => N / (qArity k n + 1)) (Hard := IsQHard k) (ver := MCSP.tableVerifier)
    (computableInPolyTime_log_pow (k + 1)) (fun _ => le_rfl) ?_
    MCSP.computableInPolyTime_tableVerifier
    (fun _ _ _ h => h.1)
    (fun n T w hT hV hHard => not_le.2 hHard.2 (MCSP.complexity_le_of_tableVerifier hT hV))
    fun x T hT hNot => ?_
  · have _ := computableInPolyTime_log_pow (k + 1)
    have _ : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
        (encProd encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.unary_div
    realize_ppt [qArity]
  · have heasy : complexity interpretation (single (MCSP.tableFunction (qArity k x.length) T)) ≤
        2 ^ qArity k x.length / (qArity k x.length + 1) :=
      not_lt.1 fun h => hNot ⟨hT, h⟩
    obtain ⟨u, hu, hV⟩ := MCSP.exists_tableVerifier_append hT heasy
    exact ⟨u, hu.trans_le (certLength_budget_le_qPadLen (qArity k) x), hV⟩

/-- For all sufficiently large `n`, the `n`-bit slice of `qShannonHardLanguage k` requires more
than `2 ^ m / (m + 1) - 2` De Morgan gates where `m = (Nat.log 2 (n + 2)) ^ (k + 1)`. -/
theorem eventually_qShannon_lt_complexity_slice (k : ℕ) :
    ∀ᶠ n in atTop,
      2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) / ((Nat.log 2 (n + 2)) ^ (k + 1) + 1) <
        complexity interpretation (single ((qShannonHardLanguage k).slice n)) + 2 := by
  filter_upwards [eventually_exists_isQHard k, eventually_qArity_le k] with n hex hm
  obtain ⟨T, hT⟩ := exists_isFirstHardTable hex
  exact hT.1.2.trans_le
    (complexity_tableFunction_le_slice_firstHardTable (m := qArity k)
      (Hard := fun r => IsQHard k r (2 ^ qArity k r)) (fun _ => Iff.rfl) (fun _ h => h.1) hT hm)

/-- **`qShannonHardLanguage k` escapes `SIZE (c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k))`** for all
`c d : ℕ`. -/
theorem qShannonHardLanguage_notMem_SIZE_quasipoly (k c d : ℕ) :
    qShannonHardLanguage k ∉ SIZE fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := by
  intro hSIZE
  have hpoly : PolynomiallyBounded (fun t => 2 * t + 3) := by fun_prop
  have hm_tend : Tendsto (fun n => (Nat.log 2 (n + 2)) ^ (k + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 ^ (2 * b + 2), fun n hn => by
      have hlog : 2 * b + 2 ≤ Nat.log 2 (n + 2) :=
        (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (hn.trans (by omega))
      have hpow : 2 * b + 2 ≤ (Nat.log 2 (n + 2)) ^ (k + 1) :=
        hlog.trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)
      omega⟩
  have hdom : ∀ᶠ n in atTop,
      (c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) + 2) * ((Nat.log 2 (n + 2)) ^ (k + 1) + 1) <
        2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) := by
    filter_upwards [eventually_ge_atTop (2 ^ (2 * (c + d + 4))),
      hm_tend.eventually hpoly.eventually_lt_two_pow] with n hn hmp
    set L := Nat.log 2 (n + 2)
    set m := L ^ (k + 1)
    have hL : 2 * (c + d + 4) ≤ L :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (hn.trans (by omega))
    have hLk_pos : 1 ≤ L ^ k := Nat.one_le_pow k L (by omega)
    have hc2 : c + 2 ≤ 2 ^ (c + 2) := Nat.lt_two_pow_self.le
    have h1 : c * 2 ^ (d * L ^ k) + 2 ≤ 2 ^ (m / 2) := by
      have ha : c * 2 ^ (d * L ^ k) + 2 ≤ (c + 2) * 2 ^ (d * L ^ k) := by
        have := Nat.one_le_two_pow (n := d * L ^ k); nlinarith
      have hb : (c + 2) + d * L ^ k ≤ m / 2 := by
        have h1 : c + 2 ≤ (c + 2) * L ^ k := Nat.le_mul_of_pos_right _ hLk_pos
        have hadd : (c + 2) * L ^ k + d * L ^ k = (c + d + 2) * L ^ k := by ring
        have h2 : 2 * ((c + d + 2) * L ^ k) ≤ L * L ^ k := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
        have hm_eq : m = L * L ^ k := pow_succ' L k
        omega
      calc c * 2 ^ (d * L ^ k) + 2
          ≤ (c + 2) * 2 ^ (d * L ^ k) := ha
        _ ≤ 2 ^ (c + 2) * 2 ^ (d * L ^ k) := Nat.mul_le_mul_right _ hc2
        _ = 2 ^ ((c + 2) + d * L ^ k) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right two_pos hb
    have h2 : m + 1 < 2 ^ (m / 2) := lt_of_le_of_lt (by omega : m + 1 ≤ 2 * (m / 2) + 3) hmp
    calc (c * 2 ^ (d * L ^ k) + 2) * (m + 1)
        ≤ 2 ^ (m / 2) * (m + 1) := Nat.mul_le_mul_right _ h1
      _ < 2 ^ (m / 2) * 2 ^ (m / 2) := Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos _)
      _ = 2 ^ (m / 2 + m / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨n, hhard, hlt⟩ := ((eventually_qShannon_lt_complexity_slice k).and hdom).exists
  have hle : complexity interpretation (single ((qShannonHardLanguage k).slice n)) ≤
      c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := hSIZE n
  have hdiv : c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) + 2 ≤
      2 ^ (Nat.log 2 (n + 2)) ^ (k + 1) / ((Nat.log 2 (n + 2)) ^ (k + 1) + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hlt.le
  omega

/-- **`qShannonHardLanguage 1 ∉ P/poly`**: a single explicit `QPSPACE` language defeats every
polynomial-size De Morgan circuit family. -/
theorem qShannonHardLanguage_one_notMem_PPoly : qShannonHardLanguage 1 ∉ PPoly := by
  intro hP
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp hP
  refine qShannonHardLanguage_notMem_SIZE_quasipoly 1 c (2 * c) (SIZE_mono (fun n => ?_) hc)
  rw [pow_one]
  exact Nat.mul_le_mul_left c (succ_pow_le_two_pow_two_mul_log n c)

/-- **`QPSPACE ⊄ P/poly`** unconditionally. -/
theorem not_QPSPACE_subset_PPolyOn : ¬ QPSPACE encBits ⊆ PPolyOn encBits := fun hsub =>
  qShannonHardLanguage_one_notMem_PPoly
    (mem_PPolyOn_encBits_iff.mp (hsub (qShannonHardLanguage_mem_QPSPACE 1)))

/-- **Fixed-quasipolynomial `QPSPACE` lower bound**: for every `k : ℕ`, some language in
`QPSPACE encBits` escapes `SIZE (c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k))` for all `c d : ℕ`. -/
theorem forall_exists_mem_QPSPACE_notMem_SIZE_quasipoly (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ QPSPACE encBits ∧
      ∀ c d : ℕ, L ∉ SIZE fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) :=
  ⟨qShannonHardLanguage k, qShannonHardLanguage_mem_QPSPACE k,
    qShannonHardLanguage_notMem_SIZE_quasipoly k⟩

/-- **`shannonHardLanguage ∉ QP/poly`**: the explicit `EXPSPACE` Shannon-hard language defeats
every quasipolynomial-size De Morgan circuit family. -/
theorem shannonHardLanguage_notMem_SIZE_quasipoly (c d k : ℕ) :
    shannonHardLanguage ∉ SIZE fun n => c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := by
  intro hSIZE
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 2 0 k
    (K := (4 * (d + 1) : ℝ)) (by positivity) one_pos
  have hpoly : PolynomiallyBounded (fun m => 4 * (c + 1) * (2 * m + 2)) := by fun_prop
  have hhalf_tend : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩
  have hdom : ∀ᶠ n in atTop,
      c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) * (n + 1) < 2 ^ n := by
    filter_upwards [hlog, hhalf_tend.eventually hpoly.eventually_lt_two_pow,
      eventually_ge_atTop 4] with n hln hhalf hn4
    simp only [Nat.cast_zero, add_zero, Real.rpow_one] at hln
    have hln_nat : 4 * (d + 1) * (Nat.log 2 (n + 2)) ^ k ≤ n := by exact_mod_cast hln
    have h4 : 4 * (d * (Nat.log 2 (n + 2)) ^ k) ≤ n := by nlinarith
    have hdk : d * (Nat.log 2 (n + 2)) ^ k ≤ n / 4 := by omega
    have hcn : c * (n + 1) < 2 ^ (n / 2) := by
      have h1 : n + 1 ≤ 2 * (n / 2) + 2 := by omega
      have h2 : c * (n + 1) ≤ 4 * (c + 1) * (2 * (n / 2) + 2) := by nlinarith
      exact lt_of_le_of_lt h2 hhalf
    have hsum : n / 2 + d * (Nat.log 2 (n + 2)) ^ k ≤ n := by omega
    calc c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) * (n + 1)
        = (c * (n + 1)) * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := by ring
      _ < 2 ^ (n / 2) * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) :=
          Nat.mul_lt_mul_of_pos_right hcn (Nat.two_pow_pos _)
      _ = 2 ^ (n / 2 + d * (Nat.log 2 (n + 2)) ^ k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hsum
  obtain ⟨n, hhard, hlt⟩ := (eventually_shannon_lt_complexity_slice.and hdom).exists
  have hle : complexity interpretation (single (shannonHardLanguage.slice n)) ≤
      c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) := hSIZE n
  have hdiv : c * 2 ^ (d * (Nat.log 2 (n + 2)) ^ k) ≤ 2 ^ n / (n + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr hlt.le
  exact absurd (hle.trans hdiv) (not_le.mpr hhard)

/-- **`EXPSPACE ⊄ QP/poly`** unconditionally. -/
theorem not_EXPSPACE_subset_QuasiPPolyOn : ¬ EXPSPACE encBits ⊆ QuasiPPolyOn encBits := by
  intro hsub
  obtain ⟨c, k, hSIZE⟩ := mem_QuasiPPolyOn_encBits_iff.mp (hsub shannonHardLanguage_mem_EXPSPACE)
  exact shannonHardLanguage_notMem_SIZE_quasipoly c 1 k
    (by simpa only [one_mul] using hSIZE)

/-! ### Quasipolynomial and exponential padding from `PSPACE ⊆ MAQP` -/

/-- Lifting `ArthurMerlin.padWordWith ν '' A ∈ MAQP encBits` back to `A ∈ MATIME encBits t`, for
any polynomial-time unary exponent `ν` with `ν x = f x.length`. -/
private theorem mem_MATIME_of_padLangWith_mem_MAQP {ν : List Bool → ℕ} {f : ℕ → ℕ}
    {A : Set (List Bool)} (hν : ComputableInPolyTime ν encBits encUnary)
    (hν_eq : ∀ x : List Bool, ν x = f x.length)
    (hMA : ArthurMerlin.padWordWith ν '' A ∈ MAQP encBits) :
    ∃ (C D r c : ℕ), A ∈ MATIME encBits fun n =>
      C * 2 ^ (D * f n) * (n + 1) ^ D + c * 2 ^ (Nat.log 2 (2 * n + 1 + 2 ^ f n + 2)) ^ r +
        2 * n + 2 ^ f n + c + 1 := by
  obtain ⟨r, hMAr⟩ := mem_MAQP_iff.mp hMA
  obtain ⟨W, c, hW, hW_spec⟩ := mem_MATIME_iff.mp hMAr
  have hpadPT : ComputableInPolyTime
      (fun p : List Bool × ℕ => ArthurMerlin.expPadEnc p) ArthurMerlin.expPadEnc encBits :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  obtain ⟨C, D, hpadO⟩ := hpadPT.exists_computableInO_pad hν
  have hfst := (ComputableInDegree.fst encBits (encProd encBits encBits)).inO_one
  have hsnd := (ComputableInDegree.snd encBits (encProd encBits encBits)).inO_one
  have hcomp := hW.comp ((hpadO.comp hfst).prod hsnd)
  refine ⟨C, D, r, c, mem_MATIME_of_time_le (c := 1) (K := 16) hcomp ?_ ?_⟩
  · intro x L hL u v huL hvL
    set n := x.length
    have hpad_len : (ArthurMerlin.padWordWith ν x).length = 2 * n + 1 + 2 ^ f n := by
      simpa only [hν_eq x] using ArthurMerlin.length_padWordWith ν x
    have hlen_in : (encProd encBits (encProd encBits encBits) (x, (u, v))).length =
        2 * n + 1 + (2 * L + 1 + L) := by
      simp only [length_encProd, encBits_apply, huL, hvL, n]
    have hlen_pad :
        (encProd encBits (encProd encBits encBits) (ArthurMerlin.padWordWith ν x, (u, v))).length =
          2 * (2 * n + 1 + 2 ^ f n) + 1 + (2 * L + 1 + L) := by
      simp only [length_encProd, encBits_apply, huL, hvL, hpad_len]
    dsimp only [Function.comp_apply]
    change _ ≤ 16 * (encProd encBits (encProd encBits encBits) (x, (u, v))).length + 16
    dsimp only [ArthurMerlin.padWordWith] at hlen_pad
    rw [hlen_in, hlen_pad]
    simp only [encBits_apply, hν_eq x, n] at hL ⊢
    omega
  · intro x L hL
    set n := x.length
    have hpad_len : (ArthurMerlin.padWordWith ν x).length = 2 * n + 1 + 2 ^ f n := by
      simpa only [hν_eq x] using ArthurMerlin.length_padWordWith ν x
    have hmem : x ∈ A ↔ ArthurMerlin.padWordWith ν x ∈ ArthurMerlin.padWordWith ν '' A :=
      ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨x', hx', heq⟩ => by
        have hinj : x' = x := (Prod.ext_iff.mp (ArthurMerlin.expPadEnc.injective heq)).1
        exact hinj ▸ hx'⟩
    have hthresh : c * 2 ^ (Nat.log 2 ((ArthurMerlin.padWordWith ν x).length + 2)) ^ r + c ≤ L := by
      dsimp only [n] at hpad_len
      rw [hpad_len]
      simp only [encBits_apply] at hL
      omega
    have hspec := hW_spec (ArthurMerlin.padWordWith ν x) L hthresh
    exact ⟨fun hx => hspec.1 (hmem.mp hx), fun hx => hspec.2 (mt hmem.mpr hx)⟩

/-- **Exponential padding from `PSPACE ⊆ MAQP` to `EXPSPACE ⊆ MAEXP`**: if `PSPACE` lies in
quasipolynomial Merlin–Arthur time `MAQP`, then `EXPSPACE` lies in `MAEXP`. -/
theorem EXPSPACE_subset_MAEXP_of_PSPACE_subset_MAQP
    (h : PSPACE encBits ⊆ MAQP encBits) :
    EXPSPACE encBits ⊆ MAEXP encBits := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_EXPSPACE_iff.mp hA
  let ν : List Bool → ℕ := fun x => x.length ^ k
  have hν : ComputableInPolyTime ν encBits encUnary :=
    (ComputableInPolyTime.unary_pow k).comp ComputableInPolyTime.length_bits
  have hpadPS : ArthurMerlin.padWordWith ν '' A ∈ PSPACE encBits :=
    padLangWith_mem_PSPACE (f := fun n => n ^ k) hν (fun _ => rfl) hk
  obtain ⟨C, D, r, c, hMA⟩ :=
    mem_MATIME_of_padLangWith_mem_MAQP (f := fun n => n ^ k) hν (fun _ => rfl) (h hpadPS)
  let base : ℕ → ℕ := fun n =>
    (C + D + c + 8) * (n + 2) + (D + 2) * n ^ k + (n ^ k + n + 4) ^ r + 1
  have hhPoly : PolynomiallyBounded (fun n => base n + 2) := by dsimp only [base]; fun_prop
  refine MATIME_two_pow_subset_MAEXP hhPoly (MATIME_mono_of_eventually_le ?_ hMA)
  refine Filter.Eventually.of_forall fun n => ?_
  have hlog : Nat.log 2 (2 * n + 1 + 2 ^ n ^ k + 2) ≤ n ^ k + n + 4 := by
    have hlt : 2 * n + 1 + 2 ^ n ^ k + 2 < 2 ^ (n ^ k + n + 4) := by
      have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      have h2n : 2 ^ n ≤ 2 ^ (n ^ k + n) := Nat.pow_le_pow_right two_pos (by omega)
      have h2k : 2 ^ n ^ k ≤ 2 ^ (n ^ k + n) := Nat.pow_le_pow_right two_pos (by omega)
      have hpow : 2 ^ (n ^ k + n + 4) = 16 * 2 ^ (n ^ k + n) := by rw [pow_add]; ring
      have hpos : 1 ≤ 2 ^ (n ^ k + n) := Nat.one_le_two_pow
      omega
    exact ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (by positivity)).2 hlt).le
  have h1 : C * 2 ^ (D * n ^ k) * (n + 1) ^ D ≤ 2 ^ base n := by
    have hnp : (n + 1) ^ D ≤ 2 ^ (D * (n + 1)) :=
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le D).trans_eq (by rw [← pow_mul, Nat.mul_comm])
    have ha : C + D * (n + 1) ≤ (C + D + c + 8) * (n + 2) := by nlinarith
    have hb : D * n ^ k ≤ (D + 2) * n ^ k := Nat.mul_le_mul_right _ (by omega)
    calc C * 2 ^ (D * n ^ k) * (n + 1) ^ D
        ≤ 2 ^ C * 2 ^ (D * n ^ k) * 2 ^ (D * (n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) hnp
      _ = 2 ^ (C + D * n ^ k + D * (n + 1)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ base n := Nat.pow_le_pow_right two_pos (by dsimp only [base]; omega)
  have h2 : c * 2 ^ (Nat.log 2 (2 * n + 1 + 2 ^ n ^ k + 2)) ^ r ≤ 2 ^ base n :=
    calc c * 2 ^ (Nat.log 2 (2 * n + 1 + 2 ^ n ^ k + 2)) ^ r
        ≤ 2 ^ c * 2 ^ ((n ^ k + n + 4) ^ r) :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le
            (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left hlog r))
      _ = 2 ^ (c + (n ^ k + n + 4) ^ r) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ base n := Nat.pow_le_pow_right two_pos (by
          have : c ≤ (C + D + c + 8) * (n + 2) := by nlinarith
          dsimp only [base]; omega)
  have h3 : 2 * n + c + 1 ≤ 2 ^ base n :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by
      have : 2 * n + c + 1 ≤ (C + D + c + 8) * (n + 2) := by nlinarith
      dsimp only [base]; omega))
  have h4 : 2 ^ n ^ k ≤ 2 ^ base n :=
    Nat.pow_le_pow_right two_pos (by
      have : n ^ k ≤ (D + 2) * n ^ k := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [base]; omega)
  have hsum : 4 * 2 ^ base n = 2 ^ (base n + 2) := by rw [pow_add]; ring
  omega

/-- **Quasipolynomial padding from `PSPACE ⊆ MAQP` to `QPSPACE ⊆ MAQP`**: if `PSPACE` lies in
`MAQP`, then all of `QPSPACE` lies in `MAQP`. -/
theorem QPSPACE_subset_MAQP_of_PSPACE_subset_MAQP
    (h : PSPACE encBits ⊆ MAQP encBits) :
    QPSPACE encBits ⊆ MAQP encBits := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_QPSPACE_iff.mp hA
  let ν : List Bool → ℕ := fun x => (Nat.log 2 (x.length + 2)) ^ k
  have hν : ComputableInPolyTime ν encBits encUnary := computableInPolyTime_log_pow k
  have hpadPS : ArthurMerlin.padWordWith ν '' A ∈ PSPACE encBits :=
    padLangWith_mem_PSPACE (f := fun n => (Nat.log 2 (n + 2)) ^ k) hν (fun _ => rfl) hk
  obtain ⟨C, D, r, c, hMA⟩ :=
    mem_MATIME_of_padLangWith_mem_MAQP (f := fun n => (Nat.log 2 (n + 2)) ^ k) hν (fun _ => rfl)
      (h hpadPS)
  have h2k : QuasipolynomiallyBounded fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k :=
    ⟨1, k, fun n => by
      rw [one_mul]
      exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_succ _) k)⟩
  have h2Dk : QuasipolynomiallyBounded fun n => 2 ^ (D * (Nat.log 2 (n + 2)) ^ k) :=
    (h2k.pow D).of_le fun n => by rw [← pow_mul, mul_comm _ D]
  have hinner : QuasipolynomiallyBounded fun n => 2 * n + 1 + 2 ^ (Nat.log 2 (n + 2)) ^ k :=
    (QuasipolynomiallyBounded.of_polynomiallyBounded (by fun_prop)).add h2k
  have hlogr : QuasipolynomiallyBounded fun n =>
      2 ^ (Nat.log 2 (2 * n + 1 + 2 ^ (Nat.log 2 (n + 2)) ^ k + 2)) ^ r :=
    (QuasipolynomiallyBounded.comp_two_pow_log_pow hinner 1 r).of_le fun n =>
      Nat.pow_le_pow_right two_pos (by rw [one_mul]; exact Nat.le_succ _)
  exact MATIME_of_quasipolynomiallyBounded
    ((((((QuasipolynomiallyBounded.const C).mul h2Dk).mul
      (.of_polynomiallyBounded (by fun_prop))).add
      ((QuasipolynomiallyBounded.const c).mul hlogr)).add
      (.of_polynomiallyBounded (by fun_prop))).add h2k |>.add (.const c) |>.add (.const 1)) hMA

end Cslib.Complexity
