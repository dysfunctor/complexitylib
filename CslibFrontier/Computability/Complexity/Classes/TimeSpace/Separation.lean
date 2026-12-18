/-
Copyright (c) 2026 Karn Seth, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Slowdown
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential `MultiTapeTM` time–space lower bounds for nondeterministic linear time

Combines the virtual-run alternating speedup (`Cslib.Complexity.mem_SigmaTwoTIME_of_virtualRun`),
the `Σ₂TIME` slowdown (`Cslib.Complexity.SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow`), and the
polynomial `NTIME` hierarchy (`Cslib.Complexity.NTIME_succ_pow_ssubset_NTIME_succ_pow`) as an
intermediate sequential binary multi-tape Turing machine (`Cslib.Complexity.TISP`) step toward
the random-access TM time–space lower bounds of [AroraBarak09] §5.4, [Fortnow2000], and
[LiptonViglas1999] (whose random-access `TISP` objective remains open in #2896):

**Model scope & literature comparison (`MultiTapeTM` vs. random-access `TISP`):** The cited
time–space lower bounds ([AroraBarak09] §5.4, [Fortnow2000], [LiptonViglas1999],
[FortnowLiptonVanMelkebeekViglas2005]) are proved on **random-access** Turing machines (indexed
input access). Here `Cslib.Complexity.TISP` models sequential binary **multi-tape Turing
machines** (`MultiTapeTM`) with a single-head sequential read-only input tape, for which sequential
time–space is a strictly weaker lower-bound model, so a `MultiTapeTM` lower bound does not imply
the random-access lower bound (which remains open in #2896).
Moreover, for sequential single-head read-only input tapes (`MultiTapeTM`), elementary
crossing-sequence arguments (Cobham; e.g., on `PALINDROME ∈ DTIME(n) ⊆ NTIME(n)`) already yield
`T · S = Ω(n²)` (subsuming all exponents `< 2`), so the `(6/5, 1/5)` and `√2 - ε` corollaries
below are formalized as intermediate sequential `MultiTapeTM` alternation-trading steps rather
than the cited random-access TM theorems or frontier sequential-input lower bounds.

1. **Virtual-padding speedup (`NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP`):**
   if `NTIME(n) ⊆ TISP(t, s)` with `t(m) = O(m ^ (p / q))` and `s(m) = O(m ^ (r / q))`, any
   `A ∈ NTIME((n + 1) ^ k)` reduces via its padded-certificate language `B_A ∈ NTIME(n)` to a
   virtual run on `frame y ++ replicate (c * (|y| + 1) ^ k + c) false` without materializing the
   padding, giving `NTIME((n + 1) ^ k) ⊆ Σ₂TIME((n + 1) ^ a)` whenever
   `k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a`.
2. **Polynomial & real-exponent tradeoffs (`NTIME_id_not_subset_TISP_of_mul_add_lt`,
   `NTIME_id_not_subset_TISP_rpow`):** whenever `α + 2 * β < 2` and `α * (α + 2 * β) < 2` (`β ≥ 0`),
   composing virtual-padding speedup with `Σ₂TIME` slowdown collapses `NTIME((n + 1) ^ k)` into a
   strictly smaller degree `b < k`, yielding `NTIME(n) ⊄ TISP(⌊n ^ α⌋₊, ⌊n ^ β⌋₊)`.
3. **Sequential `MultiTapeTM` alternation-trading steps (not the random-access TM theorems;
   #2896):** `NTIME(n) ⊄ TISP(n^{6/5}, n^{1/5})` (a step after [AroraBarak09], §5.4;
   [Fortnow2000]) and `NTIME(n) ⊄ TISP(n^{√2 - ε}, s(n))` for small polynomial or arbitrary
   polylogarithmic space (steps after [LiptonViglas1999]), on sequential `MultiTapeTM` rather than
   random-access TMs.

**Exponent region note:** Because `Speedup` proves
`TISP(t, s) ⊆ Σ₂TIME(√t · (s + n log² n + log² t))` rather than `√(t · s)`, the general tradeoff
here is `α + 2 * β < 2 ∧ α * (α + 2 * β) < 2` rather than the golden-ratio bound `φ ≈ 1.618` of
[FortnowLiptonVanMelkebeekViglas2005]; both `(6/5, 1/5)` and `√2 - ε` lie strictly inside this
region.

## Main results

* `Cslib.Complexity.NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP`: virtual-padding
  time–space speedup from `NTIME(n) ⊆ TISP(t, s)`.
* `Cslib.Complexity.NTIME_id_not_subset_DTIME_of_speedup`: a speedup of padded nondeterministic
  time rules out a fast deterministic simulation of nondeterministic linear time.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_of_mul_add_lt`: general rational-exponent time–space
  lower bound for `NTIME encBits id`.
* `Cslib.Complexity.exists_nat_bounds_of_rpow`: real exponents of the region reduce to rational
  ones.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_rpow`: real-exponent form for `α * (α + 2 * β) < 2`.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_sequentialMultiTape_six_fifths`: sequential
  `MultiTapeTM` step (`NTIME(n) ⊄ TISP(n^{1.2}, n^{0.2})`, after [AroraBarak09] §5.4 /
  [Fortnow2000]; not the random-access TM theorem, #2896).
* `Cslib.Complexity.NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub`,
  `Cslib.Complexity.NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub_polylog`: sequential
  `MultiTapeTM` steps (`n^(√2 - ε)` with small polynomial and polylogarithmic space, after
  [LiptonViglas1999]; not the random-access TM theorems, #2896).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 5.4][AroraBarak09]
* [L. Fortnow, *Time-space tradeoffs for satisfiability*][Fortnow2000]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-space lower bounds for
  satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
* [R. J. Lipton, A. Viglas, *On the complexity of SAT*][LiptonViglas1999]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal Filter

/-! ### Virtual padding oracle and arithmetic helpers -/

/-- Parameter `(mapped frame y, (|frame y|, |frame y| + padLen))` for a virtually padded word. -/
private abbrev VPadParam := List ℕ × (ℕ × ℕ)

private abbrev encVPadParam : VPadParam ↪ List Bool :=
  encProd (encList encUnary) (encProd encNat encNat)

/-- Virtual input oracle for `frame y ++ List.replicate padLen false`. -/
private def vPadLook (x : VPadParam × ℕ) : Option ℕ :=
  if decide (x.2 ≤ x.1.2.1) then
    inputSymbol x.1.1 x.2
  else if decide (x.2 ≤ x.1.2.2) then
    some (eBit false)
  else
    none

private lemma vPadLook_eq_inputSymbol (y : List Bool) (padLen q : ℕ) :
    vPadLook (((delimit y).map eBit, ((delimit y).length, (delimit y).length + padLen)), q) =
      inputSymbol ((delimit y ++ List.replicate padLen false).map eBit) q := by
  unfold vPadLook inputSymbol
  rcases q with _ | q
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.map_append,
      List.map_replicate, List.drop_append]
    by_cases h1 : q + 1 ≤ (delimit y).length
    · have hne : ((delimit y).map eBit).drop q ≠ [] := by
        rw [ne_eq, List.drop_eq_nil_iff, List.length_map]; omega
      simp only [h1, decide_true, ↓reduceIte, List.head?_append_of_ne_nil _ hne]
    · rw [List.drop_eq_nil_of_le (by rw [List.length_map]; omega), List.nil_append,
        List.drop_replicate]
      by_cases h2 : q + 1 ≤ (delimit y).length + padLen
      · obtain ⟨m, hm⟩ : ∃ m, padLen - (q - ((delimit y).map eBit).length) = m + 1 :=
          ⟨padLen - (q - ((delimit y).map eBit).length) - 1, by rw [List.length_map]; omega⟩
        simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hm]; rfl
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
          show padLen - (q - ((delimit y).map eBit).length) = 0 by rw [List.length_map]; omega]; rfl

/-- `ComputableInOWithOutput` certificate for the virtual-padding oracle `vPadLook`. -/
private theorem vPadLook_inO :
    ComputableInOWithOutput vPadLook (encProd encVPadParam encNat) eSym
      (fun x => ((encList encUnary x.1.1).length + 1) * ((encNat x.2).length + 1) ^ 2 +
        (encProd encVPadParam encNat x).length)
      (fun x => (encProd encVPadParam encNat x).length) := by
  have hle_of {f : VPadParam × ℕ → ℕ}
      (hf : ComputableInOWithOutput f (encProd encVPadParam encNat) encNat
        (fun x => (encProd encVPadParam encNat x).length)
        (fun x => (encProd encVPadParam encNat x).length)) :
      ComputableInOWithOutput (fun x : VPadParam × ℕ => decide (x.2 ≤ f x))
        (encProd encVPadParam encNat) encBool
        (fun x => (encProd encVPadParam encNat x).length)
        (fun x => (encProd encVPadParam encNat x).length) :=
    ((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).comp_linear
      ((ComputableInOWithOutput.snd encVPadParam encNat).prod hf)).mono 8 (fun _ => by enc_len)
      (fun _ => by enc_len)
  have hsym : ComputableInOWithOutput (fun x : VPadParam × ℕ => inputSymbol x.1.1 x.2)
      (encProd encVPadParam encNat) eSym
      (fun x => ((encList encUnary x.1.1).length + 1) * ((encNat x.2).length + 1) ^ 2 +
        (encProd encVPadParam encNat x).length)
      (fun x => (encProd encVPadParam encNat x).length) :=
    (inputSymbol_stream_inO.comp (((ComputableInOWithOutput.fst encVPadParam encNat).fst').prod
      (ComputableInOWithOutput.snd encVPadParam encNat))).mono 8 (fun _ => by dsimp only; omega)
      (fun _ => by enc_len)
  have hfst := ComputableInOWithOutput.fst encVPadParam encNat
  refine (((hle_of hfst.snd'.fst').ite hsym
    ((hle_of hfst.snd'.snd').ite (ComputableInOWithOutput.const (some (eBit false)))
      (ComputableInOWithOutput.const none))).mono 8 (fun _ => by split_ifs <;> omega)
    (fun _ => by split_ifs <;> omega)).of_enc_eq fun _ => rfl

/-- `n ↦ (2 * n + 1) + c * (n + 1) ^ k + c` is binary polynomial-time computable. -/
private theorem computableInPolyTime_padTotalLen (c k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => (2 * n + 1) + c * (n + 1) ^ k + c) encNat encNat := by
  have hpow (j : ℕ) : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ j) encNat encNat := by
    induction j with
    | zero => simpa only [pow_zero] using ComputableInPolyTime.const 1
    | succ j ih =>
      simpa only [pow_succ] using ComputableInPolyTime.binary_mul' ih
        (ComputableInPolyTime.binary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id')
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c) (hpow k)))
    (ComputableInPolyTime.const c)

/-- Computing `P y` in linear time and space `O(|y|)`. -/
private theorem vPadParam_inO (c k : ℕ) :
    ComputableInOWithOutput
      (fun y : List Bool =>
        ((delimit y).map eBit,
          ((delimit y).length, (delimit y).length + (c * (y.length + 1) ^ k + c))))
      encBits encVPadParam (fun y => y.length) (fun y => y.length) := by
  have hfr :
    ComputableInOWithOutput delimit encBits encBits (fun y => y.length) (fun y => y.length) :=
    (ComputableInOWithOutput.delimit' (ComputableInOWithOutput.of_eq fun _ => rfl)).mono 4
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  have hfy :
    ComputableInOWithOutput (fun y : List Bool => (delimit y).map eBit) encBits (encList encUnary)
      (fun y => y.length) (fun y => y.length) :=
    (computableInO_map_eBit.comp_linear hfr).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hlen1 : ComputableInOWithOutput (fun y : List Bool => (delimit y).length) encBits encNat
      (fun y => y.length) (fun y => y.length) :=
    (((computableInPolyTime_padTotalLen 0 0).nat_inO.comp ComputableInOWithOutput.lengthNat).mono 4
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun y => by
      simp only [Function.comp_apply, length_delimit, zero_mul, add_zero]
  have hlen2 : ComputableInOWithOutput
      (fun y : List Bool => (delimit y).length + (c * (y.length + 1) ^ k + c)) encBits encNat
      (fun y => y.length) (fun y => y.length) :=
    (((computableInPolyTime_padTotalLen c k).nat_inO.comp ComputableInOWithOutput.lengthNat).mono 4
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun y => by
      simp only [Function.comp_apply, length_delimit, Nat.add_assoc]
  exact (hfy.prod (hlen1.prod hlen2)).mono 4 (fun _ => by omega) (fun _ => by omega)

/-- `(x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m)`. -/
theorem add_pow_le_two_pow_mul (x y m : ℕ) : (x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m) := by
  rcases le_total x y with hxy | hyx
  · exact ((Nat.pow_le_pow_left (by omega : x + y ≤ 2 * y) m).trans_eq (mul_pow 2 y m)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · exact ((Nat.pow_le_pow_left (by omega : x + y ≤ 2 * x) m).trans_eq (mul_pow 2 x m)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

/-- If `x ^ m ≤ C * B ^ m` for `m > 0`, then `x ≤ (C + 1) * B`. -/
theorem le_of_pow_le_mul_pow {x B C m : ℕ} (hm : 0 < m) (h : x ^ m ≤ C * B ^ m) :
    x ≤ (C + 1) * B :=
  (Nat.pow_le_pow_iff_left hm.ne').mp <|
    (h.trans (Nat.mul_le_mul_right _ ((Nat.le_succ C).trans (Nat.le_self_pow hm.ne' _)))).trans_eq
      (mul_pow _ _ _).symm

/-- `f y ^ q ≤ C * (y.length + 1) ^ e` for a constant `C` independent of `y`. -/
private def PowBound (f : List Bool → ℕ) (q e : ℕ) : Prop :=
  ∃ C, ∀ y : List Bool, f y ^ q ≤ C * (y.length + 1) ^ e

private theorem PowBound.mono_exp {f : List Bool → ℕ} {q e₁ e₂ : ℕ}
    (he : e₁ ≤ e₂) (hf : PowBound f q e₁) : PowBound f q e₂ :=
  let ⟨C, hC⟩ := hf
  ⟨C, fun y => (hC y).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos _) he))⟩

private theorem PowBound.of_le_pow {f : List Bool → ℕ} {q d C : ℕ}
    (hf : ∀ y, f y ≤ C * (y.length + 1) ^ d) : PowBound f q (d * q) :=
  ⟨C ^ q, fun y =>
    (Nat.pow_le_pow_left (hf y) q).trans_eq (by rw [mul_pow, ← pow_mul])⟩

private theorem PowBound.add {f g : List Bool → ℕ} {q e₁ e₂ : ℕ}
    (hf : PowBound f q e₁) (hg : PowBound g q e₂) :
    PowBound (fun y => f y + g y) q (max e₁ e₂) := by
  obtain ⟨Cf, hCf⟩ := hf.mono_exp (le_max_left e₁ e₂)
  obtain ⟨Cg, hCg⟩ := hg.mono_exp (le_max_right e₁ e₂)
  refine ⟨2 ^ q * (Cf + Cg), fun y => ?_⟩
  calc (f y + g y) ^ q ≤ 2 ^ q * (f y ^ q + g y ^ q) := add_pow_le_two_pow_mul _ _ q
    _ ≤ 2 ^ q * (Cf * (y.length + 1) ^ max e₁ e₂ + Cg * (y.length + 1) ^ max e₁ e₂) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (hCf y) (hCg y))
    _ = 2 ^ q * (Cf + Cg) * (y.length + 1) ^ max e₁ e₂ := by ring

private theorem PowBound.mul {f g : List Bool → ℕ} {q e₁ e₂ : ℕ}
    (hf : PowBound f q e₁) (hg : PowBound g q e₂) :
    PowBound (fun y => f y * g y) q (e₁ + e₂) := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  refine ⟨Cf * Cg, fun y => ?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul (hCf y) (hCg y)).trans_eq (by rw [Nat.mul_mul_mul_comm, ← pow_add])

private theorem PowBound.double {f : List Bool → ℕ} {q e : ℕ}
    (hf : PowBound f q e) : PowBound f (2 * q) (2 * e) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C ^ 2, fun y => ?_⟩
  calc f y ^ (2 * q) = (f y ^ q) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (C * (y.length + 1) ^ e) ^ 2 := Nat.pow_le_pow_left (hC y) 2
    _ = C ^ 2 * (y.length + 1) ^ (2 * e) := by rw [mul_pow, ← pow_mul, Nat.mul_comm e 2]

private theorem PowBound.sqrt_succ {f : List Bool → ℕ} {q e : ℕ}
    (hf : PowBound f q e) : PowBound (fun y => (f y).sqrt + 1) (2 * q) e := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨(6 ^ q * C + 2 ^ q), fun y => ?_⟩
  have hsq : ((f y).sqrt + 1) ^ 2 ≤ 3 * f y + 1 := by
    have h1 := Nat.sqrt_le (f y)
    have h2 := Nat.sqrt_le_self (f y)
    nlinarith
  have h1le : 1 ≤ (y.length + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc ((f y).sqrt + 1) ^ (2 * q)
      = (((f y).sqrt + 1) ^ 2) ^ q := pow_mul _ 2 q
    _ ≤ (3 * f y + 1) ^ q := Nat.pow_le_pow_left hsq q
    _ ≤ 2 ^ q * ((3 * f y) ^ q + 1 ^ q) := add_pow_le_two_pow_mul _ 1 q
    _ = 6 ^ q * f y ^ q + 2 ^ q := by
        rw [one_pow, mul_pow, mul_add, mul_one, ← mul_assoc, ← mul_pow]; norm_num
    _ ≤ 6 ^ q * (C * (y.length + 1) ^ e) + 2 ^ q * (y.length + 1) ^ e :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hC y)) (Nat.le_mul_of_pos_right _ h1le)
    _ = (6 ^ q * C + 2 ^ q) * (y.length + 1) ^ e := by ring

private theorem PowBound.of_comp_succ {g : ℕ → ℕ} {mF : List Bool → ℕ}
    {q e C cM K₁ k : ℕ}
    (hg : ∀ m, g m ^ q ≤ C * (m + 1) ^ e)
    (hm : ∀ y, mF y + 1 ≤ K₁ * (y.length + 1) ^ k) :
    PowBound (fun y => cM * (g (mF y) + 1)) q (k * e) := by
  refine ⟨(2 * cM) ^ q * (C * K₁ ^ e + 1), fun y => ?_⟩
  have h1 : g (mF y) ^ q ≤ C * K₁ ^ e * (y.length + 1) ^ (k * e) :=
    (hg _).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hm y) e)).trans_eq
      (by rw [mul_pow, ← pow_mul]; ring))
  have h1le : 1 ≤ (y.length + 1) ^ (k * e) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc (cM * (g (mF y) + 1)) ^ q
      = cM ^ q * (g (mF y) + 1) ^ q := mul_pow _ _ _
    _ ≤ cM ^ q * (2 ^ q * (g (mF y) ^ q + 1 ^ q)) :=
        Nat.mul_le_mul_left _ (add_pow_le_two_pow_mul _ 1 q)
    _ = (2 * cM) ^ q * (g (mF y) ^ q + 1) := by
        rw [one_pow, ← mul_assoc, ← mul_pow, Nat.mul_comm cM 2]
    _ ≤ (2 * cM) ^ q * ((C * K₁ ^ e + 1) * (y.length + 1) ^ (k * e)) :=
        Nat.mul_le_mul_left _ (by rw [add_one_mul]; omega)
    _ = (2 * cM) ^ q * (C * K₁ ^ e + 1) * (y.length + 1) ^ (k * e) := by ring

/-! ### Virtual-padding speedup from `NTIME(n) ⊆ TISP(t, s)` -/

/-- **Virtual-padding time–space speedup:** if `NTIME(n) ⊆ TISP(t, s)` with
`t(m) ^ q ≤ C * (m + 1) ^ p` and `s(m) ^ q ≤ C * (m + 1) ^ r` (`q > 0`), then for any `k ≥ 1` and
`a` with `k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a`,
`NTIME((n + 1) ^ k) ⊆ Σ₂TIME((n + 1) ^ a)`. -/
theorem NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP
    {t s : ℕ → ℕ} {p r q k a C : ℕ}
    (hN : NTIME encBits id ⊆ TISP encBits t s)
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r)
    (hq : 0 < q) (hk : 1 ≤ k)
    (ha : k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a) :
    NTIME encBits (fun n => (n + 1) ^ k) ⊆ SigmaTwoTIME encBits (fun n => (n + 1) ^ a) := by
  intro A hA
  obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hA
  let BA : Set (List Bool) := {x | ∃ w : List Bool, w.length = x.length ∧ V (undelimit x, w) = true}
  have hBA_NTIME : BA ∈ NTIME encBits id := by
    have hV' :=
      hV.comp_linear
      ((ComputableInOWithOutput.undelimit' (ComputableInOWithOutput.fst encBits encBits)).prod
      (ComputableInOWithOutput.snd encBits encBits))
    exact setOf_exists_mem_NTIME (t := id) (C := 10) ComputableInOWithOutput.lengthUnary hV'
      fun x w hw => by
      have := length_undelimit_le x
      enc_len [id_eq] at hw ⊢
  obtain ⟨cM, ⟨numTapes, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp (hN hBA_NTIME)
  let padLen (y : List Bool) : ℕ := c * (y.length + 1) ^ k + c
  let ι (y : List Bool) : List Bool := delimit y ++ List.replicate (padLen y) false
  have hιLen (y : List Bool) : (ι y).length = (delimit y).length + padLen y := by
    simp only [ι, List.length_append, List.length_replicate]
  have hmem_iff (y : List Bool) : ι y ∈ BA ↔ y ∈ A := by
    simp only [BA, Set.mem_ofPred_eq, ι, undelimit_delimit_append]
    exact (hc y _ (by enc_len [padLen])).symm
  have hind (y : List Bool) : indicator BA (ι y) = indicator A y := by
    by_cases hy : y ∈ A <;> simp [indicator, hy, hmem_iff y]
  rw [show A = {y | indicator A y = true} from Set.ext (indicator_eq_iff.mp rfl)]
  let Kι : ℕ := 2 * c + 3
  have hι_le (y : List Bool) : (ι y).length + 1 ≤ Kι * (y.length + 1) ^ k := by
    rw [hιLen, length_delimit]
    have h1 : y.length + 1 ≤ (y.length + 1) ^ k := Nat.le_self_pow (by omega) _
    have h2 := Nat.mul_le_mul_left c (Nat.one_le_pow k (y.length + 1) (Nat.succ_pos _))
    dsimp only [padLen, Kι]
    rw [Nat.add_mul, Nat.two_mul c, Nat.add_mul]
    linarith
  let P (y : List Bool) : VPadParam :=
    ((delimit y).map eBit, ((delimit y).length, (delimit y).length + padLen y))
  let D_sz : ℕ := 2 * Kι + k + 2
  have hι_sz (y : List Bool) : ((ι y).length + 1).size + 1 ≤ D_sz * (y.length.size + 1) :=
    (Nat.add_le_add_right
      (Nat.size_le_size ((hι_le y).trans (Nat.le_add_right _ _))) 1).trans
      (size_mul_pow_add_le Kι k y.length)
  have hpos_sz (y : List Bool) (pos : ℕ) (hpos : pos ≤ (ι y).length + 1) :
      (encNat pos).length + 1 ≤ D_sz * (y.length.size + 1) := by
    rw [length_encNat_eq_size]
    exact (Nat.add_le_add_right (Nat.size_le_size hpos) 1).trans (hι_sz y)
  have hpos_lin (y : List Bool) (pos : ℕ) (hpos : pos ≤ (ι y).length + 1) :
      (encNat pos).length ≤ 8 * D_sz * (y.length + 1) :=
    ((Nat.le_succ _).trans ((hpos_sz y pos hpos).trans (Nat.mul_le_mul_left D_sz
      ((Nat.le_self_pow two_ne_zero _).trans (size_succ_sq_le_linear _))))).trans_eq (by ring)
  have hP_len (y : List Bool) :
      (encVPadParam (P y)).length ≤ (16 + 32 * D_sz) * (y.length + 1) := by
    have h1 := length_encList_map_eBit_le (delimit y)
    have h2 : (encNat (delimit y).length).length ≤ (delimit y).length := by
      rw [length_encNat_eq_size]
      exact Nat.size_le_self _
    have h3 := hpos_lin y ((delimit y).length + padLen y) (by rw [← hιLen]; omega)
    have hfr := length_delimit y
    simp only [encVPadParam, P, length_encProd]
    linarith
  let KL : ℕ := 48 * D_sz ^ 2 + 160 * D_sz + 80
  let L (y : List Bool) : ℕ := KL * (y.length + 1) ^ 2
  have hL_bound (y : List Bool) (pos : ℕ) (hpos : pos ≤ (ι y).length + 1) :
      (((encList encUnary (P y).1).length + 1) * ((encNat pos).length + 1) ^ 2 +
        (encProd encVPadParam encNat (P y, pos)).length) +
        (encProd encVPadParam encNat (P y, pos)).length ≤ L y := by
    have h1 := length_encList_map_eBit_le (delimit y)
    rw [length_delimit] at h1
    have hprod : ((encList encUnary (P y).1).length + 1) * ((encNat pos).length + 1) ^ 2 ≤
        48 * D_sz ^ 2 * (y.length + 1) ^ 2 :=
      (Nat.mul_le_mul (show (encList encUnary (P y).1).length + 1 ≤ 6 * (y.length + 1) by
          dsimp only [P]; linarith)
        (sq_le_eight_mul_of_le_mul_size_succ (hpos_sz y pos hpos))).trans_eq (by ring)
    have hPl := hP_len y
    have hpl := hpos_lin y pos hpos
    have hlin_sq : 4 * (encVPadParam (P y)).length + 2 + 2 * (encNat pos).length ≤
        (160 * D_sz + 80) * (y.length + 1) ^ 2 :=
      (show 4 * (encVPadParam (P y)).length + 2 + 2 * (encNat pos).length ≤
          (160 * D_sz + 80) * (y.length + 1) by nlinarith).trans
        (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _))
    rw [length_encProd]
    dsimp only [L, KL]
    linarith
  refine mem_SigmaTwoTIME_of_virtualRun (ι := ι) (g := indicator A) (M := M)
    (T := fun y => cM * (t (ι y).length + 1)) (S := fun y => cM * (s (ι y).length + 1))
    (fun y => by rw [← hind y]; exact hM (ι y)) (vPadParam_inO c k) vPadLook_inO
    (fun y pos _ => vPadLook_eq_inputSymbol y (padLen y) pos)
    (L := L) hL_bound ?_
  have hT_pow : PowBound (fun y => cM * (t (ι y).length + 1)) q (k * p) :=
    PowBound.of_comp_succ ht hι_le
  have hS_pow : PowBound (fun y => cM * (s (ι y).length + 1)) q (k * r) :=
    PowBound.of_comp_succ hs hι_le
  have ⟨M_T, hT_crude⟩ := hT_pow
  have hT_lin (y : List Bool) : cM * (t (ι y).length + 1) ≤ (M_T + 1) * (y.length + 1) ^ (k * p) :=
    le_of_pow_le_mul_pow hq <|
      (hT_crude y).trans (Nat.mul_le_mul_left M_T (Nat.le_self_pow hq.ne' _))
  have hother : PowBound (fun y => (encVPadParam (P y)).length + L y +
        ((ι y).length.size + 1) ^ 2 + ((cM * (t (ι y).length + 1)).size + 1) ^ 2)
      (2 * q) (2 * (2 * q)) := by
    let D_T : ℕ := 2 * (M_T + 1) + k * p + 2
    refine PowBound.of_le_pow (C := (16 + 32 * D_sz) + KL + 8 * D_sz ^ 2 + 8 * D_T ^ 2) fun y => ?_
    have hT_sq : ((cM * (t (ι y).length + 1)).size + 1) ^ 2 ≤ 8 * D_T ^ 2 * (y.length + 1) :=
      sq_le_eight_mul_of_le_mul_size_succ <|
        (Nat.add_le_add_right (Nat.size_le_size ((hT_lin y).trans (Nat.le_add_right _ _)))
          1).trans (size_mul_pow_add_le (M_T + 1) (k * p) y.length)
    have hm_sq : ((ι y).length.size + 1) ^ 2 ≤ 8 * D_sz ^ 2 * (y.length + 1) :=
      sq_le_eight_mul_of_le_mul_size_succ <|
        (Nat.add_le_add_right (Nat.size_le_size (Nat.le_succ _)) 1).trans (hι_sz y)
    have hsq : y.length + 1 ≤ (y.length + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    have hPl := hP_len y
    dsimp only [L]
    nlinarith
  have hW : PowBound (fun y => cM * (s (ι y).length + 1) + ((encVPadParam (P y)).length + L y +
        ((ι y).length.size + 1) ^ 2 + ((cM * (t (ι y).length + 1)).size + 1) ^ 2))
      (2 * q) (2 * max (k * r) (2 * q)) := by
    simpa only [Nat.mul_max_mul_left] using hS_pow.double.add hother
  obtain ⟨K_p, hK_p⟩ := (hT_pow.sqrt_succ.mul hW).mono_exp ha
  refine ⟨K_p + 1, fun y => ?_⟩
  have hprod : ((Nat.sqrt (cM * (t (ι y).length + 1)) + 1) *
      (cM * (s (ι y).length + 1) + (encVPadParam (P y)).length + L y +
        ((ι y).length.size + 1) ^ 2 + ((cM * (t (ι y).length + 1)).size + 1) ^ 2)) ^ (2 * q) ≤
      K_p * ((y.length + 1) ^ a) ^ (2 * q) := by
    simpa only [Nat.add_assoc, ← pow_mul, Nat.mul_comm a (2 * q)] using hK_p y
  simp only [encBits_apply]
  exact (le_of_pow_le_mul_pow (by omega : 0 < 2 * q) hprod).trans (Nat.le_add_right _ _)

/-! ### Master polynomial time–space lower bound for `NTIME(n)` -/

/-- **A speedup rules out a fast deterministic simulation.** Let `t(n) ^ q ≤ C (n + 1) ^ u` with
`q ≤ u` and `u (p + 2 r) < 2 q ^ 2`, and let nondeterministic time `O(n ^ (2 q m))` be in
`Σ₂TIME(n ^ (m p + 2 m r + D))` for every `m > 0`. Then nondeterministic linear time is not in
`DTIME t`: under such a simulation the slowdown brings the `Σ₂` machine back to nondeterministic
time with a smaller exponent, against the nondeterministic time hierarchy. -/
theorem NTIME_id_not_subset_DTIME_of_speedup {t : ℕ → ℕ} {p r q u C D : ℕ}
    (ht : ∀ n, t n ^ q ≤ C * (n + 1) ^ u) (hqu : q ≤ u) (hgap : u * (p + 2 * r) < 2 * q ^ 2)
    (speedup : ∀ m, 0 < m → NTIME encBits (fun n => (n + 1) ^ (2 * q * m)) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ (m * p + 2 * m * r + D))) :
    ¬ NTIME encBits id ⊆ DTIME encBits t := by
  intro hN
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hgap
  obtain ⟨m, hm⟩ : ∃ m, m = (D + 1) * u + q := ⟨_, rfl⟩
  have hm0 : 0 < m := by omega
  obtain ⟨a, ha⟩ : ∃ a, a = m * p + 2 * m * r + (D + 1) := ⟨_, rfl⟩
  -- the room that the strict inequality leaves, for this choice of `m`
  have hroom : a * u + q ≤ 2 * q * m * q := by
    have h1 := Nat.mul_le_mul_left m (show u * (p + 2 * r) + 1 ≤ 2 * q ^ 2 by omega)
    have h2 : a * u + q = m * (u * (p + 2 * r) + 1) := by
      rw [ha, hm]
      ring
    have h3 : 2 * q * m * q = m * (2 * q ^ 2) := by ring
    omega
  have hbound : a * u ≤ (2 * q * m - 1) * q := by
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hab : a ≤ 2 * q * m - 1 :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left a hqu).trans hbound) hq
  have ha1 : 1 ≤ a := by omega
  have hlt : 2 * q * m - 1 < 2 * q * m := by
    have := Nat.mul_pos (Nat.mul_pos Nat.two_pos hq) hm0
    omega
  exact (NTIME_succ_pow_ssubset_NTIME_succ_pow (ha1.trans hab) hlt).2 <|
    (speedup m hm0).trans <| (SigmaTwoTIME_mono fun n =>
      Nat.pow_le_pow_right (Nat.succ_pos n) (show m * p + 2 * m * r + D ≤ a by omega)).trans
      (SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow hN ht hq ha1 hab hbound)

/-- **Master polynomial `MultiTapeTM` time–space lower bound for `NTIME(n)`**
(sequential single-head read-only `MultiTapeTM` specialization after [Fortnow2000],
[LiptonViglas1999], and [AroraBarak09], §5.4, which work on random-access machines; see module
doc for the sequential `MultiTapeTM` vs. random-access scope caveat):
if `t(m) ^ q ≤ C * (m + 1) ^ p` and `s(m) ^ q ≤ C * (m + 1) ^ r` satisfy
`p + 2 * r < 2 * q` and `p * (p + 2 * r) < 2 * q ^ 2`, then
`NTIME encBits id ⊄ TISP encBits t s`. -/
theorem NTIME_id_not_subset_TISP_of_mul_add_lt {t s : ℕ → ℕ} {p r q C : ℕ}
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r)
    (hlin : p + 2 * r < 2 * q) (hquad : p * (p + 2 * r) < 2 * q ^ 2) :
    ¬ NTIME encBits id ⊆ TISP encBits t s := by
  intro hN
  have hq : 0 < q := by omega
  have hgap : max p q * (p + 2 * r) < 2 * q ^ 2 := by
    rcases le_total p q with h | h
    · rw [max_eq_right h, show 2 * q ^ 2 = q * (2 * q) by ring]
      exact Nat.mul_lt_mul_of_pos_left hlin hq
    · rwa [max_eq_left h]
  refine NTIME_id_not_subset_DTIME_of_speedup (u := max p q) (D := 2)
    (fun m => (ht m).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left p q))))
    (le_max_right p q) hgap (fun m hm => ?_) (hN.trans TISP_subset_DTIME)
  refine NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP hN ht hs hq
    (Nat.mul_pos (Nat.mul_pos Nat.two_pos hq) hm) ?_
  have h1 := max_le_add_of_nonneg (Nat.zero_le (2 * q * m * r)) (Nat.zero_le (2 * q))
  have h2 : 2 * q * (m * p + 2 * m * r + 2) =
      2 * q * m * p + 2 * (2 * q * m * r) + 2 * (2 * q) := by ring
  omega

/-! ### Real-exponent, Arora–Barak §5.4 (`n^{1.2}, n^{0.2}`), and Lipton–Viglas bounds -/

/-- For `α ≤ 0`, `⌊n ^ α⌋₊ ≤ 1` for every natural `n`. -/
theorem floor_rpow_le_one_of_nonpos {α : ℝ} (hα : α ≤ 0) (n : ℕ) :
    ⌊(n : ℝ) ^ α⌋₊ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases eq_or_lt_of_le hα with rfl | hlt
    · simp
    · simp [Real.zero_rpow hlt.ne]
  · refine Nat.floor_le_of_le ?_
    simpa only [Nat.cast_one] using
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hα).trans_eq (Real.rpow_zero _)

/-- For `α * q ≤ p`, `⌊n ^ α⌋₊ ^ q ≤ (n + 1) ^ p`. -/
theorem floor_rpow_pow_le_succ_pow {α : ℝ} {p q : ℕ}
    (hα : α * q ≤ p) (n : ℕ) :
    ⌊(n : ℝ) ^ α⌋₊ ^ q ≤ (n + 1) ^ p := by
  rcases le_or_gt α 0 with hα0 | hα0
  · exact ((Nat.pow_le_pow_left (floor_rpow_le_one_of_nonpos hα0 n) q).trans_eq
      (one_pow q)).trans (Nat.one_le_pow _ _ (Nat.succ_pos n))
  · have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hfloor : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ α :=
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) α)).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) hα0.le)
    have hreal : ((⌊(n : ℝ) ^ α⌋₊ ^ q : ℕ) : ℝ) ≤ (((n + 1) ^ p : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow]
      calc (⌊(n : ℝ) ^ α⌋₊ : ℝ) ^ q
          ≤ (((n + 1 : ℕ) : ℝ) ^ α) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor q
        _ = ((n + 1 : ℕ) : ℝ) ^ (α * (q : ℝ)) := by
            rw [← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ α) q, ← Real.rpow_mul (by positivity)]
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ p := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 hα
    exact_mod_cast hreal

/-- Rational upper-approximation for `α + 2 * β < 2 ∧ α * (α + 2 * β) < 2`. -/
theorem exists_rat_of_mul_add_lt_two {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hlin : α + 2 * β < 2) (hquad : α * (α + 2 * β) < 2) :
    ∃ p r q : ℕ, 0 < q ∧ α * q ≤ p ∧ β * q ≤ r ∧ p + 2 * r < 2 * q ∧
      p * (p + 2 * r) < 2 * q ^ 2 := by
  let g1 : ℝ := 2 - (α + 2 * β)
  let g2 : ℝ := 2 - α * (α + 2 * β)
  let δ : ℝ := min (min (g1 / 4) 1) (g2 / (4 * α + 2 * β + 4))
  have hden : 0 < 4 * α + 2 * β + 4 := by linarith
  have hδ_pos : 0 < δ := lt_min (lt_min (div_pos (sub_pos.mpr hlin) (by norm_num)) one_pos)
    (div_pos (sub_pos.mpr hquad) hden)
  obtain ⟨q, hqR⟩ := exists_nat_gt (1 / δ)
  have hqR_pos : (0 : ℝ) < q := lt_trans (one_div_pos.mpr hδ_pos) hqR
  have hq_pos : 0 < q := by exact_mod_cast hqR_pos
  have h1_lt : 1 < δ * q := by
    have := (div_lt_iff₀ hδ_pos).mp hqR; linarith [mul_comm (q : ℝ) δ]
  let p : ℕ := ⌊α * q⌋₊ + 1
  let r : ℕ := ⌊β * q⌋₊ + 1
  have hp_ge : α * q ≤ p := mod_cast (Nat.lt_floor_add_one (α * q)).le
  have hr_ge : β * q ≤ r := mod_cast (Nat.lt_floor_add_one (β * q)).le
  have hp_div : (p : ℝ) / q ≤ α + δ := (div_le_iff₀ hqR_pos).2 (by
    dsimp only [p]; cast_linarith [Nat.floor_le (by positivity : 0 ≤ α * q)])
  have hr_div : (r : ℝ) / q ≤ β + δ := (div_le_iff₀ hqR_pos).2 (by
    dsimp only [r]; cast_linarith [Nat.floor_le (by positivity : 0 ≤ β * q)])
  have hδ1 : δ ≤ g1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ * (4 * α + 2 * β + 4) ≤ g2 := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hlin_nat : p + 2 * r < 2 * q := by
    suffices ((p + 2 * r : ℕ) : ℝ) < ((2 * q : ℕ) : ℝ) from mod_cast this
    push_cast
    refine (div_lt_iff₀ hqR_pos).mp ?_
    rw [show ((p : ℝ) + 2 * (r : ℝ)) / q = (p : ℝ) / q + 2 * ((r : ℝ) / q) by ring]
    dsimp only [g1] at hδ1; linarith
  have hquad_nat : p * (p + 2 * r) < 2 * q ^ 2 := by
    suffices ((p * (p + 2 * r) : ℕ) : ℝ) < ((2 * q ^ 2 : ℕ) : ℝ) from mod_cast this
    push_cast
    have hmul : ((p : ℝ) / q) * ((p : ℝ) / q + 2 * ((r : ℝ) / q)) < 2 := by
      have hbound : ((p : ℝ) / q) * ((p : ℝ) / q + 2 * ((r : ℝ) / q)) ≤
          (α + δ) * (α + 2 * β + 3 * δ) :=
        mul_le_mul hp_div (by linarith) (by positivity) (by linarith)
      have hδ_sq : δ * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le hδ_one
      have hexp : (α + δ) * (α + 2 * β + 3 * δ) =
          α * (α + 2 * β) + δ * (4 * α + 2 * β + 4) + 3 * (δ * δ) - 4 * δ := by ring
      dsimp only [g2] at hδ2; linarith
    have hrew : ((p : ℝ) * ((p : ℝ) + 2 * (r : ℝ))) / (q : ℝ) ^ 2 =
        ((p : ℝ) / q) * ((p : ℝ) / q + 2 * ((r : ℝ) / q)) := by field_simp
    exact (div_lt_iff₀ (by positivity : 0 < (q : ℝ) ^ 2)).mp (hrew.symm ▸ hmul)
  exact ⟨p, r, q, hq_pos, hp_ge, hr_ge, hlin_nat, hquad_nat⟩

/-- Small polynomial space exponent `δ > 0` placing `(√2 - ε, δ)` inside `α * (α + 2 * δ) < 2`. -/
theorem exists_delta_sqrt_two_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (Real.sqrt 2 - ε) + 2 * δ < 2 ∧
      (Real.sqrt 2 - ε) * ((Real.sqrt 2 - ε) + 2 * δ) < 2 := by
  set α : ℝ := Real.sqrt 2 - ε
  rcases le_or_gt α 0 with hα0 | hα0
  · refine ⟨(1 - α) / 2, by linarith, by linarith, ?_⟩
    rw [show α + 2 * ((1 - α) / 2) = 1 by ring, mul_one]
    linarith
  · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_lt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hα_lt_sqrt : α < Real.sqrt 2 := by dsimp only [α]; linarith
    have hα_lt2 : α < 2 := hα_lt_sqrt.trans hsqrt_lt2
    have hα_sq_lt2 : α ^ 2 < 2 := by rw [← hsq2]; exact sq_lt_sq' (by linarith) hα_lt_sqrt
    let δ : ℝ := min ((2 - α) / 4) ((2 - α ^ 2) / (4 * α))
    have hδ : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have hδ1 : δ ≤ (2 - α) / 4 := min_le_left _ _
    have h2αδ : 2 * α * δ ≤ (2 - α ^ 2) / 2 := by
      have h := (le_div_iff₀ (by linarith : 0 < 4 * α)).mp (min_le_right _ _ : δ ≤ _)
      linarith
    have hexp : α * (α + 2 * δ) = α ^ 2 + 2 * α * δ := by ring
    exact ⟨δ, hδ, by linarith, by linarith⟩

/-- Polylogarithmic space `(⌊log₂ n⌋ + 1) ^ d` lies inside `⌊n ^ δ⌋₊` space for every `δ > 0`. -/
theorem TISP_polylog_subset_rpow {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ}
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    TISP enc t (fun n => (Nat.log2 n + 1) ^ d) ⊆ TISP enc t (fun n => ⌊(n : ℝ) ^ δ⌋₊) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 d one_pos hδ
  let C : ℕ := (Nat.log2 N₀ + 1) ^ d + 1
  have hC1 : 1 ≤ C := by dsimp only [C]; omega
  refine TISP_mono_of_le_mul_add (C := C)
    (fun n => (Nat.le_mul_of_pos_left _ hC1).trans (Nat.le_add_right _ _)) (fun n => ?_)
  by_cases hn : N₀ ≤ n
  · have hreal : (((Nat.log2 n + 1) ^ d : ℕ) : ℝ) ≤ (n : ℝ) ^ δ := by
      have h := hN₀ n hn
      simp only [add_zero, one_mul] at h
      rw [Nat.log2_eq_log_two]; exact_mod_cast h
    exact (Nat.le_floor hreal).trans ((Nat.le_mul_of_pos_left _ hC1).trans (Nat.le_add_right _ _))
  · have hlog : Nat.log2 n ≤ Nat.log2 N₀ := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    have hpow := Nat.pow_le_pow_left (by omega : Nat.log2 n + 1 ≤ Nat.log2 N₀ + 1) d
    dsimp only [C]; omega

/-- Real exponents of the region reduce to rational ones: time `n ^ α` with space `n ^ β` lies
within bounds `t`, `s` whose exponents `p / q`, `r / q` are rationals of the same region. -/
theorem exists_nat_bounds_of_rpow {α β : ℝ} (hβ : 0 ≤ β) (hlin : α + 2 * β < 2)
    (hquad : α * (α + 2 * β) < 2) :
    ∃ (t s : ℕ → ℕ) (p r q : ℕ), (∀ m, t m ^ q ≤ 1 * (m + 1) ^ p) ∧
      (∀ m, s m ^ q ≤ 1 * (m + 1) ^ r) ∧ 0 < q ∧ p + 2 * r < 2 * q ∧
      p * (p + 2 * r) < 2 * q ^ 2 ∧ ∀ {γ : Type} (enc : γ ↪ List Bool),
        TISP enc (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) ⊆ TISP enc t s := by
  rcases le_or_gt α 0 with hα | hα
  · refine ⟨fun _ => 1, fun _ => 1, 0, 0, 1, fun _ => by simp, fun _ => by simp, by decide,
      by decide, by decide, fun _ => ?_⟩
    exact (TISP_subset_DTIME.trans (DTIME_mono (floor_rpow_le_one_of_nonpos hα))).trans
      DTIME_subset_TISP
  · obtain ⟨p, r, q, hq, hp, hr, hlin', hquad'⟩ := exists_rat_of_mul_add_lt_two hα.le hβ hlin hquad
    exact ⟨fun n => ⌊(n : ℝ) ^ α⌋₊, fun n => ⌊(n : ℝ) ^ β⌋₊, p, r, q,
      fun m => (floor_rpow_pow_le_succ_pow hp m).trans_eq (Nat.one_mul _).symm,
      fun m => (floor_rpow_pow_le_succ_pow hr m).trans_eq (Nat.one_mul _).symm,
      hq, hlin', hquad', fun _ => subset_rfl⟩

/-- **Real-exponent sequential `MultiTapeTM` time–space lower bound for `NTIME(n)`:** for `0 ≤ β`,
`α + 2 * β < 2`, and `α * (α + 2 * β) < 2`,
`NTIME encBits id ⊄ TISP encBits (⌊n ^ α⌋₊) (⌊n ^ β⌋₊)` on sequential single-head read-only binary
multi-tape Turing machines (not the random-access TM model, which remains open in #2896; on
sequential multi-tape TMs, Cobham's crossing-sequence argument already yields `T · S = Ω(n²)` even
for `DTIME(n)`). -/
theorem NTIME_id_not_subset_TISP_rpow {α β : ℝ} (hβ : 0 ≤ β)
    (hlin : α + 2 * β < 2) (hquad : α * (α + 2 * β) < 2) :
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) := by
  obtain ⟨t, s, p, r, q, ht, hs, _, hlin', hquad', hsub⟩ :=
    exists_nat_bounds_of_rpow hβ hlin hquad
  exact fun hN => NTIME_id_not_subset_TISP_of_mul_add_lt ht hs hlin' hquad' (hN.trans (hsub _))

/-- Intermediate sequential `MultiTapeTM` step, not the random-access TM lower bound of
[AroraBarak09] §5.4 / [Fortnow2000] (which remains open in #2896). Because `Cslib.Complexity.TISP`
models sequential single-head read-only binary multi-tape Turing machines, Cobham's
crossing-sequence argument already gives `T · S = Ω(n²)` even for `DTIME(n) ⊆ NTIME(n)`, strictly
subsuming `n^{6/5} · n^{1/5} = n^{7/5}`. Instantiates the alternation-trading bound
`NTIME_id_not_subset_TISP_rpow` at `(6/5, 1/5)` on sequential `MultiTapeTM` (after [AroraBarak09],
§5.4; [Fortnow2000]). -/
theorem NTIME_id_not_subset_TISP_sequentialMultiTape_six_fifths :
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ (6 / 5 : ℝ)⌋₊) (fun n => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊) :=
  NTIME_id_not_subset_TISP_rpow (by norm_num) (by norm_num) (by norm_num)

/-- Intermediate sequential `MultiTapeTM` step, not the random-access TM lower bound of
[LiptonViglas1999] (which remains open in #2896). Because `Cslib.Complexity.TISP` models
sequential single-head read-only binary multi-tape Turing machines, Cobham's crossing-sequence
argument already gives `T · S = Ω(n²)` even for `DTIME(n) ⊆ NTIME(n)`, strictly subsuming
`n^{√2 - ε} · n^δ`. Instantiates the alternation-trading bound `NTIME_id_not_subset_TISP_rpow` in
the sequential `MultiTapeTM` model (polynomial space, after [LiptonViglas1999]): for every `ε > 0`,
some `δ > 0` satisfies `NTIME(n) ⊄ TISP(n^{√2 - ε}, n^δ)`. -/
theorem NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ¬ NTIME encBits id ⊆
        TISP encBits (fun n => ⌊(n : ℝ) ^ (Real.sqrt 2 - ε)⌋₊) (fun n => ⌊(n : ℝ) ^ δ⌋₊) := by
  obtain ⟨δ, hδ, hlin, hquad⟩ := exists_delta_sqrt_two_sub hε
  exact ⟨δ, hδ, NTIME_id_not_subset_TISP_rpow hδ.le hlin hquad⟩

/-- Intermediate sequential `MultiTapeTM` step, not the random-access TM lower bound of
[LiptonViglas1999] (which remains open in #2896). Because `Cslib.Complexity.TISP` models
sequential single-head read-only binary multi-tape Turing machines, Cobham's crossing-sequence
argument already gives `T · S = Ω(n²)` even for `DTIME(n) ⊆ NTIME(n)`. Instantiates
`NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub` for polylogarithmic space (after
[LiptonViglas1999]): for every `ε > 0` and `d : ℕ`,
`NTIME(n) ⊄ TISP(n^{√2 - ε}, (⌊log₂ n⌋ + 1) ^ d)`. -/
theorem NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub_polylog {ε : ℝ} (hε : 0 < ε)
    (d : ℕ) :
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ (Real.sqrt 2 - ε)⌋₊)
        (fun n => (Nat.log2 n + 1) ^ d) := by
  obtain ⟨δ, hδ, hnot⟩ := NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub hε
  exact fun hN => hnot (hN.trans (TISP_polylog_subset_rpow hδ d))

end Cslib.Complexity
