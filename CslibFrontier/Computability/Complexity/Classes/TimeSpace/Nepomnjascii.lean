/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Alternation
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Alternation.GuessVerify
import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WindowedSpeedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TakeDropUnary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.LookupRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# `Σ_k TIME` and Nepomnjascii's theorem (`TISP(n ^ k, n ^ (1 - ε)) ⊆ Σ_c TIME(n)`)

Defines the constant-alternation time classes `SigmaKTIME k enc t` and `PiKTIME k enc t` using
`Cslib.Complexity.Alternation` (extending `Cslib.Complexity.SigmaTwoTIME` to arbitrary `k : ℕ`),
bridges `SigmaKTIME k enc id` to native alternating multitape Turing machines
(`Cslib.Complexity.ATIME enc id`), and proves Nepomnjascii's theorem ([Nepomnjascii1970];
[FortnowVanMelkebeek2000]):

* For any deterministic time–space bound `t n ≤ C * (n + 1) ^ k` and `s n ^ q ≤ C * (n + 1) ^ r`
  with `r < q`, recursive `m`-ary block splitting with branching factor
  `m(n) = ⌊(n + 1) ^ ((q - r) / (2 * q))⌋ + 1` reduces the simulation time from `T(n)` to single
  steps in `D = 2 * q * k + 2 * q + 2` alternating rounds while keeping each existential block
  length `O(m(n) * (s n + log n + 1)) = O(n)` and checking each leaf single-step transition in
  strictly linear time `O(n)` via `ComputableInOWithOutput.natToUnary` input lookup.
* Consequently, for every `k : ℕ` and real `ε > 0`, there exists a constant `c : ℕ` such that
  `TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆ SigmaKTIME c encBits id`
  and hence also `⊆ ATIME encBits id`.

## Main definitions

* `Cslib.Complexity.SigmaKTIME`, `Cslib.Complexity.PiKTIME`: `k`-quantifier alternating time
  classes starting existentially / universally.

## Main results

* `Cslib.Complexity.SigmaKTIME_zero`, `Cslib.Complexity.PiKTIME_zero`,
  `Cslib.Complexity.compl_mem_PiKTIME_iff`, `Cslib.Complexity.SigmaKTIME_mono_of_le_mul_add`,
  `Cslib.Complexity.SigmaKTIME_two_eq_SigmaTwoTIME`,
  `Cslib.Complexity.mem_SigmaP_of_mem_SigmaKTIME`,
  `Cslib.Complexity.mem_SigmaKTIME_of_honest_time_le`: structural properties and honest-time
  verifier certification for `SigmaKTIME`.
* `Cslib.Complexity.SigmaKTIME_id_subset_ATIME`: linear-time `Σ_k TIME(n)` lies in native
  `ATIME(n)`.
* `Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_rpow`: rational-exponent Nepomnjascii theorem.
* `Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_sublinear_space`,
  `Cslib.Complexity.TISP_subset_ATIME_linear_of_sublinear_space`: Nepomnjascii's theorem for
  `TISP((n + 1) ^ k, ⌊n ^ (1 - ε)⌋₊)`.

## References

* [V. A. Nepomnjascii, *Rudimentary predicates and Turing calculations*][Nepomnjascii1970]
* [L. Fortnow, D. van Melkebeek, *Time-Space Tradeoffs for Nondeterministic
  Computation*][FortnowVanMelkebeek2000]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (bitsEq linPair linAppend)

/-! ### Part 1: `k`-quantifier alternating time classes `SigmaKTIME` and `PiKTIME` -/

variable {α : Type} {enc : α ↪ List Bool}

/-- **`k`-quantifier alternating time** `Σ_k TIME(t)` (starting existentially):
at `k = 0`, this is deterministic time `DTIME enc t`; for `k ≥ 1`, the problems `A` with a verifier
`V : α × List Bool → Bool` computable in linear time and space on encoded pairs `(a, w)` and a
threshold `c` such that for every block length `L ≥ c * t (enc a).length + c`, `a ∈ A` iff
`Alternation true (List.replicate k L)` holds on `fun w => V (a, w) = true`.

As in `Cslib.Complexity.SigmaTwoTIME`, for `k ≥ 1` the verifier always reads the encoded instance
in linear time, so this matches native alternating time `O(t n)` in the standard regime `t n ≥ n`;
below linear time (`t = o(n)`), `Σ_k TIME(t)` at `k ≥ 1` still allows linear-time verification on
the instance. -/
def SigmaKTIME (k : ℕ) (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  match k with
  | 0 => DTIME enc t
  | k + 1 =>
    {A | ∃ (V : α × List Bool → Bool) (c : ℕ),
      ComputableInOWithOutput V (encProd enc encBits) encBool
        (fun x => (encProd enc encBits x).length)
        (fun x => (encProd enc encBits x).length) ∧
      ∀ a L, c * t (enc a).length + c ≤ L →
        (a ∈ A ↔ Alternation true (List.replicate (k + 1) L) fun w => V (a, w) = true)}

/-- **`k`-quantifier alternating time** `Π_k TIME(t)` (starting universally):
at `k = 0`, this is deterministic time `DTIME enc t`; for `k ≥ 1`, dual to `SigmaKTIME k enc t`
with the first quantifier universal (with the same `t n ≥ n` linear-input-scan convention as
`SigmaKTIME` and `SigmaTwoTIME`). -/
def PiKTIME (k : ℕ) (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  match k with
  | 0 => DTIME enc t
  | k + 1 =>
    {A | ∃ (V : α × List Bool → Bool) (c : ℕ),
      ComputableInOWithOutput V (encProd enc encBits) encBool
        (fun x => (encProd enc encBits x).length)
        (fun x => (encProd enc encBits x).length) ∧
      ∀ a L, c * t (enc a).length + c ≤ L →
        (a ∈ A ↔ Alternation false (List.replicate (k + 1) L) fun w => V (a, w) = true)}

/-- At `k = 0`, `Σ_0 TIME(t)` is deterministic time `DTIME enc t`. -/
theorem SigmaKTIME_zero {t : ℕ → ℕ} : SigmaKTIME 0 enc t = DTIME enc t := by
  unfold SigmaKTIME
  rfl

/-- At `k = 0`, `Π_0 TIME(t)` is deterministic time `DTIME enc t`. -/
theorem PiKTIME_zero {t : ℕ → ℕ} : PiKTIME 0 enc t = DTIME enc t := by
  unfold PiKTIME
  rfl

theorem mem_SigmaKTIME_iff {k : ℕ} (hk : 0 < k) {A : Set α} {t : ℕ → ℕ} :
    A ∈ SigmaKTIME k enc t ↔
      ∃ (V : α × List Bool → Bool) (c : ℕ),
        ComputableInOWithOutput V (encProd enc encBits) encBool
          (fun x => (encProd enc encBits x).length)
          (fun x => (encProd enc encBits x).length) ∧
        ∀ a L, c * t (enc a).length + c ≤ L →
          (a ∈ A ↔ Alternation true (List.replicate k L) fun w => V (a, w) = true) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact Iff.rfl

theorem mem_PiKTIME_iff {k : ℕ} (hk : 0 < k) {A : Set α} {t : ℕ → ℕ} :
    A ∈ PiKTIME k enc t ↔
      ∃ (V : α × List Bool → Bool) (c : ℕ),
        ComputableInOWithOutput V (encProd enc encBits) encBool
          (fun x => (encProd enc encBits x).length)
          (fun x => (encProd enc encBits x).length) ∧
        ∀ a L, c * t (enc a).length + c ≤ L →
          (a ∈ A ↔ Alternation false (List.replicate k L) fun w => V (a, w) = true) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact Iff.rfl

/-- `Σ_k TIME` absorbs constant factors in the time bound. -/
theorem SigmaKTIME_mono_of_le_mul_add {k : ℕ} {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : SigmaKTIME k enc t₁ ⊆ SigmaKTIME k enc t₂ := by
  cases k with
  | zero => exact DTIME_mono_of_le_mul_add h
  | succ k =>
    rintro A ⟨V, c, hV, hA⟩
    refine ⟨V, c * C + c, hV, fun a L hL => hA a L ?_⟩
    have := Nat.mul_le_mul_left c (h (enc a).length)
    rw [Nat.mul_add, ← Nat.mul_assoc] at this
    rw [Nat.add_mul] at hL
    omega

/-- `Σ_k TIME` is monotone in the time bound. -/
theorem SigmaKTIME_mono {k : ℕ} {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    SigmaKTIME k enc t₁ ⊆ SigmaKTIME k enc t₂ :=
  SigmaKTIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- Complement duality: `Aᶜ ∈ Π_k TIME(t) ↔ A ∈ Σ_k TIME(t)`. -/
theorem compl_mem_PiKTIME_iff {k : ℕ} {A : Set α} {t : ℕ → ℕ} :
    Aᶜ ∈ PiKTIME k enc t ↔ A ∈ SigmaKTIME k enc t := by
  cases k with
  | zero =>
    rw [PiKTIME_zero, SigmaKTIME_zero]
    exact ⟨fun h => by simpa only [compl_compl] using compl_mem_DTIME h, compl_mem_DTIME⟩
  | succ k =>
    constructor
    · rintro ⟨V, c, hV, hA⟩
      refine ⟨fun x => !V x, c, hV.not', fun a L hL => ?_⟩
      have h1 := hA a L hL
      rw [Set.mem_compl_iff] at h1
      rw [← not_iff_not, h1, not_alternation]
      exact alternation_congr fun w => by cases h : V (a, w) <;> simp [h]
    · rintro ⟨V, c, hV, hA⟩
      refine ⟨fun x => !V x, c, hV.not', fun a L hL => ?_⟩
      rw [Set.mem_compl_iff, hA a L hL, not_alternation]
      simp only [Bool.not_true]
      exact alternation_congr fun w => by cases V (a, w) <;> simp

/-- Every problem in `Σ_k TIME(n ^ d)` lies in `Σ_kᵖ` (`SigmaP k`). -/
theorem mem_SigmaP_of_mem_SigmaKTIME {k d : ℕ} {A : Set α}
    (hA : A ∈ SigmaKTIME k enc (· ^ d)) : A ∈ SigmaP k enc := by
  cases k with
  | zero =>
    rw [SigmaP_zero]
    exact mem_P_iff_exists_mem_DTIME.mpr ⟨d, hA⟩
  | succ k =>
    obtain ⟨V, c, hV, hc⟩ := hA
    let p : Polynomial ℕ := Polynomial.C c * Polynomial.X ^ d + Polynomial.C c
    refine ⟨List.replicate (k + 1) p, V, List.length_replicate,
      hV.computableInPolyTime .self .self, fun a => ?_⟩
    rw [List.map_replicate]
    exact hc a (p.eval (enc a).length) (by simp [p])

/-- **Honest-time verifier certification for `Σ_k TIME` (`k ≥ 1`):** to show
`A ∈ SigmaKTIME k enc t`, it suffices to give a deterministic verifier `V : α × List Bool → Bool`
computable in time `T` and space `S` whose runtime is linear
(`≤ K * |encProd enc encBits (a, w)| + K`) on honest winning transcripts of the `k`-round
alternating game of block length `L ≥ c * t |enc a| + c`. Dishonest transcripts exceeding the
linear clock are truncated via linear saved-coin replay
(`Turing.MultiTapePTM.computableInDegree_runClosedCoins`) while preserving soundness. -/
theorem mem_SigmaKTIME_of_honest_time_le {k : ℕ} (hk : 0 < k) {A : Set α} {t : ℕ → ℕ}
    {V : α × List Bool → Bool} {T S : α × List Bool → ℕ} {c K : ℕ}
    (hV : ComputableInOWithOutput V (encProd enc encBits) encBool T S)
    (hcomplete : ∀ a ∈ A, ∀ L, c * t (enc a).length + c ≤ L →
      Alternation true (List.replicate k L) fun w =>
        V (a, w) = true ∧ T (a, w) ≤ K * (encProd enc encBits (a, w)).length + K)
    (hsound : ∀ a L, c * t (enc a).length + c ≤ L →
      (Alternation true (List.replicate k L) fun w => V (a, w) = true) → a ∈ A) :
    A ∈ SigmaKTIME k enc t := by
  obtain ⟨g, hg_lin, hg_imp, hg_eq⟩ := hV.exists_linear_imp_of_time_le K
  refine (mem_SigmaKTIME_iff hk).mpr ⟨g, c, hg_lin, fun a L hL => ⟨fun ha => ?_, fun hg => ?_⟩⟩
  · exact Alternation.mono (fun w ⟨hVw, hTw⟩ => by rw [hg_eq (a, w) hTw, hVw])
      (hcomplete a ha L hL)
  · exact hsound a L hL (Alternation.mono (fun w hw => hg_imp (a, w) hw) hg)

/-! ### Part 2: Exact compatibility with `SigmaTwoTIME` -/

/-- Exact compatibility of `SigmaKTIME 2` with `SigmaTwoTIME`. -/
theorem SigmaKTIME_two_eq_SigmaTwoTIME {t : ℕ → ℕ} :
    SigmaKTIME 2 enc t = SigmaTwoTIME enc t := by
  ext A
  rw [mem_SigmaKTIME_iff (by decide), mem_SigmaTwoTIME_iff]
  constructor
  · rintro ⟨V, c, hV, hA⟩
    have ha := ComputableInOWithOutput.fst enc (encProd encBits encBits)
    have hU :=
      (ComputableInOWithOutput.fst encBits encBits).comp_linear (ComputableInOWithOutput.snd enc _)
    have hV_b :=
      (ComputableInOWithOutput.snd encBits encBits).comp_linear (ComputableInOWithOutput.snd enc _)
    have hV' := hV.comp_linear ((ha.prod (hU.bitsAppend' hV_b)).mono
      (T' := fun x => (encProd enc (encProd encBits encBits) x).length)
      (S' := fun x => (encProd enc (encProd encBits encBits) x).length) 4
      (fun _ => by omega) (fun _ => by omega))
    refine ⟨fun x => V (x.1, x.2.1 ++ x.2.2), c, hV', fun a L hL => ?_⟩
    simpa only [List.replicate_succ, List.replicate_zero, alternation_true_cons,
      alternation_false_cons, alternation_nil, List.append_nil] using hA a L hL
  · rintro ⟨V, c, hV, hA⟩
    have ha := ComputableInOWithOutput.fst enc encBits
    have hw := ComputableInOWithOutput.snd enc encBits
    have hhalf := (ComputableInOWithOutput.bitsLengthDivConst Nat.two_pos).comp_linear hw
    have hV' := hV.comp_linear ((ha.prod ((hw.bitsTake' hhalf).prod (hw.bitsDrop' hhalf))).mono
      (T' := fun x => (encProd enc encBits x).length)
      (S' := fun x => (encProd enc encBits x).length) 8
      (fun _ => by omega) (fun _ => by omega))
    refine ⟨fun x => V (x.1, (x.2.take (x.2.length / 2), x.2.drop (x.2.length / 2))), c, hV',
      fun a L hL => ?_⟩
    rw [hA a L hL]
    simp only [List.replicate_succ, List.replicate_zero, alternation_true_cons,
      alternation_false_cons, alternation_nil, List.append_nil]
    refine exists_congr fun u => and_congr_right fun huL => forall_congr' fun v =>
      forall_congr' fun hvL => ?_
    have hdiv : (u ++ v).length / 2 = L := by rw [List.length_append, huL, hvL]; omega
    rw [hdiv, List.take_left' huL, List.drop_left' huL]

/-- Parity-filtering transducer: extracts even-indexed (`pick = true`) or odd-indexed
(`pick = false`) bits of a word in linear time. -/
private def parityBitsT (start : Bool) : Transducer Bool Bool where
  q₀ := start
  step q b := (!q, if q then [b] else [])
  final _ := []
  length_step_le q b := by cases q <;> simp
  length_final_le _ := by simp

private def parityBits (start : Bool) (w : List Bool) : List Bool :=
  (parityBitsT start).run start w

private lemma parityBits_nil (start : Bool) : parityBits start [] = [] := rfl

private lemma parityBits_cons_cons (start b₁ b₂ : Bool) (w : List Bool) :
    parityBits start (b₁ :: b₂ :: w) =
      (if start then b₁ else b₂) :: parityBits start w := by
  cases start <;> rfl

private lemma parityBits_inO (start : Bool) :
    ComputableInOWithOutput (parityBits start) encBits encBits (fun w => w.length)
      (fun w => w.length) :=
  ((ComputableInDegree.of_transducer (parityBitsT start) fun _ => rfl).inO_one).mono 1
    (fun _ => by enc_len)
    (fun _ => by enc_len)

private lemma alternation_singleBits_block (q : Bool) (L : ℕ) (P : List Bool → Prop) :
    Alternation true (List.replicate (2 * L) 1) (fun z => P (parityBits q z)) ↔
      Alternation q [L] P := by
  induction L generalizing P with
  | zero =>
    cases q <;> simp [parityBits_nil, alternation_true_cons, alternation_false_cons]
  | succ L ih =>
    have h2 : 2 * (L + 1) = (2 * L) + 1 + 1 := by omega
    rw [show 2 * (L + 1) = 1 + (1 + 2 * L) by omega,
      List.replicate_add, List.replicate_add, List.replicate_one, List.singleton_append,
      List.singleton_append, alternation_true_cons]
    cases q
    · -- `q = false` (`∀` block): even move ignored, odd move chosen universally
      simp only [alternation_false_cons, alternation_nil, List.append_nil]
      constructor
      · rintro ⟨w₁, hw₁, hall⟩ w hw
        obtain ⟨b₁, rfl⟩ := List.length_eq_one_iff.mp hw₁
        cases w with
        | nil => simp at hw
        | cons b₂ w' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
          have hstep := hall [b₂] rfl
          have hih := (ih (fun r => P (b₂ :: r))).mp
          have hstep' : Alternation true (List.replicate (2 * L) 1)
              (fun z => P (b₂ :: parityBits false z)) :=
            hstep.mono fun z hz => by
              simpa only [List.cons_append, List.nil_append, parityBits_cons_cons,
                Bool.false_eq_true, ↓reduceIte] using hz
          have hres := hih hstep'
          simp only [alternation_false_cons, alternation_nil, List.append_nil] at hres
          exact hres w' hw
      · intro hP
        refine ⟨[false], rfl, fun w₂ hw₂ => ?_⟩
        obtain ⟨b₂, rfl⟩ := List.length_eq_one_iff.mp hw₂
        have hih := (ih (fun r => P (b₂ :: r))).mpr
        have hP' : Alternation false [L] (fun r => P (b₂ :: r)) := by
          simp only [alternation_false_cons, alternation_nil, List.append_nil]
          intro w' hw'
          exact hP (b₂ :: w') (by simp [hw'])
        exact (hih hP').mono fun z hz => by
          simpa only [List.cons_append, List.nil_append, parityBits_cons_cons,
            Bool.false_eq_true, ↓reduceIte] using hz
    · -- `q = true` (`∃` block): even move chosen existentially, odd move ignored
      simp only [alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil]
      constructor
      · rintro ⟨w₁, hw₁, hall⟩
        obtain ⟨b₁, rfl⟩ := List.length_eq_one_iff.mp hw₁
        have hstep := hall [false] rfl
        have hstep' : Alternation true (List.replicate (2 * L) 1)
            (fun z => P (b₁ :: parityBits true z)) :=
          hstep.mono fun z hz => by
            simpa only [List.cons_append, List.nil_append, parityBits_cons_cons,
              ↓reduceIte] using hz
        have hres := (ih (fun r => P (b₁ :: r))).mp hstep'
        simp only [alternation_true_cons, alternation_nil, List.append_nil] at hres
        obtain ⟨w', hw', hPw'⟩ := hres
        exact ⟨b₁ :: w', by simp [hw'], hPw'⟩
      · rintro ⟨w, hw, hPw⟩
        cases w with
        | nil => simp at hw
        | cons b₁ w' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
          refine ⟨[b₁], rfl, fun w₂ hw₂ => ?_⟩
          obtain ⟨b₂, rfl⟩ := List.length_eq_one_iff.mp hw₂
          have hP' : Alternation true [L] (fun r => P (b₁ :: r)) := by
            simp only [alternation_true_cons, alternation_nil, List.append_nil]
            exact ⟨w', hw, hPw⟩
          exact ((ih (fun r => P (b₁ :: r))).mpr hP').mono fun z hz => by
            simpa only [List.cons_append, List.nil_append, parityBits_cons_cons,
              ↓reduceIte] using hz

private lemma alternation_append (q : Bool) (ns₁ ns₂ : List ℕ) (P : List Bool → Prop) :
    Alternation q (ns₁ ++ ns₂) P ↔
      Alternation q ns₁ (fun w₁ =>
        Alternation (if ns₁.length % 2 = 0 then q else !q) ns₂ (fun w₂ => P (w₁ ++ w₂))) := by
  induction ns₁ generalizing q P with
  | nil => simp
  | cons n ns₁ ih =>
    have hstep (w : List Bool) :
        Alternation (!q) (ns₁ ++ ns₂) (fun v => P (w ++ v)) ↔
          Alternation (!q) ns₁ (fun w₁ =>
            Alternation (if (ns₁.length + 1) % 2 = 0 then q else !q) ns₂
              (fun w₂ => P (w ++ w₁ ++ w₂))) := by
      rw [ih (!q) (fun v => P (w ++ v))]
      have hpar : (if ns₁.length % 2 = 0 then !q else !!q) =
          (if (ns₁.length + 1) % 2 = 0 then q else !q) := by
        rcases Nat.mod_two_eq_zero_or_one ns₁.length with h | h <;> cases q <;>
          simp [Nat.add_mod, h]
      exact alternation_congr fun w₁ => by
        rw [hpar]
        exact alternation_congr fun w₂ => by rw [List.append_assoc]
    cases q
    · simp only [List.cons_append, alternation_false_cons, List.length_cons]
      exact forall_congr' fun w => forall_congr' fun _ => hstep w
    · simp only [List.cons_append, alternation_true_cons, List.length_cons]
      exact exists_congr fun w => and_congr_right fun _ => hstep w

/-- Unpack `k` alternating blocks of length `L` from `2 * k * L` single-bit moves. -/
private def unpackBlocks (q : Bool) : ℕ → ℕ → List Bool → List Bool
  | 0, _, _ => []
  | k + 1, L, z =>
    parityBits q (z.take (2 * L)) ++ unpackBlocks (!q) k L (z.drop (2 * L))

private lemma alternation_unpackBlocks (q : Bool) (k L : ℕ) (P : List Bool → Prop) :
    Alternation true (List.replicate (2 * k * L) 1) (fun z => P (unpackBlocks q k L z)) ↔
      Alternation q (List.replicate k L) P := by
  induction k generalizing q P with
  | zero => simp [unpackBlocks]
  | succ k ih =>
    have hmul : 2 * (k + 1) * L = 2 * L + 2 * k * L := by ring
    rw [hmul, List.replicate_add, alternation_append]
    have hlen : (List.replicate (2 * L) 1).length % 2 = 0 := by simp
    simp only [hlen, ↓reduceIte]
    have h1 : Alternation true (List.replicate (2 * L) 1)
        (fun w₁ => Alternation true (List.replicate (2 * k * L) 1)
          (fun w₂ => P (unpackBlocks q (k + 1) L (w₁ ++ w₂)))) ↔
        Alternation true (List.replicate (2 * L) 1)
          (fun w₁ => Alternation (!q) (List.replicate k L)
            (fun r => P (parityBits q w₁ ++ r))) := by
      refine alternation_congr_of_length fun w₁ hw₁ => ?_
      have hw₁' : w₁.length = 2 * L := by simpa using hw₁
      rw [← ih (!q) (fun r => P (parityBits q w₁ ++ r))]
      exact alternation_congr fun w₂ => by
        simp only [unpackBlocks, List.take_left' hw₁', List.drop_left' hw₁']
    rw [h1, alternation_singleBits_block q L (fun u => Alternation (!q) (List.replicate k L)
      (fun r => P (u ++ r)))]
    cases q <;> simp [List.replicate_succ, alternation_true_cons, alternation_false_cons]

private lemma unpackBlocks_inO (q : Bool) (k : ℕ) :
    ComputableInOWithOutput (fun p : List Bool × ℕ => unpackBlocks q k p.2 p.1)
      (encProd encBits encUnary) encBits
      (fun p => (encProd encBits encUnary p).length)
      (fun p => (encProd encBits encUnary p).length) := by
  induction k generalizing q with
  | zero =>
    exact
      (ComputableInOWithOutput.const (encIn := encProd encBits encUnary)
      (encMid := encBits) []).mono 1
      (fun _ => by omega) (fun _ => by omega)
  | succ k ih =>
    have hz := ComputableInOWithOutput.fst encBits encUnary
    have hL := ComputableInOWithOutput.snd encBits encUnary
    have h2L :
      ComputableInOWithOutput (fun p : List Bool × ℕ => 2 * p.2) (encProd encBits encUnary) encUnary
        (fun p => (encProd encBits encUnary p).length)
        (fun p => (encProd encBits encUnary p).length) :=
      (hL.append hL (encOut := encUnary) (g := fun p => 2 * p.2) fun p => by
        simp only [encUnary_apply, ← List.replicate_add]
        exact congrArg (List.replicate · true) (by ring)).mono 4
        (fun _ => by omega) (fun _ => by omega)
    have hhead := (parityBits_inO q).comp_linear (hz.bitsTake' h2L)
    have htail := (ih (!q)).comp_linear ((hz.bitsDrop' h2L).prod hL)
    exact (hhead.bitsAppend' htail).mono 8 (fun _ => by omega) (fun _ => by omega)

/-- **Linear-time `Σ_k TIME(n)` lies in native alternating linear time `ATIME(n)`.** -/
theorem SigmaKTIME_id_subset_ATIME {k : ℕ} :
    SigmaKTIME k enc id ⊆ ATIME enc id := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro A hA
    have hV : ComputableInOWithOutput (fun x : α × List Bool => indicator A x.1)
        (encProd enc encBits) encBool
        (fun x => (encProd enc encBits x).length)
        (fun x => (encProd enc encBits x).length) :=
      (computableInO_indicator_of_mem_DTIME hA).comp_linear
        (ComputableInOWithOutput.fst enc encBits)
    refine mem_ATIME_of_alternation (L := fun _ => 0)
      (V := fun x => indicator A x.1) (C := 8)
      (ComputableInOWithOutput.const (encIn := enc) (encMid := encUnary) 0) hV
      (fun a => by
        simp only [List.replicate_zero, alternation_nil, indicator]
        split_ifs with ha <;> simp [ha])
      (fun a => by simp only [id_eq]; omega)
      (fun a z hz => by
        obtain rfl := List.length_eq_zero_iff.mp hz
        enc_len [id_eq])
  · rintro A hA
    obtain ⟨V, c, hV, hA⟩ := (mem_SigmaKTIME_iff hk).mp hA
    let L_blk (a : α) : ℕ := c * (enc a).length + c
    let L_moves (a : α) : ℕ := 2 * k * L_blk a
    have hL_inO : ComputableInOWithOutput L_moves enc encUnary
        (fun a => (enc a).length) (fun a => (enc a).length) :=
      (ComputableInOWithOutput.unaryLinearLen enc (2 * k * c)).of_enc_eq fun a =>
        congrArg encUnary (by dsimp only [L_moves, L_blk]; ring)
    let eIn := encProd enc encBits
    have h2k : 0 < 2 * k := by omega
    have ha := ComputableInOWithOutput.fst enc encBits
    have hz := ComputableInOWithOutput.snd enc encBits
    have hL_div := (ComputableInOWithOutput.bitsLengthDivConst h2k).comp_linear hz
    have hunp := linPair (unpackBlocks_inO true k) hz hL_div
    have hV' := linPair hV ha hunp
    have hL_bound (a : α) : 2 * (enc a).length + 1 + L_moves a ≤
        (4 * k * c + 8) * (enc a).length + (4 * k * c + 8) := by
      dsimp only [L_moves, L_blk]
      have h1 : 2 * k * (c * (enc a).length + c) =
          2 * (k * c * (enc a).length) + 2 * (k * c) := by ring
      have h2 : (4 * k * c + 8) * (enc a).length + (4 * k * c + 8) =
          4 * (k * c * (enc a).length) + 8 * (enc a).length + 4 * (k * c) + 8 := by ring
      omega
    refine mem_ATIME_of_alternation (L := L_moves)
      (V := fun x => V (x.1, unpackBlocks true k (x.2.length / (2 * k)) x.2))
      (C := 4 * k * c + 8) hL_inO hV' (fun a => ?_) (fun a => ?_) (fun a z hz => ?_)
    · rw [hA a (L_blk a) le_rfl, ← alternation_unpackBlocks true k (L_blk a)]
      refine alternation_congr_of_length fun z hz => ?_
      have hdiv : z.length / (2 * k) = L_blk a := by
        have hz' : z.length = L_moves a := by simpa using hz
        rw [hz']
        exact Nat.mul_div_cancel_left _ h2k
      rw [hdiv]
    · have := hL_bound a
      simp only [id_eq]
      omega
    · have := hL_bound a
      enc_len [hz, id_eq]

/-! ### Part 3: Strictly linear single-step simulator via `ComputableInOWithOutput.natToUnary` -/

private def fastInputSymbol (p : List Bool × ℕ) : Option ℕ :=
  let idx := if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1
  if idx = 0 then none else ((p.1.map eBit).drop (idx - 1)).head?

private lemma fastInputSymbol_eq (x : List Bool) (pos : ℕ) :
    fastInputSymbol (x, pos) = inputSymbol (x.map eBit) pos := by
  unfold fastInputSymbol inputSymbol
  dsimp only
  by_cases hle : pos ≤ x.length + 1
  · rw [ite_eq_left hle]
  · rw [ite_eq_right hle]
    have hpos0 : pos ≠ 0 := by omega
    rw [ite_eq_right (Nat.succ_ne_zero x.length), ite_eq_right hpos0]
    have h1 : (x.map eBit).drop (x.length + 1 - 1) = [] := by
      rw [List.drop_eq_nil_iff, List.length_map]
      omega
    have h2 : (x.map eBit).drop (pos - 1) = [] := by
      rw [List.drop_eq_nil_iff, List.length_map]
      omega
    rw [h1, h2]

private lemma fastInputSymbol_inO :
    ComputableInOWithOutput fastInputSymbol (encProd encBits encNat) eSym
      (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) := by
  have hx := ComputableInOWithOutput.fst encBits encNat
  have hpos := ComputableInOWithOutput.snd encBits encNat
  have hlen1 :
    ComputableInOWithOutput (fun p : List Bool × ℕ => p.1.length + 1) (encProd encBits encNat)
      encNat (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) :=
    ((ComputableInOWithOutput.of_linear ComputableInDegree.natSucc).comp_linear
      (ComputableInOWithOutput.lengthNat.comp_linear hx)).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hle : ComputableInOWithOutput (fun p : List Bool × ℕ => decide (p.2 ≤ p.1.length + 1))
      (encProd encBits encNat) encBool (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) := by
    refine
      ((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).comp (hpos.prod hlen1)).mono 16
      (fun p => ?_) (fun p => ?_)
    all_goals
      have h1 : (encNat (p.1.length + 1)).length ≤ p.1.length + 1 :=
        length_encNat_eq_size _ ▸ Nat.size_le.mpr Nat.lt_two_pow_self
      enc_len
  have hidx : ComputableInOWithOutput (fun p : List Bool × ℕ =>
      if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1) (encProd encBits encNat) encNat
      (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) :=
    ((hle.ite hpos hlen1).of_enc_eq fun p => by
      by_cases h : p.2 ≤ p.1.length + 1 <;> simp [h]).mono 8
      (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  have hidx_u : ComputableInOWithOutput (fun p : List Bool × ℕ =>
      if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1) (encProd encBits encNat) encUnary
      (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) := by
    refine (ComputableInOWithOutput.natToUnary.comp hidx).mono 8 (fun p => ?_) (fun p => ?_)
    all_goals
      have h1 : (if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1) ≤ p.1.length + 1 := by
        split_ifs <;> omega
      enc_len
  have hidx_bits : ComputableInOWithOutput (fun p : List Bool × ℕ =>
      encUnary (if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1)) (encProd encBits encNat)
      encBits (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) :=
    hidx_u.of_enc_eq fun _ => rfl
  have hidx_pred : ComputableInOWithOutput (fun p : List Bool × ℕ =>
      (if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1) - 1) (encProd encBits encNat)
      encUnary (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) :=
    (linPair ComputableInDegree.bitsDrop.inO_one hidx_bits
      (ComputableInOWithOutput.const (encIn := encProd encBits encNat)
        (encMid := encUnary) 1)).of_enc_eq
      fun p => by simp only [encBits_apply, encUnary_apply, List.drop_replicate]
  have hidx_zero : ComputableInOWithOutput (fun p : List Bool × ℕ =>
      decide ((if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1) = 0))
      (encProd encBits encNat) encBool (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) :=
    (linPair bitsEq hidx_bits
      (ComputableInOWithOutput.const (encIn := encProd encBits encNat)
        (encMid := encBits) [])).of_enc_eq
      fun p => congrArg encBool (by
        cases (if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1) <;> rfl)
  have hdrop := linPair (ComputableInDegree.dropUnary encUnary).inO_one
    (computableInO_map_eBit.comp_linear hx) hidx_pred
  have hhead : ComputableInOWithOutput (fun p : List Bool × ℕ =>
      ((p.1.map eBit).drop ((if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1) - 1)).head?)
      (encProd encBits encNat) eSym (fun p => (encProd encBits encNat p).length)
      (fun p => (encProd encBits encNat p).length) := by
    have hemp := (ComputableInDegree.listIsEmpty encUnary).inO_one.comp_linear hdrop
    have hsome :=
      (ComputableInDegree.optionSome (enc₁ := encUnary) (enc := eSym)).inO_one.comp_linear
        ((ComputableInOWithOutput.headD' (enc := encUnary) 0).comp_linear hdrop)
    have hite := hemp.ite
      (ComputableInOWithOutput.const (encIn := encProd encBits encNat) (encMid := eSym) none) hsome
    exact (hite.of_enc_eq fun p => congrArg eSym (by
      dsimp only [Function.comp_apply]
      have haux : ∀ l : List ℕ, l.head? = if l.isEmpty = true then none else some (l.headD 0) :=
        fun l => by cases l <;> rfl
      exact haux _)).mono 4
      (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  have hall := hidx_zero.ite
    (ComputableInOWithOutput.const (encIn := encProd encBits encNat) (encMid := eSym) none) hhead
  exact (hall.of_enc_eq (g := fastInputSymbol) fun p => by
    unfold fastInputSymbol
    dsimp only [Function.comp_apply]
    by_cases h : (if p.2 ≤ p.1.length + 1 then p.2 else p.1.length + 1) = 0 <;> simp [h]).mono 4
    (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)

/-! ### Part 4: Divide-and-conquer `Σ_{2D} TIME(id)` verifier and Nepomnjascii's theorem -/

/-- Recursive `d`-round divide-and-conquer verifier between `w_lo` and `w_hi`:
at `d = 0`, checks 0 or 1 step via `rStep`; at `d + 1`, reads a guessed list of intermediate
configurations from `u = w.take L`, reads a branch index `i = leadingTrues ((w.drop L).take L)`,
and recurses on the `i`-th adjacent pair of `w_lo :: (E ++ [w_hi])`. -/
private def nepEval (rStep : List Bool × List Bool → List Bool) :
    ℕ → List Bool → List Bool → List Bool → List Bool → ℕ → List Bool → Bool
  | 0, clk, x, w_lo, w_hi, _, _ =>
    decide (w_hi = w_lo) || decide (rStep (clk, delimit x ++ w_lo) = w_hi)
  | d + 1, clk, x, w_lo, w_hi, L, w =>
    let u := w.take L
    let v := (w.drop L).take L
    let rest := w.drop (2 * L)
    let E := frames (undelimit u)
    let chain := w_lo :: (E ++ [w_hi])
    let i := leadingTrues v
    let R := chain.drop i
    if R.tail.isEmpty then true
    else nepEval rStep d clk x (R.headD []) (R.tail.headD []) L rest

/-- Six-field input `(clk, input, lo, hi, blockLen, witness)` to `nepEval`. -/
private structure NepEvalInput where
  /-- Clock bit string. -/
  clk : List Bool
  /-- Machine input bit string. -/
  input : List Bool
  /-- Lower endpoint configuration encoding. -/
  lo : List Bool
  /-- Upper endpoint configuration encoding. -/
  hi : List Bool
  /-- Unary block length `L`. -/
  blockLen : ℕ
  /-- Remaining witness tape. -/
  witness : List Bool

private enc_structure encNepEvalInput : NepEvalInput where
  clk : encBits,
  input : encBits,
  lo : encBits,
  hi : encBits,
  blockLen : encUnary,
  witness : encBits

private lemma nepEval_inO (rStep : List Bool × List Bool → List Bool)
    (hrStep : ComputableInOWithOutput rStep (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length)) (d : ℕ) :
    ComputableInOWithOutput
      (fun q : NepEvalInput => nepEval rStep d q.clk q.input q.lo q.hi q.blockLen q.witness)
      encNepEvalInput encBool
      (fun q => (encNepEvalInput q).length)
      (fun q => (encNepEvalInput q).length) := by
  have hclk := encNepEvalInput_clk_inO
  have hx := encNepEvalInput_input_inO
  have hwlo := encNepEvalInput_lo_inO
  have hwhi := encNepEvalInput_hi_inO
  induction d with
  | zero =>
    have heq0 := linPair bitsEq hwhi hwlo
    have hin := linAppend hx.delimit' hwlo
    have heq1 := linPair bitsEq (linPair hrStep hclk hin) hwhi
    exact (heq0.or' heq1).mono 2 (fun _ => by omega) (fun _ => by omega)
  | succ d ih =>
    have hL := encNepEvalInput_blockLen_inO
    have hw := encNepEvalInput_witness_inO
    have h2L :
      ComputableInOWithOutput (fun q : NepEvalInput => 2 * q.blockLen) encNepEvalInput encUnary
        (fun q => (encNepEvalInput q).length) (fun q => (encNepEvalInput q).length) :=
      (hL.append hL (encOut := encUnary) (g := fun q => 2 * q.blockLen) fun q => by
        simp only [encUnary_apply, ← List.replicate_add]
        exact congrArg (List.replicate · true) (by ring)).mono 4
        (fun _ => by omega) (fun _ => by omega)
    have hu := linPair ComputableInDegree.bitsTake.inO_one hw hL
    have hv := linPair ComputableInDegree.bitsTake.inO_one
      (linPair ComputableInDegree.bitsDrop.inO_one hw hL) hL
    have hrest := linPair ComputableInDegree.bitsDrop.inO_one hw h2L
    have hE := computableInDegree_frames.inO_one.comp_linear hu.undelimit'
    have hwhi_sing := linPair (ComputableInOWithOutput.cons' (enc := encBits)) hwhi
      (ComputableInOWithOutput.const (encIn := encNepEvalInput) (encMid := encList encBits) [])
    have hE_app := (hE.listAppend' hwhi_sing).mono (T' := fun q => (encNepEvalInput q).length)
      (S' := fun q => (encNepEvalInput q).length) 2 (fun _ => by omega) (fun _ => by omega)
    have hchain := linPair (ComputableInOWithOutput.cons' (enc := encBits)) hwlo hE_app
    have hR := linPair (ComputableInDegree.dropUnary encBits).inO_one hchain
      (leadingTrues_inO.comp_linear hv)
    have hR_tail := (ComputableInOWithOutput.tail' (enc := encBits)).comp_linear hR
    have hRt_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hR_tail
    have hhead1 := (ComputableInOWithOutput.headD' (enc := encBits) []).comp_linear hR
    have hhead2 := (ComputableInOWithOutput.headD' (enc := encBits) []).comp_linear hR_tail
    have hnext_arg : ComputableInOWithOutput (fun q : NepEvalInput =>
        let R :=
          (q.lo :: (frames (undelimit (q.witness.take q.blockLen)) ++ [q.hi])).drop
          (leadingTrues ((q.witness.drop q.blockLen).take q.blockLen))
        NepEvalInput.mk q.clk q.input (R.headD []) (R.tail.headD []) q.blockLen
          (q.witness.drop (2 * q.blockLen))) encNepEvalInput encNepEvalInput
        (fun q => (encNepEvalInput q).length) (fun q => (encNepEvalInput q).length) :=
      (encNepEvalInput_mk_inO hclk hx hhead1 hhead2 hL hrest).mono 8
        (fun _ => by omega) (fun _ => by omega)
    have hrec := ih.comp_linear hnext_arg
    have hall := hRt_empty.ite
      (ComputableInOWithOutput.const (encIn := encNepEvalInput) (encMid := encBool) true) hrec
    exact (hall.of_enc_eq fun _ => rfl).mono 4 (fun _ => by split_ifs <;> omega)
      (fun _ => by split_ifs <;> omega)

private lemma alternation_true_const (b : Bool) (n L : ℕ) :
    Alternation b (List.replicate n L) (fun _ => True) := by
  induction n generalizing b with
  | zero => simp
  | succ n ihn =>
    cases b
    · simp only [List.replicate_succ, alternation_false_cons]
      intro _ _
      exact ihn true
    · simp only [List.replicate_succ, alternation_true_cons]
      exact ⟨List.replicate L false, List.length_replicate, ihn false⟩

private lemma exists_leadingTrues_of_le {k L : ℕ} (hk : k ≤ L) :
    ∃ v : List Bool, v.length = L ∧ leadingTrues v = k := by
  by_cases hlt : k < L
  · refine ⟨List.replicate k true ++ false :: List.replicate (L - k - 1) false, ?_,
      leadingTrues_replicate_append k _⟩
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  · have hkeq : k = L := by omega
    subst hkeq
    exact ⟨List.replicate k true, List.length_replicate, leadingTrues_replicate_true k⟩

private lemma nepEval_succ_append (rStep : List Bool × List Bool → List Bool)
    (d L : ℕ) (clk x w_lo w_hi u v rest : List Bool)
    (hu : u.length = L) (hv : v.length = L) :
    nepEval rStep (d + 1) clk x w_lo w_hi L (u ++ (v ++ rest)) =
      let R := (w_lo :: (frames (undelimit u) ++ [w_hi])).drop (leadingTrues v)
      if R.tail.isEmpty then true
      else nepEval rStep d clk x (R.headD []) (R.tail.headD []) L rest := by
  have h1 : (u ++ (v ++ rest)).take L = u := List.take_left' hu
  have h2 : ((u ++ (v ++ rest)).drop L).take L = v := by
    rw [List.drop_left' hu]
    exact List.take_left' hv
  have h3 : (u ++ (v ++ rest)).drop (2 * L) = rest := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, hu, hv]; omega)
  simp only [nepEval, h1, h2, h3]

/-- **Soundness of `nepEval`:** if `Alternation true (List.replicate (2 * d) L)` accepts from
an honest configuration `eCfgOut ((stepOut d_desc (x.map eBit))^[t₀] (init d_desc, []))` to `w_hi`
(with any clock `clkFn w` that gives exact replay on words `w` of length `2 * d * L`), then `w_hi`
is reachable from `t₀` in some number of `stepOut` steps. -/
private lemma nepEval_sound {d_desc : Desc} {rStep : List Bool × List Bool → List Bool}
    {x : List Bool} {L : ℕ} :
    ∀ (d t₀ : ℕ) (w_hi : List Bool) (clkFn : List Bool → List Bool),
      (∀ w : List Bool, w.length = 2 * d * L → ∀ t : ℕ,
        let c := (stepOut d_desc (x.map eBit))^[t] (init d_desc, [])
        rStep (clkFn w, delimit x ++ eCfgOut c) = eCfgOut (stepOut d_desc (x.map eBit) c)) →
      Alternation true (List.replicate (2 * d) L)
        (fun w => nepEval rStep d (clkFn w) x
          (eCfgOut ((stepOut d_desc (x.map eBit))^[t₀] (init d_desc, []))) w_hi L w = true) →
      ∃ t : ℕ, w_hi = eCfgOut ((stepOut d_desc (x.map eBit))^[t₀ + t] (init d_desc, [])) := by
  intro d
  induction d with
  | zero =>
    intro t₀ w_hi clkFn hstep_ok h
    simp only [Nat.mul_zero, List.replicate_zero, alternation_nil, nepEval, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with rfl | h1
    · exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩
      rw [← h1, hstep_ok [] (by simp) t₀, Function.iterate_succ_apply']
  | succ d ih =>
    intro t₀ w_hi clkFn hstep_ok h
    rw [show 2 * (d + 1) = 1 + (1 + 2 * d) by omega,
      List.replicate_add, List.replicate_add, List.replicate_one, List.singleton_append,
      List.singleton_append, alternation_true_cons] at h
    rcases h with ⟨u, hu, hall⟩
    rw [alternation_false_cons] at hall
    let E := frames (undelimit u)
    let chain := eCfgOut ((stepOut d_desc (x.map eBit))^[t₀] (init d_desc, [])) :: (E ++ [w_hi])
    have hE_le : E.length ≤ L :=
      (length_frames_le (undelimit u)).trans ((length_undelimit_le u).trans hu.le)
    have hwalk : ∀ k ≤ E.length + 1, ∃ t : ℕ,
        (chain.drop k).headD [] =
          eCfgOut ((stepOut d_desc (x.map eBit))^[t₀ + t] (init d_desc, [])) := by
      intro k hk
      induction k with
      | zero => exact ⟨0, by simp [chain]⟩
      | succ k ihk =>
        obtain ⟨t_k, ht_k⟩ := ihk (by omega)
        obtain ⟨v, hv_len, hv_lead⟩ := exists_leadingTrues_of_le (by omega : k ≤ L)
        have hstep := hall v hv_len
        have hlen_chain : chain.length = E.length + 2 := by
          simp only [chain, List.length_cons, List.length_append, List.length_nil]
        obtain ⟨a, b, r, habr⟩ : ∃ a b r, chain.drop k = a :: b :: r :=
          ⟨chain[k], chain[k + 1], chain.drop (k + 2), by
            rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]⟩
        have ha_eq : a = eCfgOut ((stepOut d_desc (x.map eBit))^[t₀ + t_k] (init d_desc, [])) := by
          simpa only [habr, List.headD_cons] using ht_k
        have hstep' : Alternation true (List.replicate (2 * d) L)
            (fun rest => nepEval rStep d (clkFn (u ++ (v ++ rest))) x
              (eCfgOut ((stepOut d_desc (x.map eBit))^[t₀ + t_k] (init d_desc, []))) b L rest =
              true) :=
          hstep.mono fun rest hrest => by
            rw [nepEval_succ_append rStep d L _ _ _ _ u v rest hu hv_len, hv_lead] at hrest
            change (if (chain.drop k).tail.isEmpty then true else _) = true at hrest
            rw [habr] at hrest
            simpa only [List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, ha_eq] using hrest
        obtain ⟨dt, hdt⟩ := ih (t₀ + t_k) b (fun rest => clkFn (u ++ (v ++ rest)))
          (fun rest hrest => hstep_ok (u ++ (v ++ rest)) (by
            simp only [List.length_append, hu, hv_len, hrest]
            ring)) hstep'
        refine ⟨t_k + dt, ?_⟩
        have hdrop_succ : chain.drop (k + 1) = b :: r := by
          rw [← List.tail_drop, habr, List.tail_cons]
        rw [hdrop_succ, List.headD_cons, hdt, Nat.add_assoc]
    obtain ⟨t_end, ht_end⟩ := hwalk (E.length + 1) le_rfl
    have hdrop_last : chain.drop (E.length + 1) = [w_hi] := by
      simp only [chain, List.drop_succ_cons, List.drop_append, List.drop_length, List.nil_append,
        Nat.sub_self, List.drop_zero]
    rw [hdrop_last, List.headD_cons] at ht_end
    exact ⟨t_end, ht_end⟩

/-- Shared `m`-way interval partition of `[t_lo, t_hi]` into subintervals of length `≤ m ^ d`,
with encoded intermediate-configuration list `ws` of total length `≤ m * (2 * B_cfg + 1)`. -/
private lemma nepPartition_spec {d_desc : Desc} {x : List Bool} {m d B_cfg t_lo t_hi : ℕ}
    (hm : 1 ≤ m)
    (hcfg_bd : ∀ t : ℕ,
      (eCfgOut ((stepOut d_desc (x.map eBit))^[t] (init d_desc, []))).length ≤ B_cfg)
    (hle : t_lo ≤ t_hi) (hdiff : t_hi - t_lo ≤ m ^ (d + 1)) :
    let δ : ℕ := (t_hi - t_lo + m - 1) / m
    let ts (j : ℕ) : ℕ := min t_hi (t_lo + j * δ)
    let ws : List (List Bool) :=
      (List.range (m - 1)).map fun j =>
        eCfgOut ((stepOut d_desc (x.map eBit))^[ts (j + 1)] (init d_desc, []))
    let chain := eCfgOut ((stepOut d_desc (x.map eBit))^[t_lo] (init d_desc, [])) ::
      (ws ++ [eCfgOut ((stepOut d_desc (x.map eBit))^[t_hi] (init d_desc, []))])
    (encList encBits ws).length ≤ m * (2 * B_cfg + 1) ∧
    chain.length = m + 1 ∧
    (∀ j (hj : j ≤ m), chain[j]'(by
      simp only [chain, ws, List.length_cons, List.length_append, List.length_map,
        List.length_range, List.length_nil]
      omega) =
      eCfgOut ((stepOut d_desc (x.map eBit))^[ts j] (init d_desc, []))) ∧
    (∀ i < m, ts i ≤ ts (i + 1) ∧ ts (i + 1) - ts i ≤ m ^ d) := by
  intro δ ts ws chain
  have hδ_le : δ ≤ m ^ d := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < m)]
    rw [pow_succ'] at hdiff
    omega
  have hmδ_ge : t_hi - t_lo ≤ m * δ := by
    have h1 := Nat.div_add_mod (t_hi - t_lo + m - 1) m
    have h2 := Nat.mod_lt (t_hi - t_lo + m - 1) (by omega : 0 < m)
    dsimp only [δ]
    omega
  have hE_len : (encList encBits ws).length ≤ m * (2 * B_cfg + 1) := by
    have h1 := length_encList_le encBits ws (b := B_cfg) fun w hw => by
      simp only [ws, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨j, -, rfl⟩
      exact hcfg_bd (ts (j + 1))
    simp only [ws, List.length_map, List.length_range] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hchain_len : chain.length = m + 1 := by
    simp only [chain, ws, List.length_cons, List.length_append, List.length_map,
      List.length_range, List.length_nil]
    omega
  refine ⟨hE_len, hchain_len, fun j hj => ?_, fun i _ => ⟨?_, ?_⟩⟩
  · cases j with
    | zero =>
      simp only [chain, List.getElem_cons_zero, ts, zero_mul, add_zero, Nat.min_eq_right hle]
    | succ j =>
      simp only [chain, List.getElem_cons_succ]
      by_cases hjm : j < m - 1
      · rw [List.getElem_append_left (by simp [ws]; omega)]
        simp [ws]
      · rw [List.getElem_append_right (by simp [ws]; omega)]
        have hsub : j - ws.length = 0 := by
          simp only [ws, List.length_map, List.length_range]
          omega
        have hge : t_hi ≤ t_lo + (j + 1) * δ := by
          rw [show j + 1 = m by omega]
          omega
        simp only [hsub, List.getElem_singleton, ts, Nat.min_eq_left hge]
  · exact min_le_min_left t_hi (Nat.add_le_add_left (Nat.mul_le_mul_right δ (Nat.le_succ i)) t_lo)
  · refine (Nat.sub_le_of_le_add ?_).trans hδ_le
    dsimp only [ts]
    rcases min_cases t_hi (t_lo + i * δ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
      exact (min_le_left _ _).trans (Nat.le_add_left _ _)
    · rw [hmin]
      exact (min_le_right _ _).trans (by rw [Nat.add_mul, one_mul]; omega)

/-- **Completeness of `nepEval`:** if every intermediate configuration in `[t_lo, t_hi]` has
encoded length `≤ B_cfg`, `t_lo ≤ t_hi ≤ t_lo + m ^ d` (`m ≥ 1`), and
`2 * (m * (2 * B_cfg + 1)) + 1 ≤ L`, then `Alternation true (List.replicate (2 * d) L)` accepts. -/
private lemma nepEval_complete {d_desc : Desc} {rStep : List Bool × List Bool → List Bool}
    {x : List Bool} {L m B_cfg : ℕ} (hm : 1 ≤ m)
    (hcfg_bd : ∀ t : ℕ,
      (eCfgOut ((stepOut d_desc (x.map eBit))^[t] (init d_desc, []))).length ≤ B_cfg)
    (hL_ge : 2 * (m * (2 * B_cfg + 1)) + 1 ≤ L) :
    ∀ (d t_lo t_hi : ℕ) (clkFn : List Bool → List Bool),
      (∀ w : List Bool, w.length = 2 * d * L → ∀ t : ℕ,
        let c := (stepOut d_desc (x.map eBit))^[t] (init d_desc, [])
        rStep (clkFn w, delimit x ++ eCfgOut c) = eCfgOut (stepOut d_desc (x.map eBit) c)) →
      t_lo ≤ t_hi → t_hi - t_lo ≤ m ^ d →
      Alternation true (List.replicate (2 * d) L)
        (fun w => nepEval rStep d (clkFn w) x
          (eCfgOut ((stepOut d_desc (x.map eBit))^[t_lo] (init d_desc, [])))
          (eCfgOut ((stepOut d_desc (x.map eBit))^[t_hi] (init d_desc, []))) L w = true) := by
  intro d
  induction d with
  | zero =>
    intro t_lo t_hi clkFn hstep_ok hle hdiff
    simp only [Nat.mul_zero, List.replicate_zero, alternation_nil, nepEval, Bool.or_eq_true,
      decide_eq_true_eq]
    simp only [pow_zero] at hdiff
    rcases (show t_hi = t_lo ∨ t_hi = t_lo + 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [hstep_ok [] (by simp) t_lo, Function.iterate_succ_apply'])
  | succ d ih =>
    intro t_lo t_hi clkFn hstep_ok hle hdiff
    rw [show 2 * (d + 1) = 1 + (1 + 2 * d) by omega,
      List.replicate_add, List.replicate_add, List.replicate_one, List.singleton_append,
      List.singleton_append, alternation_true_cons]
    let δ : ℕ := (t_hi - t_lo + m - 1) / m
    let ts (j : ℕ) : ℕ := min t_hi (t_lo + j * δ)
    let ws : List (List Bool) :=
      (List.range (m - 1)).map fun j =>
        eCfgOut ((stepOut d_desc (x.map eBit))^[ts (j + 1)] (init d_desc, []))
    let E_bits : List Bool := encList encBits ws
    let chain := eCfgOut ((stepOut d_desc (x.map eBit))^[t_lo] (init d_desc, [])) ::
      (ws ++ [eCfgOut ((stepOut d_desc (x.map eBit))^[t_hi] (init d_desc, []))])
    obtain ⟨hE_len, hchain_len, hchain_get, hts_step⟩ :=
      nepPartition_spec (d_desc := d_desc) (x := x) hm hcfg_bd hle hdiff
    change E_bits.length ≤ m * (2 * B_cfg + 1) at hE_len
    change chain.length = m + 1 at hchain_len
    have hchain_get' (j : ℕ) (hj : j ≤ m) : chain[j]'(by omega) =
        eCfgOut ((stepOut d_desc (x.map eBit))^[ts j] (init d_desc, [])) := hchain_get j hj
    let u : List Bool := delimit E_bits ++ List.replicate (L - (2 * E_bits.length + 1)) false
    have hu_len : u.length = L := by
      enc_len [u]
    have hframes_u : frames (undelimit u) = ws := by
      dsimp only [u, E_bits]
      rw [undelimit_delimit_append, frames_encList]
      exact (List.map_congr_left fun _ _ => encBits_apply _).trans (List.map_id ws)
    refine ⟨u, hu_len, ?_⟩
    rw [alternation_false_cons]
    intro v hv_len
    set i := leadingTrues v
    by_cases him : i < m
    · have hR_eq : chain.drop i = chain[i]'(by omega) :: chain[i + 1]'(by omega) ::
          chain.drop (i + 2) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      obtain ⟨hts_le, hts_diff⟩ := hts_step i him
      have hih := ih (ts i) (ts (i + 1)) (fun rest => clkFn (u ++ (v ++ rest)))
        (fun rest hrest => hstep_ok (u ++ (v ++ rest)) (by
          simp only [List.length_append, hu_len, hv_len, hrest]
          ring)) hts_le hts_diff
      exact hih.mono fun rest hrest => by
        rw [nepEval_succ_append rStep d L _ _ _ _ u v rest hu_len hv_len, hframes_u]
        change (if (chain.drop i).tail.isEmpty then true else _) = true
        rw [hR_eq, hchain_get' i (by omega), hchain_get' (i + 1) (by omega)]
        simpa only [List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons] using hrest
    · exact (alternation_true_const true (2 * d) L).mono fun rest _ => by
        rw [nepEval_succ_append rStep d L _ _ _ _ u v rest hu_len hv_len, hframes_u]
        change (if (chain.drop i).tail.isEmpty then true else _) = true
        have hemp : (chain.drop i).tail.isEmpty = true := by
          rw [List.isEmpty_iff, List.tail_eq_nil_iff, List.length_drop, hchain_len]
          omega
        rw [hemp]
        rfl

/-- Top-level `Σ_{2(D+1)} TIME(id)` verifier for `TISP_subset_SigmaKTIME_linear_of_rpow`. -/
private def nepTopVerifier (rStep : List Bool × List Bool → List Bool)
    (D k_clk : ℕ) (w₀ accBits : List Bool) (p : List Bool × List Bool) : Bool :=
  let nBlocks : ℕ := 2 * (D + 1)
  let x := p.1
  let w := p.2
  let L := w.length / nBlocks
  let u₀ := w.take L
  let v₀ := (w.drop L).take L
  let rest := w.drop (2 * L)
  let w_fin := undelimit u₀
  let E₀ := frames (undelimit (dropDelimited u₀))
  let chain₀ := w₀ :: (E₀ ++ [w_fin])
  let i₀ := leadingTrues v₀
  let R₀ := chain₀.drop i₀
  let clk := repeatPow2 k_clk (true :: (x ++ w))
  if !decide (dropDelimited w_fin = accBits) then false
  else if R₀.tail.isEmpty then true
  else nepEval rStep D clk x (R₀.headD []) (R₀.tail.headD []) L rest

/-- Top-level linear-time verifier complexity for `TISP_subset_SigmaKTIME_linear_of_rpow`. -/
private lemma nepTopVerifier_inO (rStep : List Bool × List Bool → List Bool)
    (hrStep : ComputableInOWithOutput rStep (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length))
    (D k_clk : ℕ) (w₀ accBits : List Bool) :
    ComputableInOWithOutput (nepTopVerifier rStep D k_clk w₀ accBits)
      (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) := by
  let nBlocks : ℕ := 2 * (D + 1)
  have hnBlocks : 0 < nBlocks := by dsimp only [nBlocks]; omega
  let eP := encProd encBits encBits
  have hx := ComputableInOWithOutput.fst encBits encBits
  have hw := ComputableInOWithOutput.snd encBits encBits
  have hL := (ComputableInOWithOutput.bitsLengthDivConst hnBlocks).comp_linear hw
  have h2L : ComputableInOWithOutput (fun p : List Bool × List Bool => 2 * (p.2.length / nBlocks))
      eP encUnary (fun p => (eP p).length) (fun p => (eP p).length) :=
    (hL.append hL (encOut := encUnary) (g := fun p => 2 * (p.2.length / nBlocks)) fun p => by
      dsimp only [Function.comp_apply]
      simp only [encUnary_apply, ← List.replicate_add]
      exact congrArg (List.replicate · true) (by ring)).mono 4
      (fun _ => by dsimp only [eP]; omega) (fun _ => by dsimp only [eP]; omega)
  have hu₀ := linPair ComputableInDegree.bitsTake.inO_one hw hL
  have hv₀ := linPair ComputableInDegree.bitsTake.inO_one
    (linPair ComputableInDegree.bitsDrop.inO_one hw hL) hL
  have hrest := linPair ComputableInDegree.bitsDrop.inO_one hw h2L
  have hw_fin := hu₀.undelimit'
  have hE₀ := computableInDegree_frames.inO_one.comp_linear hu₀.dropDelimited'.undelimit'
  have hw_fin_sing := linPair (ComputableInOWithOutput.cons' (enc := encBits)) hw_fin
    (ComputableInOWithOutput.const (encIn := eP) (encMid := encList encBits)
      ([] : List (List Bool)))
  have hE_app := (hE₀.listAppend' hw_fin_sing).mono (T' := fun p => (eP p).length)
    (S' := fun p => (eP p).length) 2 (fun _ => by dsimp only [eP]; omega)
    (fun _ => by dsimp only [eP]; omega)
  have hchain₀ := linPair (ComputableInOWithOutput.cons' (enc := encBits))
    (ComputableInOWithOutput.const (encIn := eP) (encMid := encBits) w₀) hE_app
  have hR₀ := linPair (ComputableInDegree.dropUnary encBits).inO_one hchain₀
    (leadingTrues_inO.comp_linear hv₀)
  have hR₀_tail := (ComputableInOWithOutput.tail' (enc := encBits)).comp_linear hR₀
  have hR₀t_empty := (ComputableInDegree.listIsEmpty encBits).inO_one.comp_linear hR₀_tail
  have hhead1 := (ComputableInOWithOutput.headD' (enc := encBits) []).comp_linear hR₀
  have hhead2 := (ComputableInOWithOutput.headD' (enc := encBits) []).comp_linear hR₀_tail
  have hclk := (ComputableInOWithOutput.repeatPow2 k_clk).comp_linear
    (linAppend (ComputableInOWithOutput.const (encIn := eP) (encMid := encBits) [true])
      (linAppend hx hw))
  have hacc_chk := linPair bitsEq hw_fin.dropDelimited'
    (ComputableInOWithOutput.const (encIn := eP) (encMid := encBits) accBits)
  have harg := (encNepEvalInput_mk_inO hclk hx hhead1 hhead2 hL hrest).mono
    (T' := fun p => (eP p).length) (S' := fun p => (eP p).length) 8
    (fun _ => by dsimp only [eP]; omega) (fun _ => by dsimp only [eP]; omega)
  have hrec := (nepEval_inO rStep hrStep D).comp_linear harg
  have hbr :=
    hR₀t_empty.ite (ComputableInOWithOutput.const (encIn := eP) (encMid := encBool) true) hrec
  have hall :=
    (hacc_chk.not').ite (ComputableInOWithOutput.const (encIn := eP) (encMid := encBool) false) hbr
  exact (hall.of_enc_eq fun _ => rfl).mono 4 (fun _ => by dsimp only [eP]; split_ifs <;> omega)
    (fun _ => by dsimp only [eP]; split_ifs <;> omega)

private lemma nepTopVerifier_append (rStep : List Bool × List Bool → List Bool)
    (D k_clk L : ℕ) (w₀ accBits x u₀ v₀ rest : List Bool)
    (hu₀ : u₀.length = L) (hv₀ : v₀.length = L) (hrest : rest.length = 2 * D * L) :
    nepTopVerifier rStep D k_clk w₀ accBits (x, u₀ ++ (v₀ ++ rest)) =
      let w_fin := undelimit u₀
      let R₀ := (w₀ :: (frames (undelimit (dropDelimited u₀)) ++ [w_fin])).drop (leadingTrues v₀)
      if !decide (dropDelimited w_fin = accBits) then false
      else if R₀.tail.isEmpty then true
      else nepEval rStep D (repeatPow2 k_clk (true :: (x ++ (u₀ ++ (v₀ ++ rest))))) x
        (R₀.headD []) (R₀.tail.headD []) L rest := by
  have hdiv : (u₀ ++ (v₀ ++ rest)).length / (2 * (D + 1)) = L := by
    have htot : (u₀ ++ (v₀ ++ rest)).length = 2 * (D + 1) * L := by
      simp only [List.length_append, hu₀, hv₀, hrest]
      ring
    rw [htot]
    exact Nat.mul_div_cancel_left L (by omega)
  have h1 : (u₀ ++ (v₀ ++ rest)).take L = u₀ := List.take_left' hu₀
  have h2 : ((u₀ ++ (v₀ ++ rest)).drop L).take L = v₀ := by
    rw [List.drop_left' hu₀]
    exact List.take_left' hv₀
  have h3 : (u₀ ++ (v₀ ++ rest)).drop (2 * L) = rest := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, hu₀, hv₀]; omega)
  simp only [nepTopVerifier, hdiv, h1, h2, h3]

/-- Top-level completeness of `nepTopVerifier`. -/
private lemma nepTopVerifier_complete (d : Desc) (rStep : List Bool × List Bool → List Bool)
    (D k_clk : ℕ) (x : List Bool) (T_x L m_use B_cfg : ℕ)
    (hm_use1 : 1 ≤ m_use) (hm_use_T : T_x ≤ m_use ^ (D + 1))
    (hL_use : 2 * (m_use * (2 * B_cfg + 1)) + 2 * B_cfg + 8 ≤ L)
    (hcfg_hon : ∀ t, (eCfgOut ((stepOut d (x.map eBit))^[t] (init d, []))).length ≤ B_cfg)
    (hrStep_hon : ∀ w, w.length = 2 * (D + 1) * L → ∀ t,
      let c := (stepOut d (x.map eBit))^[t] (init d, [])
      rStep (repeatPow2 k_clk (true :: (x ++ w)), delimit x ++ eCfgOut c) =
        eCfgOut (stepOut d (x.map eBit) c))
    (hacc : ((stepOut d (x.map eBit))^[T_x] (init d, [])).2 = [eBit true]) :
    Alternation true (List.replicate (2 * (D + 1)) L)
      (fun w => nepTopVerifier rStep D k_clk (eCfgOut (init d, []))
        (encList encUnary [eBit true]) (x, w) = true) := by
  let w₀ : List Bool := eCfgOut (init d, [])
  let accBits : List Bool := encList encUnary [eBit true]
  rw [show 2 * (D + 1) = 1 + (1 + 2 * D) by omega,
    List.replicate_add, List.replicate_add, List.replicate_one, List.singleton_append,
    List.singleton_append, alternation_true_cons]
  let δ₀ : ℕ := (T_x - 0 + m_use - 1) / m_use
  let ts₀ (j : ℕ) : ℕ := min T_x (0 + j * δ₀)
  let w_fin : List Bool := eCfgOut ((stepOut d (x.map eBit))^[T_x] (init d, []))
  let ws₀ : List (List Bool) :=
    (List.range (m_use - 1)).map fun j =>
      eCfgOut ((stepOut d (x.map eBit))^[ts₀ (j + 1)] (init d, []))
  let E₀_bits : List Bool := encList encBits ws₀
  let chain₀ := w₀ :: (ws₀ ++ [w_fin])
  obtain ⟨hE₀_len, hchain₀_len, hchain₀_get, hts_step⟩ :=
    nepPartition_spec (d_desc := d) (x := x) hm_use1 hcfg_hon (Nat.zero_le T_x)
      (by simpa only [Nat.sub_zero] using hm_use_T)
  change E₀_bits.length ≤ _ at hE₀_len
  change chain₀.length = m_use + 1 at hchain₀_len
  have hchain₀_get' (j : ℕ) (hj : j ≤ m_use) : chain₀[j]'(by omega) =
      eCfgOut ((stepOut d (x.map eBit))^[ts₀ j] (init d, [])) := hchain₀_get j hj
  have hwfin_len : w_fin.length ≤ B_cfg := hcfg_hon T_x
  let u₀ : List Bool := delimit w_fin ++ (delimit E₀_bits ++
    List.replicate (L - (2 * w_fin.length + 1 + (2 * E₀_bits.length + 1))) false)
  have hu₀_len : u₀.length = L := by
    enc_len [u₀]
  have hu₀_fin : undelimit u₀ = w_fin := undelimit_delimit_append _ _
  have hu₀_E : frames (undelimit (dropDelimited u₀)) = ws₀ := by
    dsimp only [u₀, E₀_bits]
    rw [dropDelimited_delimit_append, undelimit_delimit_append, frames_encList]
    exact (List.map_congr_left fun _ _ => encBits_apply _).trans (List.map_id ws₀)
  have hacc_fin : dropDelimited w_fin = accBits := by
    simp only [w_fin, encProd_apply, dropDelimited_delimit_append, hacc, accBits]
  refine ⟨u₀, hu₀_len, ?_⟩
  rw [alternation_false_cons]
  intro v₀ hv₀_len
  set i₀ := leadingTrues v₀
  by_cases him : i₀ < m_use
  · have hR₀_eq : chain₀.drop i₀ = chain₀[i₀]'(by omega) :: chain₀[i₀ + 1]'(by omega) ::
        chain₀.drop (i₀ + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    obtain ⟨hts_le, hts_diff⟩ := hts_step i₀ him
    have hcomp := nepEval_complete (d_desc := d) (rStep := rStep) (x := x) (L := L)
      (m := m_use) (B_cfg := B_cfg) hm_use1 hcfg_hon (by omega) D (ts₀ i₀) (ts₀ (i₀ + 1))
      (fun rest => repeatPow2 k_clk (true :: (x ++ (u₀ ++ (v₀ ++ rest)))))
      (fun rest hrest => hrStep_hon (u₀ ++ (v₀ ++ rest)) (by
        simp only [List.length_append, hu₀_len, hv₀_len, hrest]
        ring)) hts_le hts_diff
    refine (alternation_congr_of_length fun rest hrest => ?_).mp hcomp
    have hrest_len : rest.length = 2 * D * L := by
      simpa only [List.sum_replicate, smul_eq_mul] using hrest
    rw [nepTopVerifier_append rStep D k_clk L w₀ accBits x u₀ v₀ rest hu₀_len hv₀_len hrest_len]
    simp only [hu₀_fin, hu₀_E, hacc_fin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change _ ↔ (if (chain₀.drop i₀).tail.isEmpty then true else _) = true
    rw [hR₀_eq, hchain₀_get' i₀ (by omega), hchain₀_get' (i₀ + 1) (by omega)]
    simp only [List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
  · refine (alternation_congr_of_length fun rest hrest => ?_).mp
      (alternation_true_const true (2 * D) L)
    have hrest_len : rest.length = 2 * D * L := by
      simpa only [List.sum_replicate, smul_eq_mul] using hrest
    rw [nepTopVerifier_append rStep D k_clk L w₀ accBits x u₀ v₀ rest hu₀_len hv₀_len hrest_len]
    simp only [hu₀_fin, hu₀_E, hacc_fin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change _ ↔ (if (chain₀.drop i₀).tail.isEmpty then true else _) = true
    have hemp : (chain₀.drop i₀).tail.isEmpty = true := by
      rw [List.isEmpty_iff, List.tail_eq_nil_iff, List.length_drop, hchain₀_len]
      omega
    simp only [hemp, ↓reduceIte]

/-- Top-level soundness of `nepTopVerifier`. -/
private lemma nepTopVerifier_sound (d : Desc) (rStep : List Bool × List Bool → List Bool)
    (D k_clk : ℕ) (x : List Bool) (L : ℕ)
    (hrStep_hon : ∀ w, w.length = 2 * (D + 1) * L → ∀ t,
      let c := (stepOut d (x.map eBit))^[t] (init d, [])
      rStep (repeatPow2 k_clk (true :: (x ++ w)), delimit x ++ eCfgOut c) =
        eCfgOut (stepOut d (x.map eBit) c))
    (hAlt : Alternation true (List.replicate (2 * (D + 1)) L)
      (fun w => nepTopVerifier rStep D k_clk (eCfgOut (init d, []))
        (encList encUnary [eBit true]) (x, w) = true)) :
    ∃ t_end : ℕ, ((stepOut d (x.map eBit))^[t_end] (init d, [])).2 = [eBit true] := by
  let w₀ : List Bool := eCfgOut (init d, [])
  let accBits : List Bool := encList encUnary [eBit true]
  rw [show 2 * (D + 1) = 1 + (1 + 2 * D) by omega,
    List.replicate_add, List.replicate_add, List.replicate_one, List.singleton_append,
    List.singleton_append, alternation_true_cons] at hAlt
  rcases hAlt with ⟨u₀, hu₀_len, hall⟩
  rw [alternation_false_cons] at hall
  let w_fin := undelimit u₀
  let E₀ := frames (undelimit (dropDelimited u₀))
  let chain₀ := w₀ :: (E₀ ++ [w_fin])
  have hE₀_le : E₀.length ≤ L :=
    (length_frames_le _).trans ((length_undelimit_le _).trans
      ((length_dropDelimited_le u₀).trans hu₀_len.le))
  have hacc_fin : dropDelimited w_fin = accBits := by
    by_contra hne
    have h0 := hall (List.replicate L false) List.length_replicate
    have hfalse : ∀ (b : Bool) (n : ℕ),
        ¬ Alternation b (List.replicate n L) (fun _ => false = true) := by
      intro b n
      induction n generalizing b with
      | zero => simp
      | succ n ihn =>
        cases b
        · simp only [List.replicate_succ, alternation_false_cons, not_forall]
          exact ⟨List.replicate L false, List.length_replicate, ihn true⟩
        · simp only [List.replicate_succ, alternation_true_cons, not_exists, not_and]
          intro _ _
          exact ihn false
    refine hfalse true (2 * D) ((alternation_congr_of_length fun rest hrest => ?_).mp h0)
    have hrest_len : rest.length = 2 * D * L := by
      simpa only [List.sum_replicate, smul_eq_mul] using hrest
    rw [nepTopVerifier_append rStep D k_clk L w₀ accBits x u₀ (List.replicate L false) rest
      hu₀_len List.length_replicate hrest_len]
    change (if !decide (dropDelimited w_fin = accBits) then false else _) = true ↔ false = true
    simp only [decide_eq_false hne, Bool.not_false, ↓reduceIte]
  have hwalk : ∀ k ≤ E₀.length + 1, ∃ t : ℕ,
      (chain₀.drop k).headD [] = eCfgOut ((stepOut d (x.map eBit))^[t] (init d, [])) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, by simp [chain₀, w₀]⟩
    | succ k ihk =>
      obtain ⟨t_k, ht_k⟩ := ihk (by omega)
      obtain ⟨v₀, hv₀_len, hv₀_lead⟩ := exists_leadingTrues_of_le (by omega : k ≤ L)
      have hstep := hall v₀ hv₀_len
      have hlen_chain : chain₀.length = E₀.length + 2 := by
        simp only [chain₀, List.length_cons, List.length_append, List.length_nil]
      obtain ⟨a, b, r, habr⟩ : ∃ a b r, chain₀.drop k = a :: b :: r :=
        ⟨chain₀[k], chain₀[k + 1], chain₀.drop (k + 2), by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]⟩
      have ha_eq : a = eCfgOut ((stepOut d (x.map eBit))^[t_k] (init d, [])) := by
        simpa only [habr, List.headD_cons] using ht_k
      have hstep' : Alternation true (List.replicate (2 * D) L)
          (fun rest => nepEval rStep D
            (repeatPow2 k_clk (true :: (x ++ (u₀ ++ (v₀ ++ rest))))) x
            (eCfgOut ((stepOut d (x.map eBit))^[t_k] (init d, []))) b L rest = true) := by
        refine (alternation_congr_of_length fun rest hrest => ?_).mp hstep
        have hrest_len : rest.length = 2 * D * L := by
          simpa only [List.sum_replicate, smul_eq_mul] using hrest
        rw [nepTopVerifier_append rStep D k_clk L w₀ accBits x u₀ v₀ rest
          hu₀_len hv₀_len hrest_len, hv₀_lead]
        change (if !decide (dropDelimited w_fin = accBits) then false else
          if (chain₀.drop k).tail.isEmpty then true else _) = true ↔ _
        rw [hacc_fin, habr]
        simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.isEmpty_cons, List.headD_cons, ha_eq]
      obtain ⟨dt, hdt⟩ := nepEval_sound (d_desc := d) (rStep := rStep) (x := x) (L := L)
        D t_k b (fun rest => repeatPow2 k_clk (true :: (x ++ (u₀ ++ (v₀ ++ rest)))))
        (fun rest hrest => hrStep_hon (u₀ ++ (v₀ ++ rest)) (by
          simp only [List.length_append, hu₀_len, hv₀_len, hrest]
          ring)) hstep'
      refine ⟨t_k + dt, ?_⟩
      have hdrop_succ : chain₀.drop (k + 1) = b :: r := by
        rw [← List.tail_drop, habr, List.tail_cons]
      rw [hdrop_succ, List.headD_cons, hdt]
  obtain ⟨t_end, ht_end⟩ := hwalk (E₀.length + 1) le_rfl
  have hdrop_last : chain₀.drop (E₀.length + 1) = [w_fin] := by
    simp only [chain₀, List.drop_succ_cons, List.drop_append, List.drop_length, List.nil_append,
      Nat.sub_self, List.drop_zero]
  rw [hdrop_last, List.headD_cons] at ht_end
  refine ⟨t_end, (encList encUnary).injective ?_⟩
  have hdf : dropDelimited w_fin =
      encList encUnary ((stepOut d (x.map eBit))^[t_end] (init d, [])).2 := by
    rw [ht_end]
    simp only [eCfgOut, encProd_apply, dropDelimited_delimit_append]
  exact hdf.symm.trans hacc_fin

/-- Pure arithmetic block-length bound for `TISP_subset_SigmaKTIME_linear_of_rpow`. -/
private lemma nep_L_use_bound {cM C k r q N₀ C_mB K_cfg n tn sn mn L c_nep : ℕ}
    (hrq : r < q) (hmn1 : 1 ≤ mn)
    (ht : tn ≤ C * (n + 1) ^ k) (hs : sn ^ q ≤ C * (n + 1) ^ r)
    (hC_mB : mn * (K_cfg * (cM * (sn + 1) + n.size + 2) + 1) ≤ C_mB * (n + 1))
    (hL_ge_n : 16 * (C_mB * (n + 1)) + 32 ≤ L)
    (hL_cnep : c_nep ≤ L)
    (hc_nep : 16 * (K_cfg * (cM * ((C + 1) * (N₀ + 1) + 1) + N₀ + 2) + 1) *
        (cM * (C * (N₀ + 1) ^ k + 1) + 2) + 32 ≤ c_nep) :
    let T_x := cM * (tn + 1)
    let B_cfg := K_cfg * (cM * (sn + 1) + n.size + 2)
    let m_use := if N₀ ≤ n then mn else T_x + 1
    2 * (m_use * (2 * B_cfg + 1)) + 2 * B_cfg + 8 ≤ L := by
  dsimp only
  set T_x := cM * (tn + 1)
  set B_cfg := K_cfg * (cM * (sn + 1) + n.size + 2)
  have hq_pos : 0 < q := by omega
  split_ifs with hge
  · have h2 : mn * (2 * B_cfg + 1) ≤ 2 * (mn * (B_cfg + 1)) := by
      have : 2 * B_cfg + 1 ≤ 2 * (B_cfg + 1) := by omega
      calc mn * (2 * B_cfg + 1) ≤ mn * (2 * (B_cfg + 1)) := Nat.mul_le_mul_left _ this
        _ = 2 * (mn * (B_cfg + 1)) := by ring
    have hB1 : B_cfg ≤ mn * (B_cfg + 1) :=
      (Nat.le_succ B_cfg).trans (Nat.le_mul_of_pos_left _ hmn1)
    omega
  · have hlt : n ≤ N₀ := by omega
    have ht_le : T_x ≤ cM * (C * (N₀ + 1) ^ k + 1) := by
      have h2 : (n + 1) ^ k ≤ (N₀ + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have h3 : C * (n + 1) ^ k ≤ C * (N₀ + 1) ^ k := Nat.mul_le_mul_left C h2
      exact Nat.mul_le_mul_left cM (by omega)
    have hs_le : sn ≤ (C + 1) * (N₀ + 1) := by
      have hpow : sn ^ q ≤ ((C + 1) * (N₀ + 1)) ^ q := by
        rw [mul_pow]
        have h1 : C ≤ (C + 1) ^ q := (Nat.le_succ C).trans (Nat.le_self_pow hq_pos.ne' _)
        have h2 : (n + 1) ^ r ≤ (N₀ + 1) ^ q :=
          (Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (Nat.succ_pos N₀) hrq.le)
        exact hs.trans (Nat.mul_le_mul h1 h2)
      exact (Nat.pow_le_pow_iff_left hq_pos.ne').mp hpow
    have hnsz : n.size ≤ N₀ := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hlt
    have hB_le : B_cfg ≤ K_cfg * (cM * ((C + 1) * (N₀ + 1) + 1) + N₀ + 2) := by
      have h1 : cM * (sn + 1) ≤ cM * ((C + 1) * (N₀ + 1) + 1) := Nat.mul_le_mul_left cM (by omega)
      exact Nat.mul_le_mul_left K_cfg (by omega)
    set B_cap := K_cfg * (cM * ((C + 1) * (N₀ + 1) + 1) + N₀ + 2) + 1
    set T_cap := cM * (C * (N₀ + 1) ^ k + 1) + 2
    have hprod : (T_x + 1) * (2 * B_cfg + 1) ≤ 2 * (B_cap * T_cap) := by
      have h1 : 2 * B_cfg + 1 ≤ 2 * B_cap := by dsimp only [B_cap]; omega
      have h2 : T_x + 1 ≤ T_cap := by dsimp only [T_cap]; omega
      calc (T_x + 1) * (2 * B_cfg + 1) ≤ T_cap * (2 * B_cap) := Nat.mul_le_mul h2 h1
        _ = 2 * (B_cap * T_cap) := by ring
    have hB_small : B_cfg ≤ B_cap * T_cap :=
      (hB_le.trans (Nat.le_succ _)).trans
        (Nat.le_mul_of_pos_right B_cap (by dsimp only [T_cap]; omega))
    have h16 : 16 * B_cap * T_cap = 16 * (B_cap * T_cap) := by ring
    omega

private lemma nep_branching_bounds {t s : ℕ → ℕ} {C k r q cM K_cfg : ℕ}
    (hrq : r < q) (ht : ∀ n, t n ≤ C * (n + 1) ^ k) (hs : ∀ n, s n ^ q ≤ C * (n + 1) ^ r) :
    let m_fn (n : ℕ) : ℕ := Nat.nthRoot (2 * q) ((n + 1) ^ (q - r)) + 1
    let D : ℕ := 2 * q * k + 2 * q + 1
    (∃ C_mB : ℕ, ∀ n : ℕ,
      m_fn n * (K_cfg * (cM * (s n + 1) + n.size + 2) + 1) ≤ C_mB * (n + 1)) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, cM * (t n + 1) ≤ (m_fn n) ^ (D + 1)) := by
  intro m_fn D
  have h2q : 0 < 2 * q := by omega
  obtain ⟨C_sz, hC_sz⟩ := exists_pow_length_encNat_le (2 * q)
  constructor
  · let C_s2 := (2 * (K_cfg * (cM + 2) + 2)) ^ (2 * q) * (C ^ 2 + 2 ^ (2 * q) * C_sz + 1)
    let C_tot := 2 ^ (2 * q) * C_s2
    refine ⟨C_tot + 1, fun n => (Nat.pow_le_pow_iff_left h2q.ne').mp ?_⟩
    have hS_pow : (K_cfg * (cM * (s n + 1) + n.size + 2) + 1) ^ (2 * q) ≤
        C_s2 * (n + 1) ^ (2 * r + 1) := by
      have h1 : K_cfg * (cM * (s n + 1) + n.size + 2) + 1 ≤
          (K_cfg * (cM + 2) + 2) * (s n + (n.size + 1)) := by
        have hpos : 1 ≤ n.size + 1 := Nat.succ_pos _
        have hA : cM * (s n + 1) + n.size + 2 ≤ (cM + 2) * (s n + (n.size + 1)) := by
          have : cM ≤ cM * (n.size + 1) := Nat.le_mul_of_pos_right cM hpos
          nlinarith
        have hB := Nat.mul_le_mul_left K_cfg hA
        have hC : (K_cfg * (cM + 2) + 2) * (s n + (n.size + 1)) =
            K_cfg * ((cM + 2) * (s n + (n.size + 1))) + 2 * (s n + (n.size + 1)) := by ring
        omega
      have hsn : s n ^ (2 * q) ≤ C ^ 2 * (n + 1) ^ (2 * r + 1) := by
        rw [Nat.mul_comm 2 q, pow_mul]
        calc (s n ^ q) ^ 2 ≤ (C * (n + 1) ^ r) ^ 2 := Nat.pow_le_pow_left (hs n) 2
          _ = C ^ 2 * (n + 1) ^ (2 * r) := by rw [mul_pow, ← pow_mul, Nat.mul_comm r 2]
          _ ≤ C ^ 2 * (n + 1) ^ (2 * r + 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _))
      have hnsz : (n.size + 1) ^ (2 * q) ≤ C_sz * (n + 1) ^ (2 * r + 1) :=
        (length_encNat_eq_size n ▸ hC_sz n).trans (Nat.mul_le_mul_left C_sz
          ((pow_one (n + 1)).symm.trans_le (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))))
      calc (K_cfg * (cM * (s n + 1) + n.size + 2) + 1) ^ (2 * q)
          ≤ ((K_cfg * (cM + 2) + 2) * (s n + (n.size + 1))) ^ (2 * q) := Nat.pow_le_pow_left h1 _
        _ = (K_cfg * (cM + 2) + 2) ^ (2 * q) * (s n + (n.size + 1)) ^ (2 * q) := mul_pow _ _ _
        _ ≤ (K_cfg * (cM + 2) + 2) ^ (2 * q) *
              (2 ^ (2 * q) * (s n ^ (2 * q) + (n.size + 1) ^ (2 * q))) :=
            Nat.mul_le_mul_left _ (add_pow_le_two_pow_mul _ _ _)
        _ ≤ (K_cfg * (cM + 2) + 2) ^ (2 * q) *
              (2 ^ (2 * q) * (C ^ 2 * (n + 1) ^ (2 * r + 1) + C_sz * (n + 1) ^ (2 * r + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hsn hnsz))
        _ = ((2 * (K_cfg * (cM + 2) + 2)) ^ (2 * q) * (C ^ 2 + C_sz)) * (n + 1) ^ (2 * r + 1) := by
            rw [mul_pow]
            ring
        _ ≤ C_s2 * (n + 1) ^ (2 * r + 1) := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
            have : C_sz ≤ 2 ^ (2 * q) * C_sz := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
            omega
    rw [mul_pow, mul_pow]
    calc (m_fn n) ^ (2 * q) * (K_cfg * (cM * (s n + 1) + n.size + 2) + 1) ^ (2 * q)
        ≤ (2 ^ (2 * q) * (n + 1) ^ (q - r)) * (C_s2 * (n + 1) ^ (2 * r + 1)) :=
          Nat.mul_le_mul (Nat.nthRoot_add_one_pow_le (Nat.pow_pos (Nat.succ_pos n))) hS_pow
      _ = C_tot * (n + 1) ^ ((q - r) + (2 * r + 1)) := by
          dsimp only [C_tot]
          rw [pow_add]
          ring
      _ ≤ C_tot * (n + 1) ^ (2 * q) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
      _ ≤ (C_tot + 1) ^ (2 * q) * (n + 1) ^ (2 * q) :=
          Nat.mul_le_mul_right _ ((Nat.le_succ C_tot).trans (Nat.le_self_pow h2q.ne' _))
  · refine ⟨cM * (C + 1) + 1, fun n hn => (Nat.pow_le_pow_iff_left h2q.ne').mp ?_⟩
    have hpow_ge : (n + 1) ^ (2 * q * k + 2 * q) ≤ (m_fn n) ^ (2 * q * (D + 1)) := by
      have h1 : 2 * q * k + 2 * q ≤ (q - r) * (D + 1) :=
        (by dsimp only [D]; omega : 2 * q * k + 2 * q ≤ D + 1).trans
          (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ q - r))
      calc (n + 1) ^ (2 * q * k + 2 * q)
          ≤ (n + 1) ^ ((q - r) * (D + 1)) := Nat.pow_le_pow_right (Nat.succ_pos n) h1
        _ = ((n + 1) ^ (q - r)) ^ (D + 1) := pow_mul _ _ _
        _ ≤ ((m_fn n) ^ (2 * q)) ^ (D + 1) :=
            Nat.pow_le_pow_left (Nat.lt_pow_nthRoot_add_one h2q.ne' _).le _
        _ = (m_fn n) ^ (2 * q * (D + 1)) := (pow_mul _ _ _).symm
    have hT_le : cM * (t n + 1) ≤ (n + 1) ^ (k + 1) := by
      have h1 : t n + 1 ≤ (C + 1) * (n + 1) ^ k := by
        have := ht n
        have : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos n)
        nlinarith
      calc cM * (t n + 1) ≤ cM * ((C + 1) * (n + 1) ^ k) := Nat.mul_le_mul_left cM h1
        _ = (cM * (C + 1)) * (n + 1) ^ k := by ring
        _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 1) ^ (k + 1) := (pow_succ' _ _).symm
    calc (cM * (t n + 1)) ^ (2 * q)
        ≤ ((n + 1) ^ (k + 1)) ^ (2 * q) := Nat.pow_le_pow_left hT_le _
      _ = (n + 1) ^ (2 * q * k + 2 * q) := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (m_fn n) ^ (2 * q * (D + 1)) := hpow_ge
      _ = ((m_fn n) ^ (D + 1)) ^ (2 * q) := by rw [← pow_mul, Nat.mul_comm]

private lemma nep_rStep_honest_eq {d : Desc} {k_s c_step D L : ℕ} {Q_s : Type}
    {M_step : MultiTapeTM k_s Bool Q_s}
    (hM_step : ∀ p : List Bool × (SCfg × List ℕ),
      M_step.ComputesInTimeAndSpace (encProd encBits eCfgOut p)
        (eCfgOut (lookStep d fastInputSymbol p.1 p.2))
        (c_step * ((encProd encBits eCfgOut p).length +
          lookStepTime d fastInputSymbol (fun q => (encProd encBits encNat q).length)
            (fun q => (encProd encBits encNat q).length) p + 1))
        (c_step * ((encProd encBits eCfgOut p).length +
          lookStepTime d fastInputSymbol (fun q => (encProd encBits encNat q).length)
            (fun q => (encProd encBits encNat q).length) p + 1)))
    {x w : List Bool} (hw_len : w.length = 2 * (D + 1) * L) {t_idx : ℕ}
    (hl : (eCfgOut ((stepOut d (x.map eBit))^[t_idx] (init d, []))).length ≤ L)
    (ht_w : ((stepOut d (x.map eBit))^[t_idx] (init d, [])).1.workTapes.length ≤ descLen d)
    (hp_w : ((stepOut d (x.map eBit))^[t_idx] (init d, [])).1.inputPos ≤ x.length + 1)
    (ho_w : ((stepOut d (x.map eBit))^[t_idx] (init d, [])).2.length ≤ 1) :
    let k_clk : ℕ :=
      4 * (c_step * ((2 * descLen d + 1) * (descLen d + 1) * (4 * descLen d + 20) + 100) + 10) + 16
    let c := (stepOut d (x.map eBit))^[t_idx] (init d, [])
    (MultiTapePTM.ofDeterministic M_step).runClosedCoins
        (repeatPow2 k_clk (true :: (x ++ w))) (delimit x ++ eCfgOut c) =
      eCfgOut (stepOut d (x.map eBit) c) := by
  intro k_clk
  set c := (stepOut d (x.map eBit))^[t_idx] (init d, [])
  have hlook_eq : lookStep d fastInputSymbol x c = stepOut d (x.map eBit) c := by
    have h1 := lookStep_iterate_eq_stepOut d fastInputSymbol (x := x.map eBit) (p := x)
      (fun pos _ => fastInputSymbol_eq x pos) (t_idx + 1)
    have h0 := lookStep_iterate_eq_stepOut d fastInputSymbol (x := x.map eBit) (p := x)
      (fun pos _ => fastInputSymbol_eq x pos) t_idx
    rw [Function.iterate_succ_apply', h0] at h1
    simpa only [Function.iterate_succ_apply', c] using h1
  have hpos_sq : ((encNat c.1.inputPos).length + 1) ^ 2 ≤ 8 * (x.length + 2) := by
    have h1 := length_encNat_mono hp_w
    simp only [length_encNat_eq_size] at h1 ⊢
    exact (Nat.pow_le_pow_left (by omega) 2).trans (size_succ_sq_le_linear (x.length + 1))
  have hcfg_le : (eCfg c.1).length ≤ L := by
    enc_len [eCfgOut] at hl ⊢
  have htab := table_le d
  have hwtime := wTime_le_of_tapes_add_table_le d c.1 (fastInputSymbol (x, c.1.inputPos))
    (fastInputSymbol_eq x c.1.inputPos ▸ length_eSym_inputSymbol_le x c.1.inputPos)
    (K := 2 * descLen d + 1) (by omega)
  have hpair_pos : (encProd encBits encNat (x, c.1.inputPos)).length ≤ 3 * x.length + 3 := by
    have h1 : (encNat c.1.inputPos).length ≤ x.length + 1 :=
      (length_encNat_eq_size _ ▸ Nat.size_le.mpr Nat.lt_two_pow_self).trans hp_w
    enc_len
  have hpair_xc : (encProd encBits eCfgOut (x, c)).length ≤ 2 * x.length + 1 + L := by
    enc_len at hl ⊢
  have htot_lt : (encProd encBits eCfgOut (x, c)).length + lookStepTime d fastInputSymbol
      (fun p => (encProd encBits encNat p).length) (fun p => (encProd encBits encNat p).length)
      (x, c) + 1 ≤
      ((2 * descLen d + 1) * (descLen d + 1) * (4 * descLen d + 20) + 100) *
        (x.length + w.length + 1) := by
    have hLw : L ≤ w.length := hw_len ▸ Nat.le_mul_of_pos_left L (by omega : 0 < 2 * (D + 1))
    have h1W : 1 ≤ x.length + w.length + 1 := Nat.succ_pos _
    have hA : 4 * descLen d + 2 * (eCfg c.1).length + 12 ≤
        (4 * descLen d + 20) * (x.length + w.length + 1) := by
      have : 4 * descLen d ≤ 4 * descLen d * (x.length + w.length + 1) :=
        Nat.le_mul_of_pos_right _ h1W
      have : (4 * descLen d + 20) * (x.length + w.length + 1) =
          4 * descLen d * (x.length + w.length + 1) + 20 * (x.length + w.length + 1) := by ring
      omega
    have hB := Nat.mul_le_mul_left ((2 * descLen d + 1) * (descLen d + 1)) hA
    have hC : ((2 * descLen d + 1) * (descLen d + 1) * (4 * descLen d + 20) + 100) *
        (x.length + w.length + 1) =
        (2 * descLen d + 1) * (descLen d + 1) * ((4 * descLen d + 20) *
          (x.length + w.length + 1)) + 100 * (x.length + w.length + 1) := by ring
    dsimp only [lookStepTime]
    linarith [hwtime, hpos_sq, hpair_pos, hpair_xc, hB, hC, hLw, h1W, ho_w]
  have hclk_ge : c_step * ((encProd encBits eCfgOut (x, c)).length +
      lookStepTime d fastInputSymbol (fun p => (encProd encBits encNat p).length)
        (fun p => (encProd encBits encNat p).length) (x, c) + 1) ≤
      (repeatPow2 k_clk (true :: (x ++ w))).length := by
    have hk_clk : c_step * ((2 * descLen d + 1) * (descLen d + 1) * (4 * descLen d + 20) + 100) ≤
        2 ^ k_clk := le_trans (by dsimp only [k_clk]; omega) (Nat.lt_two_pow_self (n := k_clk)).le
    rw [length_repeatPow2]
    simp only [List.length_cons, List.length_append]
    calc _ ≤ c_step * (((2 * descLen d + 1) * (descLen d + 1) * (4 * descLen d + 20) + 100) *
            (x.length + w.length + 1)) := Nat.mul_le_mul_left c_step htot_lt
      _ = (c_step * ((2 * descLen d + 1) * (descLen d + 1) * (4 * descLen d + 20) + 100)) *
            (x.length + w.length + 1) := by ring
      _ ≤ 2 ^ k_clk * (x.length + w.length + 1) := Nat.mul_le_mul_right _ hk_clk
  change _ = eCfgOut (stepOut d (x.map eBit) c)
  rw [← hlook_eq]
  simpa only [MultiTapePTM.runClosedCoins_ofDeterministic, encProd_apply, encBits_apply] using
    ((hM_step (x, c)).runFrom_of_le hclk_ge).2

/-- **Nepomnjascii's theorem (rational-exponent form):**
if `t n ≤ C * (n + 1) ^ k` and `s n ^ q ≤ C * (n + 1) ^ r` with `r < q`, then
`TISP encBits t s ⊆ SigmaKTIME (2 * (2 * q * k + 2 * q + 2)) encBits id`
([Nepomnjascii1970]; [FortnowVanMelkebeek2000]). -/
theorem TISP_subset_SigmaKTIME_linear_of_rpow {t s : ℕ → ℕ} {C k r q : ℕ}
    (hrq : r < q)
    (ht : ∀ n, t n ≤ C * (n + 1) ^ k)
    (hs : ∀ n, s n ^ q ≤ C * (n + 1) ^ r) :
    TISP encBits t s ⊆ SigmaKTIME (2 * (2 * q * k + 2 * q + 2)) encBits id := by
  intro A hA
  obtain ⟨cM, ⟨numTapes, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit M
  let D : ℕ := 2 * q * k + 2 * q + 1
  obtain ⟨c_step, ⟨k_s, Q_s, _, M_step, hM_step⟩, -⟩ :=
    lookStep_inO d fastInputSymbol fastInputSymbol_inO
  let rStep : List Bool × List Bool → List Bool := fun p =>
    (MultiTapePTM.ofDeterministic M_step).runClosedCoins p.1 p.2
  have hrStep : ComputableInOWithOutput rStep (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
    (MultiTapePTM.computableInDegree_runClosedCoins (MultiTapePTM.ofDeterministic M_step)).inO_one
  let k_clk : ℕ :=
    4 * (c_step * ((2 * descLen d + 1) * (descLen d + 1) * (4 * descLen d + 20) + 100) + 10) + 16
  let w₀ : List Bool := eCfgOut (init d, [])
  let accBits : List Bool := encList encUnary [eBit true]
  let K_cfg : ℕ := 26 * descLen d + 84
  let m_fn (n : ℕ) : ℕ := Nat.nthRoot (2 * q) ((n + 1) ^ (q - r)) + 1
  obtain ⟨⟨C_mB, hC_mB⟩, ⟨N₀, hN₀⟩⟩ := nep_branching_bounds (cM := cM) (K_cfg := K_cfg) hrq ht hs
  let c_nep : ℕ := 16 * C_mB + 16 * (K_cfg * (cM * ((C + 1) * (N₀ + 1) + 1) + N₀ + 2) + 1) *
    (cM * (C * (N₀ + 1) ^ k + 1) + 2) + 32
  refine (mem_SigmaKTIME_iff (by omega)).mpr
    ⟨nepTopVerifier rStep D k_clk w₀ accBits, c_nep,
      nepTopVerifier_inO rStep hrStep D k_clk w₀ accBits, fun x L hL => ?_⟩
  have hL_ge_n : 16 * (C_mB * (x.length + 1)) + 32 ≤ L := by
    simp only [encBits_apply, id_eq] at hL
    have h2 := Nat.mul_le_mul_right (x.length + 1) (show 16 * C_mB + 32 ≤ c_nep by
      dsimp only [c_nep]
      omega)
    have h3 : c_nep * (x.length + 1) = c_nep * x.length + c_nep := by ring
    have h4 : (16 * C_mB + 32) * (x.length + 1) =
        16 * (C_mB * (x.length + 1)) + 32 * (x.length + 1) := by ring
    omega
  have hcfg_hon (t_idx : ℕ) :
      let c := (stepOut d (x.map eBit))^[t_idx] (init d, [])
      (eCfgOut c).length ≤ K_cfg * (cM * (s x.length + 1) + x.length.size + 2) ∧
        c.1.workTapes.length ≤ descLen d ∧ c.1.inputPos ≤ x.length + 1 ∧ c.2.length ≤ 1 := by
    simpa only [length_encNat_eq_size, encBits_apply, encBool_apply, K_cfg, d] using
      honest_cfg_bounds eS M (hM x) t_idx
  have hB_le_L : K_cfg * (cM * (s x.length + 1) + x.length.size + 2) ≤ L := by
    have h1 := hC_mB x.length
    dsimp only at h1
    have h2 : K_cfg * (cM * (s x.length + 1) + x.length.size + 2) ≤
        m_fn x.length * (K_cfg * (cM * (s x.length + 1) + x.length.size + 2) + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [m_fn] at h2
    omega
  have hrStep_hon (w : List Bool) (hw_len : w.length = 2 * (D + 1) * L) (t_idx : ℕ) :
      let c := (stepOut d (x.map eBit))^[t_idx] (init d, [])
      rStep (repeatPow2 k_clk (true :: (x ++ w)), delimit x ++ eCfgOut c) =
        eCfgOut (stepOut d (x.map eBit) c) :=
    nep_rStep_honest_eq hM_step hw_len ((hcfg_hon t_idx).1.trans hB_le_L)
      (hcfg_hon t_idx).2.1 (hcfg_hon t_idx).2.2.1 (hcfg_hon t_idx).2.2.2
  constructor
  · intro hx
    set T_x := cM * (t x.length + 1)
    set B_cfg := K_cfg * (cM * (s x.length + 1) + x.length.size + 2)
    let m_use : ℕ := if N₀ ≤ x.length then m_fn x.length else T_x + 1
    have hm_use1 : 1 ≤ m_use := by
      dsimp only [m_use, m_fn]
      split_ifs <;> omega
    have hm_use_T : T_x ≤ m_use ^ (D + 1) := by
      dsimp only [m_use]
      split_ifs with hge
      · exact hN₀ x.length hge
      · exact (Nat.le_succ T_x).trans (Nat.le_self_pow (Nat.succ_ne_zero D) _)
    have hL_use : 2 * (m_use * (2 * B_cfg + 1)) + 2 * B_cfg + 8 ≤ L :=
      nep_L_use_bound (c_nep := c_nep) hrq (Nat.succ_pos _) (ht x.length) (hs x.length)
        (hC_mB x.length) hL_ge_n
        ((Nat.le_add_left c_nep _).trans (by simpa only [encBits_apply, id_eq] using hL))
        (by dsimp only [c_nep]; linarith)
    have hacc : ((stepOut d (x.map eBit))^[T_x] (init d, [])).2 = [eBit true] := by
      have hout : ((stepOut d (x.map eBit))^[T_x] (init d, [])).2 =
          (M.runFrom (M.initCfg x) T_x).output.map eBit :=
        congrArg Prod.fst (simulate_desc eS eBit M x T_x)
      have hMx := (hM x).runFrom_of_le (J := T_x) (by simp only [encBits_apply]; exact le_rfl)
      rw [encBits_apply] at hMx
      rw [hout, hMx.2]
      simp [indicator, hx]
    exact nepTopVerifier_complete d rStep D k_clk x T_x L m_use B_cfg hm_use1 hm_use_T hL_use
      (fun t => (hcfg_hon t).1) hrStep_hon hacc
  · intro hAlt
    obtain ⟨t_end, hout_eq⟩ := nepTopVerifier_sound d rStep D k_clk x L hrStep_hon hAlt
    have hout_M : (M.runFrom (M.initCfg x) t_end).output.map eBit = [eBit true] :=
      (congrArg Prod.fst (simulate_desc eS eBit M x t_end)).symm.trans hout_eq
    have hpre_map : [eBit true] <+: [indicator A x].map eBit :=
      hout_M ▸ (ComputesInTimeAndSpace.output_runFrom_prefix (hM x) t_end).map eBit
    simp only [List.map_cons, List.map_nil] at hpre_map
    obtain ⟨_, hr_tail⟩ := hpre_map
    have hind_true : indicator A x = true := (eBit.injective (List.cons.inj hr_tail).1).symm
    by_contra hnot
    simp [indicator, hnot] at hind_true

/-- **Nepomnjascii's theorem (`TISP((n + 1) ^ k, ⌊n ^ (1 - ε)⌋₊) ⊆ Σ_c TIME(n)`):**
for every `k : ℕ` and real `ε > 0`, there exists a constant `c : ℕ` such that
`TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆ SigmaKTIME c encBits id`
([Nepomnjascii1970]; [FortnowVanMelkebeek2000]). -/
theorem TISP_subset_SigmaKTIME_linear_of_sublinear_space (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ,
      TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆
        SigmaKTIME c encBits id := by
  obtain ⟨q, hqR⟩ := exists_nat_gt (1 / ε)
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < q := lt_trans (one_div_pos.mpr hε) hqR
    exact_mod_cast this
  let r : ℕ := q - 1
  have hrq : r < q := by dsimp only [r]; omega
  have hexp_le : (1 - ε) * (q : ℝ) ≤ (r : ℝ) := by
    have h1' : 1 < (q : ℝ) * ε := (div_lt_iff₀ hε).mp hqR
    have hr_cast : (r : ℝ) = (q : ℝ) - 1 := by
      dsimp only [r]; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hr_cast]; nlinarith
  refine ⟨2 * (2 * q * k + 2 * q + 2), ?_⟩
  refine TISP_subset_SigmaKTIME_linear_of_rpow (C := 1) (k := k) (r := r) (q := q)
    hrq (fun n => by simp) (fun n => ?_)
  simpa only [one_mul] using floor_rpow_pow_le_succ_pow hexp_le n

/-- **Nepomnjascii's theorem into native alternating linear time (`ATIME`):**
for every `k : ℕ` and real `ε > 0`,
`TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆ ATIME encBits id`. -/
theorem TISP_subset_ATIME_linear_of_sublinear_space (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    TISP encBits (fun n => (n + 1) ^ k) (fun n => ⌊(n : ℝ) ^ (1 - ε)⌋₊) ⊆ ATIME encBits id :=
  let ⟨_, hsub⟩ := TISP_subset_SigmaKTIME_linear_of_sublinear_space k hε
  hsub.trans SigmaKTIME_id_subset_ATIME

end Cslib.Complexity
