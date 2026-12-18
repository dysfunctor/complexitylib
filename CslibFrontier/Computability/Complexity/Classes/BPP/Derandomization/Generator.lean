/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Derandomization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Computing the Nisan–Wigderson generator

The derandomization of `BPP` with the Nisan–Wigderson generator is uniform: a deterministic
machine runs the verifier on the output of the generator for every seed and takes the majority
[NisanWigderson1994], [Arora and Barak, Chapter 20][AroraBarak09]. This file certifies that
computation in polynomial time, `Turing.MultiTapeTM.ComputableInPolyTime`.

Polynomial time is measured in the length of the instance, while the seeds have logarithmic
length `ℓ`, the hard function is evaluated on words of logarithmic length `n`, and the hard function
is only computable in time `T n`, exponential in `n`. The certificates therefore take polynomial
bounds on `2 ^ ℓ` and on `T n` as functions of the instance:

* a problem in `Cslib.Complexity.DTIME encBits t` has a Boolean decider computable within
  time and space `O(t n)` (`Cslib.Complexity.exists_computableInO_of_mem_DTIME`);
* such a decider, applied to words cut to a computed length `n`, runs in polynomial time when
  `T n` is polynomially bounded
  (`Turing.MultiTapeTM.ComputableInOWithOutput.computableInPolyTime_take`);
* the greedy design of `Cslib.Crypto.PRG.NisanWigderson.greedyMasks` is a loop over the `2 ^ ℓ`
  masks of length `ℓ` that keeps at most one more mask per step
  (`Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_greedyMasks`);
* the generator on lists `Cslib.Crypto.PRG.NisanWigderson.listGenerator` reads each block with
  `Cslib.Crypto.PRG.NisanWigderson.restrictMask` and evaluates the hard function
  (`Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_listGenerator`).

On pairs of an instance and a seed, the generator with computed parameters is polynomial-time
(`Cslib.Complexity.computableInPolyTime_listGenerator_greedyMasks`), so the seed-enumeration
decider `Cslib.Complexity.seedDecider` over it runs in polynomial time
(`Cslib.Complexity.computableInPolyTime_seedDecider`). Its correctness is the subject of
`Cslib.Complexity.BPP_subset_P_of_isAverageCaseHard`.

## Main results

* `Cslib.Complexity.exists_computableInO_of_mem_DTIME`: deterministic time classes have
  deciders within the same time and space bound, up to constant factors.
* `Turing.MultiTapeTM.ComputableInOWithOutput.computableInPolyTime_take`: evaluation of a
  function computable in time `T n` on words of polynomially bounded `T n`.
* `Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_greedyMasks`,
  `Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_listGenerator`: the greedy design
  and the generator in polynomial time, when `2 ^ ℓ` and `T n` are polynomially bounded.
* `Cslib.Complexity.computableInPolyTime_listGenerator_greedyMasks`: the generator with computed
  parameters, on pairs of an instance and a seed, in polynomial time.

## References

* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 20
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

/-- **Deterministic time classes have deciders within time and space `O(t n)`.** A problem
decided within time `O(t n)`, by a machine with any space bound, has a Boolean decider computable
within time and space `O(t n)`: time bounds space up to a linear factor. -/
theorem exists_computableInO_of_mem_DTIME {A : Set (List Bool)} {t : ℕ → ℕ}
    (h : A ∈ DTIME encBits t) :
    ∃ g : List Bool → Bool, (∀ y, y ∈ A ↔ g y = true) ∧
      ComputableInOWithOutput g encBits encBool (fun y => t y.length) fun y => t y.length := by
  obtain ⟨c₁, c₂, hA⟩ := h
  obtain ⟨g, hg, hgA⟩ := decidableInTimeAndSpace_iff.mp hA
  obtain ⟨c, hg⟩ := hg.exists_space_linear
  set K := c * (c₁ + c₂) + (c₁ + c₂) + c + 1
  refine ⟨g, hgA, ComputableInOWithOutput.of_bounds hg K (fun y => ?_) (fun y => ?_) fun y => ?_⟩
  · simp only [encBits_apply]
    dsimp only [K]
    ring_nf
    omega
  · simp only [encBits_apply]
    dsimp only [K]
    ring_nf
    omega
  · simp only [encBool_apply, List.length_singleton]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

end Cslib.Complexity

namespace Turing.MultiTapeTM

/-- **Evaluation on short words.** Let `g` be computable within time and space `O(T n)` on words
of length `n`, for a monotone `T`. Then cutting a word to a computed length `cut x` and applying
`g` is polynomial-time in the pair of `x` and the word, provided `T (cut x)` is polynomially
bounded in the length of `x`. -/
theorem ComputableInOWithOutput.computableInPolyTime_take {γ β : Type} {encIn : γ ↪ List Bool}
    {encOut : β ↪ List Bool} {g : List Bool → β} {T : ℕ → ℕ} (hT : Monotone T)
    (hg : ComputableInOWithOutput g encBits encOut (fun y => T y.length) fun y => T y.length)
    {cut : γ → ℕ} (hcut : ComputableInPolyTime cut encIn encUnary)
    (hbound : PolyBounded (fun x => (encIn x).length) fun x => T (cut x)) :
    ComputableInPolyTime (fun p : γ × List Bool => g (p.2.take (cut p.1)))
      (encProd encIn encBits) encOut := by
  have htake : ComputableInPolyTime (fun p : γ × List Bool => p.2.take (cut p.1))
      (encProd encIn encBits) encBits := by polytime
  obtain ⟨T₁, S₁, hT₁, hS₁, h₁⟩ := htake.exists_computableInO
  have hfst : PolyBounded (fun p : γ × List Bool => (encProd encIn encBits p).length)
      fun p => T (cut p.1) := hbound.comp (by growth_poly)
  have hTcut : PolyBounded (fun p : γ × List Bool => (encProd encIn encBits p).length)
      fun p => T (p.2.take (cut p.1)).length :=
    hfst.mono fun p => hT (List.length_take_le _ _)
  exact (hg.comp h₁).computableInPolyTime (hT₁.add hTcut) (hS₁.add hTcut)

end Turing.MultiTapeTM

namespace Cslib.Crypto.PRG.NisanWigderson

open Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- Counting the common ones of two masks is polynomial-time. -/
private theorem computableInPolyTime_overlapCount :
    ComputableInPolyTime (fun p : List Bool × List Bool => overlapCount p.1 p.2)
      (encProd encBits encBits) encUnary := by
  unfold overlapCount
  fun_prop

/-- Reading the bits of a word at the ones of a mask is polynomial-time. -/
private theorem computableInPolyTime_restrictMask :
    ComputableInPolyTime (fun p : List Bool × List Bool => restrictMask p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold restrictMask
  fun_prop

private theorem greedyStep_eq (n a : ℕ) (kept : List (List Bool)) (w : List Bool) :
    greedyStep n a kept w =
      if (decide (w.count true = n) && kept.all fun v => decide (overlapCount w v ≤ a)) then
        kept ++ [w] else kept := by
  simp [greedyStep, Bool.and_eq_true, List.all_eq_true]

private theorem computableInPolyTime_greedyStep : ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × List (List Bool)) × List Bool => greedyStep p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encProd (encProd (encProd encUnary encUnary) (encList encBits)) encBits)
    (encList encBits) := by
  simp only [greedyStep_eq]
  have := computableInPolyTime_overlapCount
  fun_prop

/-- **The greedy design in polynomial time.** With computed seed length `seed x`, block size
`block x` and overlap bound `overlap x`, the greedy design is polynomial-time in `x` when
`2 ^ seed x` is polynomially bounded: the loop runs over `2 ^ seed x` masks and keeps at most as
many. -/
theorem computableInPolyTime_greedyMasks {seed block overlap : γ → ℕ}
    (hseed : ComputableInPolyTime seed encIn encUnary)
    (hblock : ComputableInPolyTime block encIn encUnary)
    (hoverlap : ComputableInPolyTime overlap encIn encUnary)
    (hbudget : PolyBounded (fun x => (encIn x).length) fun x => 2 ^ seed x) :
    ComputableInPolyTime (fun x => greedyMasks (seed x) (block x) (overlap x)) encIn
      (encList encBits) := by
  unfold greedyMasks
  refine foldlWith_of_bounded_growth (encA := encBits) (par := fun x => (block x, overlap x))
    (step := fun p kept w => greedyStep p.1 p.2 kept w) (growth := fun x => 2 * seed x + 1)
    (hblock.prod hoverlap)
    (bitsEnumList_of_polyBounded hseed hbudget) (.const [])
    computableInPolyTime_greedyStep
    ((hseed.polyBounded.mul (.const 2)).add (.const 1) |>.mono fun x => by simp [Nat.mul_comm])
    fun x kept w hw => ?_
  have hw : w.length = seed x := Cslib.BitString.mem_enumList.1 hw
  simp only [greedyStep]
  split
  · simp [length_encList, hw]
  · exact Nat.le_add_right _ _

/-- **The generator on lists in polynomial time.** Let `g` be computable within time and space
`O(T n)` on words of length `n`, for a monotone `T`. With computed block size `block x`,
masks `masks x` and seed `seed x`, the generator on lists is polynomial-time in `x` when
`T (block x)` is polynomially bounded. -/
theorem computableInPolyTime_listGenerator {g : List Bool → Bool} {T : ℕ → ℕ}
    (hT : Monotone T)
    (hg : ComputableInOWithOutput g encBits encBool (fun y => T y.length) fun y => T y.length)
    {block : γ → ℕ} {masks : γ → List (List Bool)} {seed : γ → List Bool}
    (hblock : ComputableInPolyTime block encIn encUnary)
    (hmasks : ComputableInPolyTime masks encIn (encList encBits))
    (hseed : ComputableInPolyTime seed encIn encBits)
    (hbudget : PolyBounded (fun x => (encIn x).length) fun x => T (block x)) :
    ComputableInPolyTime (fun x => listGenerator g (block x) (masks x) (seed x)) encIn
      encBits := by
  have heval := ComputableInOWithOutput.computableInPolyTime_take hT hg
    (hblock.comp (.fst encIn encBits)) (hbudget.comp (by growth_poly))
  have _ := computableInPolyTime_restrictMask
  polytime [listGenerator]

end Cslib.Crypto.PRG.NisanWigderson

namespace Cslib.Complexity

open Cslib.Crypto.PRG.NisanWigderson Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- **The Nisan–Wigderson generator with computed parameters in polynomial time.** Let `g` be
computable within time and space `O(T n)` on words of length `n`, for a monotone `T`. On pairs of
an instance `x` and a seed, the generator with blocks of `block x` positions, the first `out x`
masks of the greedy design with seeds of `seed x` bits and overlaps at most `overlap x`, is
polynomial-time when the parameters are polynomial-time in unary and `2 ^ seed x` and `T (block x)`
are polynomially bounded in the length of the instance. With
`Cslib.Complexity.computableInPolyTime_seedDecider` this runs the Nisan–Wigderson derandomization
in polynomial time. -/
theorem computableInPolyTime_listGenerator_greedyMasks {g : List Bool → Bool}
    {T : ℕ → ℕ} {seed block overlap out : α → ℕ} (hT : Monotone T)
    (hg : ComputableInOWithOutput g encBits encBool (fun y => T y.length) fun y => T y.length)
    (hseed : ComputableInPolyTime seed enc encUnary)
    (hblock : ComputableInPolyTime block enc encUnary)
    (hoverlap : ComputableInPolyTime overlap enc encUnary)
    (hout : ComputableInPolyTime out enc encUnary)
    (hseedBudget : PolyBounded (fun x => (enc x).length) fun x => 2 ^ seed x)
    (hblockBudget : PolyBounded (fun x => (enc x).length) fun x => T (block x)) :
    ComputableInPolyTime (fun p : α × List Bool => listGenerator g (block p.1)
      ((greedyMasks (seed p.1) (block p.1) (overlap p.1)).take (out p.1)) p.2)
      (encProd enc encBits) encBits := by
  have hfst : ∀ {u : α → ℕ}, PolyBounded (fun x => (enc x).length) u →
      PolyBounded (fun p : α × List Bool => (encProd enc encBits p).length) fun p => u p.1 :=
    fun hu => hu.comp (by growth_poly)
  have _ := computableInPolyTime_greedyMasks (hseed.comp (.fst enc encBits))
    (hblock.comp (.fst enc encBits)) (hoverlap.comp (.fst enc encBits)) (hfst hseedBudget)
  exact computableInPolyTime_listGenerator hT hg (by polytime) (by polytime) (by polytime)
    (hfst hblockBudget)

/-- Shared Nisan–Wigderson parameter estimate: under `hc : 0 < c`, `hτ3 : 3 ≤ τ`, and
`8 * (m + Tc + 5) ≤ 2 ^ τ`, the greedy design has at least `m` masks, the hybrid-circuit verifier
size fits below `2 ^ (4 * τ)`, and the distinguishing error `m / 2 ^ (4 * τ)` is below `1 / 6`. -/
theorem nw_design_and_size_bounds {c m Tc τ : ℕ} (hc : 0 < c) (hτ3 : 3 ≤ τ)
    (hBτ : 8 * (m + Tc + 5) ≤ 2 ^ τ) :
    m ≤ (greedyMasks ((2 ^ (8 * c + 1) + 1) * τ) (c * (4 * τ)) (τ - 1)).length ∧
    Tc + 2 + 1 + m * (2 ^ (τ - 1) * (2 * (τ - 1) + 3) + 1) + 1 ≤ 2 ^ (4 * τ) ∧
    (m : ℝ) < 1 / 6 * ((2 ^ (4 * τ) : ℕ) : ℝ) := by
  set b := 2 ^ (8 * c + 1) with hb
  set P := 2 ^ τ with hP
  have hP8 : 8 ≤ P := by nat_log
  have hc4 : c * 4 ≤ b + 1 := by nat_log
  have hlen : m ≤ (greedyMasks ((b + 1) * τ) (c * (4 * τ)) (τ - 1)).length := by
    refine le_length_greedyMasks (by omega) (by nlinarith) (by nlinarith) ?_
    have : m ≤ 2 ^ τ := by omega
    have : 2 * (c * (4 * τ)) + τ ≤ (8 * c + 1) * τ := by nlinarith
    nat_log
  have hY : 2 ^ (τ - 1) * (2 * (τ - 1) + 3) + 1 ≤ P ^ 2 := by
    have hQ : 2 ^ (τ - 1) * 2 = P := by rw [hP, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have := Nat.lt_two_pow_self (n := τ - 1); have := @Nat.one_le_two_pow (τ - 1)
    rw [← hQ]; nlinarith
  have h₂ : 8 * (m * P ^ 2) ≤ P ^ 3 :=
    calc 8 * (m * P ^ 2) = 8 * m * P ^ 2 := by ring
      _ ≤ P * P ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = P ^ 3 := by ring
  have h₃ : 8 * P ^ 3 ≤ P ^ 4 := by
    rw [pow_succ P 3, mul_comm (P ^ 3)]; exact Nat.mul_le_mul_right _ hP8
  have h₄ : P ≤ P ^ 4 := Nat.le_self_pow (by norm_num) P
  have h₁ := Nat.mul_le_mul_left m hY
  have h6m : 6 * m < 2 ^ (4 * τ) := by rw [mul_comm 4 τ, pow_mul, ← hP]; omega
  refine ⟨hlen, by rw [mul_comm 4 τ, pow_mul, ← hP]; omega, ?_⟩
  have h6m' : (6 * m : ℝ) < ((2 ^ (4 * τ) : ℕ) : ℝ) := by exact_mod_cast h6m
  linarith

end Cslib.Complexity
