/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.O2P
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo

import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Time-bounded symmetric and oblivious alternation (`S₂TIME`, `O₂TIME`)

This module mirrors `Cslib.Complexity.SigmaTwoTIME` for symmetric alternation (`S₂TIME`) and
oblivious symmetric alternation (`O₂TIME`), and defines the linear-exponential classes `S₂E` and
`O₂E` [Canetti1996], [ChakaravarthyRoy2006], [Li2024], [GajulapalliLiVolkovich2024].

A problem `A` lies in `S2TIME enc t` (respectively `O2TIME enc t`) when a verifier `V`, computable
within linear time and space on the encoded triples `(a, (y, z))`, decides membership for every
certificate length `L ≥ c * t |enc a| + c` via irrefutable YES/NO witnesses `y, z` of length `L`
(depending only on `|enc a|` and `L` in the oblivious class `O2TIME`).

## Main definitions

* `Cslib.Complexity.S2TIME`, `Cslib.Complexity.O2TIME`: time-bounded symmetric and oblivious
  alternation.
* `Cslib.Complexity.S2E`, `Cslib.Complexity.O2E`: linear-exponential symmetric and oblivious
  alternation.

## Main results

* `Cslib.Complexity.mem_S2TIME_of_time_le`, `Cslib.Complexity.mem_O2TIME_of_time_le`: clocking a
  verifier whose time bound is linear once certificates are long enough.
* `Cslib.Complexity.S2TIME_mono`, `Cslib.Complexity.O2TIME_mono`,
  `Cslib.Complexity.O2TIME_subset_S2TIME`, `Cslib.Complexity.S2TIME_subset_SigmaTwoTIME`,
  `Cslib.Complexity.compl_mem_S2TIME_iff`, `Cslib.Complexity.compl_mem_O2TIME_iff`: monotonicity,
  basic inclusions, and complement closure.
* `Cslib.Complexity.mem_S2P_iff_exists_mem_S2TIME`,
  `Cslib.Complexity.mem_O2P_iff_exists_mem_O2TIME`: `S₂P = ⋃ₖ S₂TIME(n ^ k)` and
  `O₂P = ⋃ₖ O₂TIME(n ^ k)`.
* `Cslib.Complexity.O2E_eq_S2E`: `O₂E = S₂E` on bitstrings by packing all `2 ^ n` witnesses at
  input length `n` into a single oblivious witness [GajulapalliLiVolkovich2024].
* `Cslib.Complexity.O2TIME_subset_SIZE_sq`: quadratic tableau circuit bound
  `O₂TIME(t) ⊆ SIZE(O((t(n) + n + 1) ^ 2))` via `exists_complexity_slice_le_of_computableInTime`.

## References

* [R. Canetti, *More on BPP and the polynomial-time hierarchy*][Canetti1996]
* [V. T. Chakaravarthy and S. Roy, *Oblivious Symmetric Alternation*][ChakaravarthyRoy2006]
* [Z. Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly
  Uniform*][Li2024]
* [K. Gajulapalli, Z. Li, and I. Volkovich, *Oblivious Complexity Classes Revisited: Lower Bounds
  and Hierarchies*][GajulapalliLiVolkovich2024]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- **Time-bounded symmetric alternation `S₂TIME(t)`**: problems `A` with a verifier `V`,
computable within linear time and space on encoded triples `(a, (y, z))`, and a constant `c` such
that for every certificate length `L ≥ c * t |enc a| + c`, members admit an irrefutable YES
witness `y` of length `L` and non-members admit an irrefutable NO witness `z` of length `L`. -/
@[expose] def S2TIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (V : α × (List Bool × List Bool) → Bool) (c : ℕ),
    ComputableInOWithOutput V (encCertTriple enc) encBool
      (fun x => (encCertTriple enc x).length)
      (fun x => (encCertTriple enc x).length) ∧
    ∀ a L, c * t (enc a).length + c ≤ L →
      (a ∈ A → ∃ y : List Bool, y.length = L ∧
        ∀ z : List Bool, z.length = L → V (a, (y, z)) = true) ∧
      (a ∉ A → ∃ z : List Bool, z.length = L ∧
        ∀ y : List Bool, y.length = L → V (a, (y, z)) = false)}

/-- **Time-bounded oblivious symmetric alternation `O₂TIME(t)`**: problems `A` with a linear-time
verifier `V` and constant `c` such that for every input length `n` and every certificate length
`L ≥ c * t n + c`, there exist oblivious witnesses `y, z` of length `L` depending only on `n` and
`L` that decide every instance `a` with `|enc a| = n` [GajulapalliLiVolkovich2024]. -/
@[expose] def O2TIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (V : α × (List Bool × List Bool) → Bool) (c : ℕ),
    ComputableInOWithOutput V (encCertTriple enc) encBool
      (fun x => (encCertTriple enc x).length)
      (fun x => (encCertTriple enc x).length) ∧
    ∀ n L, c * t n + c ≤ L → ∃ y z : List Bool, y.length = L ∧ z.length = L ∧
      ∀ a, (enc a).length = n →
        (a ∈ A → ∀ z' : List Bool, z'.length = L → V (a, (y, z')) = true) ∧
        (a ∉ A → ∀ y' : List Bool, y'.length = L → V (a, (y', z)) = false)}

/-- Linear-exponential symmetric alternation `S₂E = ⋃_c S₂TIME(2 ^ (c * n))`
[Li2024], [GajulapalliLiVolkovich2024]. -/
@[expose] def S2E (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, S2TIME enc (fun n => 2 ^ (c * n))

/-- Linear-exponential oblivious symmetric alternation `O₂E = ⋃_c O₂TIME(2 ^ (c * n))`
[GajulapalliLiVolkovich2024]. -/
@[expose] def O2E (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, O2TIME enc (fun n => 2 ^ (c * n))

/-! ### Clocking, monotonicity, inclusions, and complement closure -/

/-- Membership in `S₂TIME` from a verifier that is linear once the certificates are long enough. -/
theorem mem_S2TIME_of_time_le {A : Set α} {t : ℕ → ℕ}
    {V : α × (List Bool × List Bool) → Bool} {T S : α × (List Bool × List Bool) → ℕ} {c K : ℕ}
    (hV : ComputableInOWithOutput V (encCertTriple enc) encBool T S)
    (hT : ∀ a L, c * t (enc a).length + c ≤ L → ∀ y z : List Bool, y.length = L →
      z.length = L →
        T (a, (y, z)) ≤ K * (encCertTriple enc (a, (y, z))).length + K)
    (hA : ∀ a L, c * t (enc a).length + c ≤ L →
      (a ∈ A → ∃ y : List Bool, y.length = L ∧
        ∀ z : List Bool, z.length = L → V (a, (y, z)) = true) ∧
      (a ∉ A → ∃ z : List Bool, z.length = L ∧
        ∀ y : List Bool, y.length = L → V (a, (y, z)) = false)) :
    A ∈ S2TIME enc t := by
  obtain ⟨g, hg, hgV⟩ := hV.exists_linear_eq_of_time_le K
  refine ⟨g, c, hg, fun a L hL => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨y, hy, hVy⟩ := (hA a L hL).1 ha
    exact ⟨y, hy, fun z hz => (hgV _ (hT a L hL y z hy hz)).trans (hVy z hz)⟩
  · obtain ⟨z, hz, hVz⟩ := (hA a L hL).2 ha
    exact ⟨z, hz, fun y hy => (hgV _ (hT a L hL y z hy hz)).trans (hVz y hy)⟩

/-- Membership in `O₂TIME` from a verifier that is linear once the certificates are long enough. -/
theorem mem_O2TIME_of_time_le {A : Set α} {t : ℕ → ℕ}
    {V : α × (List Bool × List Bool) → Bool} {T S : α × (List Bool × List Bool) → ℕ} {c K : ℕ}
    (hV : ComputableInOWithOutput V (encCertTriple enc) encBool T S)
    (hT : ∀ a L, c * t (enc a).length + c ≤ L → ∀ y z : List Bool, y.length = L →
      z.length = L →
        T (a, (y, z)) ≤ K * (encCertTriple enc (a, (y, z))).length + K)
    (hA : ∀ n L, c * t n + c ≤ L → ∃ y z : List Bool, y.length = L ∧ z.length = L ∧
      ∀ a, (enc a).length = n →
        (a ∈ A → ∀ z' : List Bool, z'.length = L → V (a, (y, z')) = true) ∧
        (a ∉ A → ∀ y' : List Bool, y'.length = L → V (a, (y', z)) = false)) :
    A ∈ O2TIME enc t := by
  obtain ⟨g, hg, hgV⟩ := hV.exists_linear_eq_of_time_le K
  refine ⟨g, c, hg, fun n L hL => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hA n L hL
  refine ⟨y, z, hy, hz, fun a ha => ⟨fun hmem z' hz' => ?_, fun hnot y' hy' => ?_⟩⟩
  · exact (hgV _ (hT a L (ha ▸ hL) y z' hy hz')).trans ((hspec a ha).1 hmem z' hz')
  · exact (hgV _ (hT a L (ha ▸ hL) y' z hy' hz)).trans ((hspec a ha).2 hnot y' hy')

/-- `S₂TIME` depends on the time bound only up to a multiplicative and additive constant. -/
theorem S2TIME_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : S2TIME enc t₁ ⊆ S2TIME enc t₂ := by
  rintro A ⟨V, c, hV, hA⟩
  refine ⟨V, c * C + c, hV, fun a L hL => hA a L ?_⟩
  have := Nat.mul_le_mul_left c (h (enc a).length)
  rw [Nat.mul_add, ← Nat.mul_assoc] at this
  rw [Nat.add_mul] at hL
  omega

/-- `S₂TIME` is monotone in the time bound. -/
theorem S2TIME_mono {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    S2TIME enc t₁ ⊆ S2TIME enc t₂ :=
  S2TIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- `O₂TIME` depends on the time bound only up to a multiplicative and additive constant. -/
theorem O2TIME_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : O2TIME enc t₁ ⊆ O2TIME enc t₂ := by
  rintro A ⟨V, c, hV, hA⟩
  refine ⟨V, c * C + c, hV, fun n L hL => hA n L ?_⟩
  have := Nat.mul_le_mul_left c (h n)
  rw [Nat.mul_add, ← Nat.mul_assoc] at this
  rw [Nat.add_mul] at hL
  omega

/-- `O₂TIME` is monotone in the time bound. -/
theorem O2TIME_mono {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    O2TIME enc t₁ ⊆ O2TIME enc t₂ :=
  O2TIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- **`O₂TIME(t) ⊆ S₂TIME(t)`**. -/
theorem O2TIME_subset_S2TIME {t : ℕ → ℕ} : O2TIME enc t ⊆ S2TIME enc t := by
  rintro A ⟨V, c, hV, hA⟩
  refine ⟨V, c, hV, fun a L hL => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hA (enc a).length L hL
  exact ⟨fun ha => ⟨y, hy, (hspec a rfl).1 ha⟩, fun ha => ⟨z, hz, (hspec a rfl).2 ha⟩⟩

/-- **`S₂TIME(t) ⊆ Σ₂TIME(t)`**. -/
theorem S2TIME_subset_SigmaTwoTIME {t : ℕ → ℕ} : S2TIME enc t ⊆ SigmaTwoTIME enc t := by
  rintro A ⟨V, c, hV, hA⟩
  refine mem_SigmaTwoTIME_iff.2 ⟨V, c, hV, fun a L hL => ⟨(hA a L hL).1, fun ⟨y, hy, hVy⟩ => ?_⟩⟩
  by_contra ha
  obtain ⟨z, hz, hVz⟩ := (hA a L hL).2 ha
  exact Bool.false_ne_true ((hVz y hy).symm.trans (hVy z hz))

private theorem computableInO_swapBlocks :
    ComputableInOWithOutput (fun x : α × (List Bool × List Bool) => (x.1, (x.2.2, x.2.1)))
      (encCertTriple enc) (encCertTriple enc)
      (fun x => (encCertTriple enc x).length) (fun x => (encCertTriple enc x).length) := by
  have hpair := ComputableInOWithOutput.snd enc (encProd encBits encBits)
  have hy := (ComputableInOWithOutput.fst encBits encBits).comp_linear hpair
  have hz := (ComputableInOWithOutput.snd encBits encBits).comp_linear hpair
  exact ((ComputableInOWithOutput.fst enc (encProd encBits encBits)).prod (hz.prod hy)).mono 4
    (fun _ => by dsimp only [encCertTriple]; omega)
    (fun _ => by dsimp only [encCertTriple]; omega)

private theorem compl_mem_S2TIME {A : Set α} {t : ℕ → ℕ} (hA : A ∈ S2TIME enc t) :
    Aᶜ ∈ S2TIME enc t := by
  obtain ⟨V, c, hV, hS⟩ := hA
  refine ⟨fun x => !V (x.1, (x.2.2, x.2.1)), c,
    (hV.comp_linear computableInO_swapBlocks).not', fun a L hL => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨z, hz, hVz⟩ := (hS a L hL).2 ha
    exact ⟨z, hz, fun y hy => by simp [hVz y hy]⟩
  · rw [Set.mem_compl_iff, not_not] at ha
    obtain ⟨y, hy, hVy⟩ := (hS a L hL).1 ha
    exact ⟨y, hy, fun z hz => by simp [hVy z hz]⟩

/-- `S₂TIME(t)` is closed under complement. -/
theorem compl_mem_S2TIME_iff {A : Set α} {t : ℕ → ℕ} : Aᶜ ∈ S2TIME enc t ↔ A ∈ S2TIME enc t :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_S2TIME h, compl_mem_S2TIME⟩

private theorem compl_mem_O2TIME {A : Set α} {t : ℕ → ℕ} (hA : A ∈ O2TIME enc t) :
    Aᶜ ∈ O2TIME enc t := by
  obtain ⟨V, c, hV, hO⟩ := hA
  refine ⟨fun x => !V (x.1, (x.2.2, x.2.1)), c,
    (hV.comp_linear computableInO_swapBlocks).not', fun n L hL => ?_⟩
  obtain ⟨y, z, hy, hz, hspec⟩ := hO n L hL
  refine ⟨z, y, hz, hy, fun a ha => ⟨fun hmem y' hy' => ?_, fun hnot z' hz' => ?_⟩⟩
  · simp [(hspec a ha).2 hmem y' hy']
  · rw [Set.mem_compl_iff, not_not] at hnot
    simp [(hspec a ha).1 hnot z' hz']

/-- `O₂TIME(t)` is closed under complement. -/
theorem compl_mem_O2TIME_iff {A : Set α} {t : ℕ → ℕ} : Aᶜ ∈ O2TIME enc t ↔ A ∈ O2TIME enc t :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_O2TIME h, compl_mem_O2TIME⟩

/-! ### Polynomial-time unions: `S₂P = ⋃ₖ S₂TIME(n ^ k)` and `O₂P = ⋃ₖ O₂TIME(n ^ k)` -/

private theorem computableInPolyTime_splitCert {V : α × (List Bool × List Bool) → Bool}
    (hV : ComputableInOWithOutput V (encCertTriple enc) encBool
      (fun x => (encCertTriple enc x).length) (fun x => (encCertTriple enc x).length))
    (p : Polynomial ℕ) :
    ComputableInPolyTime (fun x : α × List Bool =>
      V (x.1, (x.2.take (p.eval (enc x.1).length), x.2.drop (p.eval (enc x.1).length))))
      (encProd enc encBits) encBool := by
  have hVp : ComputableInPolyTime V (encCertTriple enc) encBool :=
    hV.computableInPolyTime .self .self
  polytime

/-- **`S₂P = ⋃ₖ S₂TIME(n ^ k)`**. -/
theorem mem_S2P_iff_exists_mem_S2TIME {A : Set α} :
    A ∈ S2P enc ↔ ∃ k, A ∈ S2TIME enc (· ^ k) := by
  constructor
  · rintro ⟨p₁, p₂, V, hV, hS⟩
    obtain ⟨c₀, d₀, _, _, hVcut, hlen, htime⟩ := exists_cutBlocks_computableInO (p₁ := p₁)
      (p₂ := p₂) hV
    refine ⟨d₀, mem_S2TIME_of_time_le (c := c₀ * 2 ^ d₀) (K := 8) hVcut htime fun a L hL => ?_⟩
    have hsum := hlen (enc a).length L hL
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨y₀, hy₀, hVy₀⟩ := (hS a).1 ha
      refine ⟨y₀ ++ List.replicate (L - y₀.length) false, ?_, fun z hz => ?_⟩
      · rw [List.length_append, List.length_replicate]
        omega
      · dsimp only
        rw [List.take_left' hy₀]
        exact hVy₀ _ (by rw [List.length_take, hz, Nat.min_eq_left (by omega)])
    · obtain ⟨z₀, hz₀, hVz₀⟩ := (hS a).2 ha
      refine ⟨z₀ ++ List.replicate (L - z₀.length) false, ?_, fun y hy => ?_⟩
      · rw [List.length_append, List.length_replicate]
        omega
      · dsimp only
        rw [List.take_left' hz₀]
        exact hVz₀ _ (by rw [List.length_take, hy, Nat.min_eq_left (by omega)])
  · rintro ⟨k, V, c, hV, hS⟩
    let p : Polynomial ℕ := Polynomial.C c * Polynomial.X ^ k + Polynomial.C c
    refine ⟨p, p, _, computableInPolyTime_splitCert hV p, fun a => ?_⟩
    obtain ⟨h1, h2⟩ := hS a (p.eval (enc a).length) (by simp [p])
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨y, hy, hVy⟩ := h1 ha
      refine ⟨y, hy, fun z hz => ?_⟩
      dsimp only
      rw [List.take_left' hy, List.drop_left' hy]
      exact hVy z hz
    · obtain ⟨z, hz, hVz⟩ := h2 ha
      refine ⟨z, hz, fun y hy => ?_⟩
      dsimp only
      rw [List.take_left' hy, List.drop_left' hy]
      exact hVz y hy

/-- **`O₂P = ⋃ₖ O₂TIME(n ^ k)`**. -/
theorem mem_O2P_iff_exists_mem_O2TIME {A : Set α} :
    A ∈ O2P enc ↔ ∃ k, A ∈ O2TIME enc (· ^ k) := by
  constructor
  · rintro ⟨p₁, p₂, V, hV, hO⟩
    obtain ⟨c₀, d₀, _, _, hVcut, hlen, htime⟩ := exists_cutBlocks_computableInO (p₁ := p₁)
      (p₂ := p₂) hV
    refine ⟨d₀, mem_O2TIME_of_time_le (c := c₀ * 2 ^ d₀) (K := 8) hVcut htime fun n L hL => ?_⟩
    have hsum := hlen n L hL
    obtain ⟨y₀, z₀, hy₀, hz₀, hspec⟩ := hO n
    refine ⟨y₀ ++ List.replicate (L - y₀.length) false, z₀ ++ List.replicate (L - z₀.length) false,
      by rw [List.length_append, List.length_replicate]; omega,
      by rw [List.length_append, List.length_replicate]; omega,
      fun a ha => ⟨fun hmem z' hz' => ?_, fun hnot y' hy' => ?_⟩⟩
    · dsimp only
      rw [ha, List.take_left' hy₀]
      exact (hspec a ha).1 hmem _ (by rw [List.length_take, hz', Nat.min_eq_left (by omega)])
    · dsimp only
      rw [ha, List.take_left' hz₀]
      exact (hspec a ha).2 hnot _ (by rw [List.length_take, hy', Nat.min_eq_left (by omega)])
  · rintro ⟨k, V, c, hV, hO⟩
    let p : Polynomial ℕ := Polynomial.C c * Polynomial.X ^ k + Polynomial.C c
    refine ⟨p, p, _, computableInPolyTime_splitCert hV p, fun n => ?_⟩
    obtain ⟨y, z, hy, hz, hspec⟩ := hO n (p.eval n) (by simp [p])
    refine ⟨y, z, hy, hz, fun a ha => ⟨fun hmem z' hz' => ?_, fun hnot y' hy' => ?_⟩⟩
    · dsimp only
      rw [ha, List.take_left' hy, List.drop_left' hy]
      exact (hspec a ha).1 hmem z' hz'
    · dsimp only
      rw [ha, List.take_left' hy', List.drop_left' hy']
      exact (hspec a ha).2 hnot y' hy'

/-! ### `O₂E = S₂E` -/

/-- Pack witnesses of length `L₀` for all `k`-bit strings satisfying `P` into a length-`L` flat
table (`2 ^ k ≤ N`, `N * L₀ ≤ L`) so slicing at offset `BitString.binaryValue u * L₀` recovers
`u`'s witness. -/
private theorem exists_packed_binary_witness {P : List Bool → Prop}
    {R : List Bool → List Bool → Prop} {k N L₀ L : ℕ}
    (hN : 2 ^ k ≤ N) (hL : N * L₀ ≤ L)
    (hex : ∀ u : List Bool, u.length = k → P u → ∃ v : List Bool, v.length = L₀ ∧ R u v) :
    ∃ T : List Bool, T.length = L ∧
      ∀ u : List Bool, u.length = k → P u →
        R u ((T.drop (BitString.binaryValue u * L₀)).take L₀) := by
  classical
  let row (i : Fin N) : List Bool :=
    if h : i.val < 2 ^ k ∧ P (BitString.binaryWord k i.val) then
      Classical.choose (hex _ (BitString.length_binaryWord h.1) h.2)
    else List.replicate L₀ false
  have hrow_len (i : Fin N) : (row i).length = L₀ := by
    dsimp only [row]; split_ifs with h
    · exact (Classical.choose_spec (hex _ (BitString.length_binaryWord h.1) h.2)).1
    · exact List.length_replicate
  let T := (List.ofFn row).flatMap id ++ List.replicate (L - N * L₀) false
  have hTlen : T.length = L := by
    simp only [T, List.length_append, List.length_flatMap, List.map_ofFn, Function.comp_def,
      id_eq, hrow_len, List.ofFn_const, List.sum_replicate, smul_eq_mul, List.length_replicate,
      Nat.add_sub_of_le hL]
  refine ⟨T, hTlen, fun u hu hPu => ?_⟩
  have hv_lt : BitString.binaryValue u < 2 ^ k := hu ▸ BitString.binaryValue_lt_two_pow u
  have hv_N : BitString.binaryValue u < N := hv_lt.trans_le hN
  have hword : BitString.binaryWord k (BitString.binaryValue u) = u :=
    BitString.binaryValue_injective_of_length_eq
      ((BitString.length_binaryWord hv_lt).trans hu.symm)
      (BitString.binaryValue_binaryWord k _)
  have hdrop_ge : L₀ ≤ (T.drop (BitString.binaryValue u * L₀)).length := by
    rw [List.length_drop, hTlen]
    have hmul : (BitString.binaryValue u + 1) * L₀ ≤ N * L₀ := Nat.mul_le_mul_right L₀ hv_N
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hrow_eq : (T.drop (BitString.binaryValue u * L₀)).take L₀ =
      row ⟨BitString.binaryValue u, hv_N⟩ := by
    rw [← List.take_append_of_le_length (l₂ := List.replicate L₀ false) hdrop_ge]
    have hflat := BitString.listRow_flatMap_append id (List.ofFn row)
      (fun w hw => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact hrow_len i)
      (List.replicate (L - N * L₀) false) (BitString.binaryValue u) (by simpa using hv_N)
    simpa only [T, BitString.listRow, id_eq, List.getElem_ofFn] using hflat
  have hcond : BitString.binaryValue u < 2 ^ k ∧
      P (BitString.binaryWord k (BitString.binaryValue u)) := ⟨hv_lt, hword.symm ▸ hPu⟩
  rw [hrow_eq]; simp only [row, hcond, and_self, ↓reduceDIte]
  simpa only [hword] using
    (Classical.choose_spec (hex _ (BitString.length_binaryWord hcond.1) hcond.2)).2

/-- **`O₂E = S₂E` on bitstrings** [GajulapalliLiVolkovich2024, Corollary 37, p. 23:15]: at input
length `n`, packing all `2 ^ n` witnesses of length `L₀ = c * 2 ^ ((k + 1) * n) + c` into a single
oblivious witness of length `≥ 2 ^ ((k + 1) * n) * L₀` places every `S₂E` language in `O₂E`. -/
theorem O2E_eq_S2E : O2E encBits = S2E encBits := by
  refine Set.Subset.antisymm (Set.iUnion_mono fun _ => O2TIME_subset_S2TIME) ?_
  rintro A hA
  rw [S2E, Set.mem_iUnion] at hA
  obtain ⟨k, V, c, hV, hS⟩ := hA
  let f : List Bool × ℕ → ℕ × ℕ := fun p =>
    (c * p.2 + c, BitString.boundedBinaryValue p.2 p.1 * (c * p.2 + c))
  have hf : ComputableInPolyTime f (encProd encBits encUnary) (encProd encUnary encUnary) := by
    have hidx : ComputableInPolyTime (fun p : List Bool × ℕ => BitString.boundedBinaryValue p.2 p.1)
        (encProd encBits encUnary) encUnary :=
      ComputableInPolyTime.bitsBoundedBinaryValueWithInput (by polytime) (by polytime)
    polytime
  obtain ⟨C, D, hpos⟩ := hf.exists_computableInO_pad
    (by polytime : ComputableInPolyTime (fun x : List Bool => (k + 1) * x.length) encBits encUnary)
  let encT := encCertTriple encBits
  have hx : ComputableInOWithOutput (fun p : List Bool × (List Bool × List Bool) => p.1)
      encT encBits (fun p => (encT p).length) (fun p => (encT p).length) :=
    ComputableInOWithOutput.fst encBits (encProd encBits encBits)
  have hyz := ComputableInOWithOutput.snd encBits (encProd encBits encBits)
  have hy := (ComputableInOWithOutput.fst encBits encBits).comp_linear hyz
  have hz := (ComputableInOWithOutput.snd encBits encBits).comp_linear hyz
  have hpair := hpos.comp hx
  have hL₀ := (ComputableInOWithOutput.fst encUnary encUnary).comp_linear hpair
  have hoff := (ComputableInOWithOutput.snd encUnary encUnary).comp_linear hpair
  have hdrop := ComputableInOWithOutput.of_linear ComputableInDegree.bitsDrop
  have htake := ComputableInOWithOutput.of_linear ComputableInDegree.bitsTake
  have hy_row := htake.comp_linear ((hdrop.comp_linear (hy.prod hoff)).prod hL₀)
  have hz_row := htake.comp_linear ((hdrop.comp_linear (hz.prod hoff)).prod hL₀)
  have hrun := hV.comp_linear (hx.prod (hy_row.prod hz_row))
  let E : ℕ := D * (k + 1) + D + 2 * (k + 1)
  let c' : ℕ := C + 2 * c + 1
  have hT_dom (n : ℕ) :
      C * 2 ^ (D * ((k + 1) * n)) * (n + 1) ^ D ≤ C * 2 ^ (E * n) := by
    have hn2 : (n + 1) ^ D ≤ 2 ^ (D * n) :=
      (Nat.pow_le_pow_left Nat.lt_two_pow_self D).trans_eq (by rw [← pow_mul, Nat.mul_comm])
    calc C * 2 ^ (D * ((k + 1) * n)) * (n + 1) ^ D
        ≤ C * 2 ^ (D * ((k + 1) * n)) * 2 ^ (D * n) := Nat.mul_le_mul_left _ hn2
      _ = C * 2 ^ ((D * (k + 1) + D) * n) := by
            rw [Nat.mul_assoc, ← pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
      _ ≤ C * 2 ^ (E * n) := Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_right n (by dsimp only [E]; omega)))
  have hNL_dom (n : ℕ) :
      2 ^ ((k + 1) * n) * (c * 2 ^ ((k + 1) * n) + c) ≤ (2 * c) * 2 ^ (E * n) := by
    have h1 : c * 2 ^ ((k + 1) * n) + c ≤ 2 * c * 2 ^ ((k + 1) * n) := by
      have : 1 ≤ 2 ^ ((k + 1) * n) := Nat.one_le_two_pow
      nlinarith
    calc 2 ^ ((k + 1) * n) * (c * 2 ^ ((k + 1) * n) + c)
        ≤ 2 ^ ((k + 1) * n) * (2 * c * 2 ^ ((k + 1) * n)) := Nat.mul_le_mul_left _ h1
      _ = (2 * c) * 2 ^ (2 * (k + 1) * n) := by
            rw [show 2 * (k + 1) * n = (k + 1) * n + (k + 1) * n by ring, pow_add]; ring
      _ ≤ (2 * c) * 2 ^ (E * n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_right n (by dsimp only [E]; omega)))
  rw [O2E, Set.mem_iUnion]
  refine ⟨E, mem_O2TIME_of_time_le (c := c') (K := 11) hrun (fun x L hL y z hy _ => ?_)
    (fun n L hL => ?_)⟩
  · rw [encBits_apply] at hL
    have hTx : C * 2 ^ (D * ((k + 1) * x.length)) * (x.length + 1) ^ D ≤ L := by
      have := hT_dom x.length; dsimp only [c'] at hL; nlinarith
    have hL_le : L ≤ (encT (x, (y, z))).length := by enc_len [encT, encCertTriple, hy]
    dsimp only [Function.comp_apply, encT, encCertTriple] at hL_le ⊢
    simp only [encBits_apply]
    omega
  · set N := 2 ^ ((k + 1) * n); set L₀ := c * N + c
    have h2n : 2 ^ n ≤ N := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hL₀_ge : c * 2 ^ (k * n) + c ≤ L₀ :=
      Nat.add_le_add_right (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith))) c
    have hNL_le_L : N * L₀ ≤ L := by
      have := hNL_dom n; dsimp only [N, L₀, c'] at hL ⊢; nlinarith
    obtain ⟨Y, hYlen, hY⟩ := exists_packed_binary_witness (P := (· ∈ A))
      (R := fun u y => ∀ z : List Bool, z.length = L₀ → V (u, (y, z)) = true)
      h2n hNL_le_L fun u hu hmem => (hS u L₀ (by rwa [encBits_apply, hu])).1 hmem
    obtain ⟨Z, hZlen, hZ⟩ := exists_packed_binary_witness (P := (· ∉ A))
      (R := fun u z => ∀ y : List Bool, y.length = L₀ → V (u, (y, z)) = false)
      h2n hNL_le_L fun u hu hnot => (hS u L₀ (by rwa [encBits_apply, hu])).2 hnot
    refine ⟨Y, Z, hYlen, hZlen, fun x hx => ?_⟩
    rw [encBits_apply] at hx
    have hbdd : BitString.boundedBinaryValue N x = BitString.binaryValue x := by
      rw [BitString.boundedBinaryValue_eq,
        Nat.min_eq_right ((hx ▸ BitString.binaryValue_lt_two_pow x).trans_le h2n).le]
    have hslice_len {w : List Bool} (hw : w.length = L) :
        ((w.drop (BitString.binaryValue x * L₀)).take L₀).length = L₀ := by
      rw [List.length_take, List.length_drop, hw]
      have hlt : BitString.binaryValue x < N :=
        (hx ▸ BitString.binaryValue_lt_two_pow x).trans_le h2n
      have hmul : (BitString.binaryValue x + 1) * L₀ ≤ N * L₀ := Nat.mul_le_mul_right L₀ hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    refine ⟨fun hmem z' hz' => ?_, fun hnot y' hy' => ?_⟩
    · dsimp only [Function.comp_apply, f]; rw [hx, hbdd]
      exact hY x hx hmem _ (hslice_len hz')
    · dsimp only [Function.comp_apply, f]; rw [hx, hbdd]
      exact hZ x hx hnot _ (hslice_len hy')

/-! ### Nonuniform circuit upper bound for `O₂TIME(t)` -/

/-- **Quadratic tableau circuit bound `O₂TIME(t) ⊆ SIZE(O((t(n) + n + 1) ^ 2))`**: hardwiring
the oblivious witnesses `(y_n, z_n)` of length `L = c * t n + c` into the quadratic-size circuits
from `exists_complexity_slice_le_of_computableInTime` simulating the linear-time verifier gives
circuits of size `O((t n + n + 1) ^ 2)`. -/
theorem O2TIME_subset_SIZE_sq {t : ℕ → ℕ} {A : Language Bool}
    (hA : (A : Set (List Bool)) ∈ O2TIME encBits t) :
    ∃ C : ℕ, A ∈ SIZE (fun n => C * (t n + n + 1) ^ 2) := by
  obtain ⟨V, c, hV, hO⟩ := hA
  obtain ⟨cV, hcV, -⟩ := hV
  have hts : ComputableInTimeAndSpaceOfLength V (encCertTriple encBits) encBool
      (fun m => cV * (m + 1)) (fun m => cV * (m + 1)) := hcV
  obtain ⟨M, CM, hVM, hCM⟩ := exists_complexity_slice_le_of_computableInTime hts
  let C : ℕ := CM * ((cV + 1) * (3 * c + 5)) ^ 2 + 2
  refine ⟨C, fun n => ?_⟩
  set L := c * t n + c
  obtain ⟨y, z, hy, hz, hspec⟩ := hO n L le_rfl
  set tail := encProd encBits encBits (y, z)
  have htail_len : tail.length = 2 * L + 1 + L := by
    simp only [tail, length_encProd, encBits_apply, hy, hz]
  let ρ : Fin (2 * n + 1 + tail.length) → Fin n ⊕ Bool :=
    fun j => (frameWiring n tail.length j).elim (appendInputs fun k => tail[k.val]) Sum.inr
  have hslice : A.slice n = fun x => M.slice (2 * n + 1 + tail.length) (substitute ρ x) := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff,
      substitute_bind, substitute_appendInputs, ofFn_substitute_frameWiring, List.ofFn_getElem]
    have hVM' := hVM (List.ofFn x, (y, z))
    rw [encCertTriple, encProd_apply, encBits_apply] at hVM'
    rw [← hVM']
    constructor
    · intro hx
      exact (hspec (List.ofFn x) (by simp)).1 hx z hz
    · intro htrue
      by_contra hnot
      exact Bool.false_ne_true (((hspec (List.ofFn x) (by simp)).2 hnot y hy).symm.trans htrue)
  have hcomp : complexity interpretation (single (A.slice n)) ≤
      complexity interpretation (single (M.slice (2 * n + 1 + tail.length))) + 2 := by
    rw [hslice]
    exact complexity_substitute_le ρ (M.slice (2 * n + 1 + tail.length))
  have hMle := hCM (2 * n + 1 + tail.length)
  have hN_le : (2 * n + 1 + tail.length) + cV * ((2 * n + 1 + tail.length) + 1) + 1 ≤
      (cV + 1) * (3 * c + 5) * (t n + n + 1) := by
    rw [htail_len]
    have h1 : 2 * n + 1 + (2 * L + 1 + L) + 1 ≤ (3 * c + 5) * (t n + n + 1) := by
      dsimp only [L]; nlinarith
    have h2 : (2 * n + 1 + (2 * L + 1 + L)) + cV * ((2 * n + 1 + (2 * L + 1 + L)) + 1) + 1 ≤
        (cV + 1) * (2 * n + 1 + (2 * L + 1 + L) + 1) := by nlinarith
    exact h2.trans (by
      calc (cV + 1) * (2 * n + 1 + (2 * L + 1 + L) + 1)
          ≤ (cV + 1) * ((3 * c + 5) * (t n + n + 1)) := Nat.mul_le_mul_left _ h1
        _ = (cV + 1) * (3 * c + 5) * (t n + n + 1) := by ring)
  have hsq : ((2 * n + 1 + tail.length) + cV * ((2 * n + 1 + tail.length) + 1) + 1) ^ 2 ≤
      ((cV + 1) * (3 * c + 5)) ^ 2 * (t n + n + 1) ^ 2 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hN_le 2
  have hpos : 1 ≤ (t n + n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  calc complexity interpretation (single (A.slice n))
      ≤ CM * ((2 * n + 1 + tail.length) + cV * ((2 * n + 1 + tail.length) + 1) + 1) ^ 2 + 2 :=
        hcomp.trans (Nat.add_le_add_right hMle 2)
    _ ≤ CM * (((cV + 1) * (3 * c + 5)) ^ 2 * (t n + n + 1) ^ 2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left CM hsq) 2
    _ ≤ C * (t n + n + 1) ^ 2 := by
        dsimp only [C]
        nlinarith

end Cslib.Complexity
