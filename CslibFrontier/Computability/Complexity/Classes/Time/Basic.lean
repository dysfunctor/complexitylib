/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Foundations.Data.Nat.AffineBound

/-!
# Deterministic and nondeterministic time classes

The deterministic and nondeterministic parametric time classes, each relative to an encoding
`enc : α ↪ List Bool` of instances, with a bound `t : ℕ → ℕ` of the length `n` of the encoded
instance, up to constants `c₁ * t n + c₂`:

* `Cslib.Complexity.DTIME enc t`: decided by a deterministic machine with a binary alphabet and
  finitely many states within time and space `O(t n)` (upstream
  `Turing.MultiTapeTM.DecidableInTimeAndSpace`) [Arora and Barak, Definition 1.12][AroraBarak09].
  Because a `k`-tape machine running in time `T` visits at most `k * T + k` work-tape cells,
  omitting an independent space existential is equivalent to allowing any space bound
  (`Cslib.Complexity.mem_DTIME_iff_exists_space`).
* `Cslib.Complexity.NTIME enc t`: decided by a nondeterministic machine within time `O(t n)`
  (`Turing.MultiTapeNTM.DecidesInTime`): every computation path of that length has halted, and the
  instance is a member exactly when some computation path halts with output `[true]`
  [Arora and Barak, Definition 2.5][AroraBarak09].

This base module is free of probability distributions and of the concrete polynomial classes
`P`, `NP`, and `BPP`; bounded-error probabilistic time `BPTIME` lives in
`CslibFrontier.Computability.Complexity.Classes.Time`, and the union characterizations of `P`,
`NP`, and `BPP` live in `CslibFrontier.Computability.Complexity.Classes.Time.PolyTime`.

## Timed reductions

A problem `B` decidable within time `O(t' m)` on instances of length `m` pulls back along a
function `g` computable within time `O(T a)` to a problem decidable within time
`O(T a + t' |encB (g a)|)` (`Cslib.Complexity.preimage_mem_DTIME`): compute `g a`, then decide
whether it is in `B`. A decider of `B` within time `O(t' m)` gives a plain `ComputableInOWithOutput`
certificate within time and space `O(t' m)`
(`Cslib.Complexity.computableInO_indicator_of_mem_DTIME`), in which computations compose.

## Main definitions

* `Cslib.Complexity.DTIME`, `Cslib.Complexity.NTIME`.

## Main results

* `Cslib.Complexity.mem_DTIME_iff_exists_space`: equivalence with an arbitrary space bound.
* `Cslib.Complexity.DTIME_mono_of_le_mul_add`, `Cslib.Complexity.NTIME_mono_of_le_mul_add`:
  the classes absorb constant factors.
* `Cslib.Complexity.DTIME_mono_of_eventually_le`, `Cslib.Complexity.NTIME_mono_of_eventually_le`:
  the classes only depend on the bound eventually.
* `Cslib.Complexity.computableInO_indicator_of_mem_DTIME`: a decider within the
  same time and space bounds up to constants.
* `Cslib.Complexity.mem_DTIME_of_decidableInTimeAndSpace`: a decider within time `t n`, with any
  space bound, places a problem in `DTIME enc t`.
* `Cslib.Complexity.preimage_mem_DTIME`: `DTIME` under timed reductions.
* `Cslib.Complexity.DTIME_subset_NTIME`: a deterministic machine is a nondeterministic machine.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Filter

variable {α : Type*}

/-! ### Deterministic time -/

/-- The problems decidable within time `O(t n)`, that is `c₁ * t n + c₂` for constants `c₁` and
`c₂`, on instances whose encoding under `enc` has length `n`, by a machine with a binary alphabet
and finitely many states [Arora and Barak, Definition 1.12][AroraBarak09]. The space bound is
shared with the time bound; `Cslib.Complexity.mem_DTIME_iff_exists_space` proves equivalence with
an arbitrary separate space bound. -/
def DTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ,
    DecidableInTimeAndSpace A enc (fun a => c₁ * t (enc a).length + c₂)
      fun a => c₁ * t (enc a).length + c₂}

/-- `DTIME` absorbs constant factors: a bound `t₁ n ≤ C * t₂ n + C` puts `DTIME enc t₁` inside
`DTIME enc t₂`. -/
theorem DTIME_mono_of_le_mul_add {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : DTIME enc t₁ ⊆ DTIME enc t₂ := by
  rintro A ⟨c₁, c₂, hA⟩
  exact ⟨c₁ * C, c₁ * C + c₂, ComputableInTimeAndSpace.mono hA
    (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (h _) c₁ c₂)
    fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (h _) c₁ c₂⟩

/-- `DTIME` is monotone in the time bound. -/
theorem DTIME_mono {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    DTIME enc t₁ ⊆ DTIME enc t₂ :=
  DTIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- `DTIME` only depends on the time bound eventually: the finitely many other values are absorbed
by the additive constant. -/
theorem DTIME_mono_of_eventually_le {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) : DTIME enc t₁ ⊆ DTIME enc t₂ :=
  let ⟨_, hC⟩ := Nat.exists_le_mul_add_of_eventually_le h
  DTIME_mono_of_le_mul_add hC

/-- A problem decided within time `t n`, on instances whose encoding has length `n`, is in
`DTIME enc t`, whatever the space bound: a `k`-tape machine visits at most `k * t n + k` cells. -/
theorem mem_DTIME_of_decidableInTimeAndSpace {enc : α ↪ List Bool} {A : Set α} {t : ℕ → ℕ}
    {S : α → ℕ} (h : DecidableInTimeAndSpace A enc (fun a => t (enc a).length) S) :
    A ∈ DTIME enc t := by
  obtain ⟨k, hk⟩ := ComputableInTimeAndSpace.exists_space_linear h
  refine ⟨k + 1, k, hk.mono (fun a => ?_) fun a => ?_⟩
  · have := Nat.le_mul_of_pos_left (t (enc a).length) (Nat.add_one_pos k)
    omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Allowing an arbitrary separate space bound `s : ℕ → ℕ` gives the same `DTIME` class. -/
theorem mem_DTIME_iff_exists_space {enc : α ↪ List Bool} {t : ℕ → ℕ} {A : Set α} :
    A ∈ DTIME enc t ↔ ∃ c₁ c₂ : ℕ, ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace A enc (fun a => c₁ * t (enc a).length + c₂)
        fun a => s (enc a).length := by
  refine ⟨fun ⟨c₁, c₂, hA⟩ => ⟨c₁, c₂, fun n => c₁ * t n + c₂, hA⟩, ?_⟩
  rintro ⟨c₁, c₂, _, hA⟩
  exact DTIME_mono_of_le_mul_add (t₁ := fun n => c₁ * t n + c₂) (C := c₁ + c₂) (fun n => by
    have := Nat.mul_le_mul_right (t n) (Nat.le_add_right c₁ c₂)
    omega) (mem_DTIME_of_decidableInTimeAndSpace hA)

/-- A Boolean function, computable within a time bound of the length of the encoded instance,
decides a problem within that time. -/
theorem setOf_mem_DTIME_of_computableInO {enc : α ↪ List Bool} {f : α → Bool}
    {T S : α → ℕ} {t : ℕ → ℕ} (h : Turing.MultiTapeTM.ComputableInOWithOutput f enc encBool T S)
    (hT : ∀ a, T a ≤ t (enc a).length) : {a | f a = true} ∈ DTIME enc t := by
  obtain ⟨c, hc, -⟩ := h
  refine DTIME_mono_of_le_mul_add (t₁ := fun n => c * (t n + 1)) (C := c)
    (fun n => by rw [Nat.mul_add, Nat.mul_one]) ?_
  refine mem_DTIME_of_decidableInTimeAndSpace
    (decidableInTimeAndSpace_iff.mpr ⟨f, hc.mono (fun a => ?_) (fun _ => le_rfl), fun _ => Iff.rfl⟩)
  exact Nat.mul_le_mul_left c (Nat.add_le_add_right (hT a) 1)

section TimedReductions

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}

/-- A problem in `DTIME enc t` is decided by a machine computing its indicator within time
and space `O(t n)`, on instances whose encoding has length `n`. -/
theorem computableInO_indicator_of_mem_DTIME {A : Set α} {t : ℕ → ℕ}
    (h : A ∈ DTIME enc t) :
    Turing.MultiTapeTM.ComputableInOWithOutput (indicator A) enc encBool (fun a => t (enc a).length)
      fun a => t (enc a).length := by
  obtain ⟨c₁, c₂, hA⟩ := h
  obtain ⟨g, hg, hgA⟩ := decidableInTimeAndSpace_iff.mp hA
  rw [indicator_eq_iff.mpr hgA]
  have hle (T : ℕ) : c₁ * T + c₂ ≤ (c₁ + c₂ + 1) * (T + 1) := by nlinarith
  refine .of_bounds hg (c₁ + c₂ + 1) (fun a => hle _) (fun a => hle _) fun a => ?_
  simp only [encBool_apply, List.length_singleton]
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

/-- **`DTIME` under timed reductions.** If `B` is decidable within time `O(t' m)` on instances whose
encoding has length `m`, and `g` is computable within time `O(T a)`, then `g ⁻¹' B` is decidable
within time `O(t n)` on instances whose encoding has length `n`, as soon as `T a + t' |encB (g a)|`
is within `O(t |enc a|)`: compute `g a`, then decide whether it is in `B`. -/
theorem preimage_mem_DTIME {B : Set β} {t' t : ℕ → ℕ} {g : α → β} {T S : α → ℕ} {C : ℕ}
    (hB : B ∈ DTIME encB t') (hg : Turing.MultiTapeTM.ComputableInOWithOutput g enc encB T S)
    (ht : ∀ a, T a + t' (encB (g a)).length ≤ C * t (enc a).length + C) :
    g ⁻¹' B ∈ DTIME enc t := by
  have h := (computableInO_indicator_of_mem_DTIME hB).comp hg
  have hset : g ⁻¹' B = {a | (indicator B ∘ g) a = true} := by
    ext a
    simp [indicator]
  rw [hset]
  exact DTIME_mono_of_le_mul_add (C := C) (fun _ => le_rfl)
    (setOf_mem_DTIME_of_computableInO (t := fun n => C * t n + C) h ht)

end TimedReductions

/-! ### Nondeterministic time -/

/-- The problems decidable within time `O(t n)`, that is `c₁ * t n + c₂` for constants `c₁` and
`c₂`, on instances whose encoding under `enc` has length `n`, by a nondeterministic machine with a
binary alphabet and finitely many states: every computation path of that many steps has halted,
and `a ∈ A` exactly when some computation path halts with output `[true]`
[Arora and Barak, Definition 2.5][AroraBarak09]. -/
def NTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, MultiTapeNTM.DecidableInTime A enc fun a => c₁ * t (enc a).length + c₂}

/-- `NTIME` absorbs constant factors: a bound `t₁ n ≤ C * t₂ n + C` puts `NTIME enc t₁` inside
`NTIME enc t₂`. -/
theorem NTIME_mono_of_le_mul_add {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : NTIME enc t₁ ⊆ NTIME enc t₂ := by
  rintro A ⟨c₁, c₂, k, State, hfinite, ntm, hA⟩
  exact ⟨c₁ * C, c₁ * C + c₂, k, State, hfinite, ntm,
    hA.mono fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (h _) c₁ c₂⟩

/-- `NTIME` is monotone in the time bound. -/
theorem NTIME_mono {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    NTIME enc t₁ ⊆ NTIME enc t₂ :=
  NTIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- `NTIME` only depends on the time bound eventually. -/
theorem NTIME_mono_of_eventually_le {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) : NTIME enc t₁ ⊆ NTIME enc t₂ :=
  let ⟨_, hC⟩ := Nat.exists_le_mul_add_of_eventually_le h
  NTIME_mono_of_le_mul_add hC

/-- **A deterministic machine is a nondeterministic machine**, with one computation path, which
accepts exactly when the deterministic machine halts with output `[true]`. -/
theorem DTIME_subset_NTIME {enc : α ↪ List Bool} {t : ℕ → ℕ} : DTIME enc t ⊆ NTIME enc t := by
  rintro A ⟨c₁, c₂, hA⟩
  obtain ⟨f, ⟨k, State, hfinite, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hA
  refine ⟨c₁, c₂, k, State, hfinite, tm.toMultiTapeNTM, fun a => ?_⟩
  obtain ⟨⟨u, hhalt, hout⟩, htime, -⟩ := htm a
  refine ⟨htime, ?_⟩
  rw [hf a, MultiTapeNTM.accepts_iff_exists_time_eq (runsInTime_of_halted hhalt)]
  constructor
  · intro hfa
    refine ⟨MultiTapeNTM.ComputationPath.ofDeterministic tm (enc a) u, rfl, ?_⟩
    rw [MultiTapeTM.computationPath_last_eq_runFrom]
    change (tm.runFrom _ u).output = _
    rw [hout, hfa]
    rfl
  · rintro ⟨q, hq, hout'⟩
    rw [MultiTapeTM.computationPath_last_eq_runFrom, hq, hout] at hout'
    exact List.head_eq_of_cons_eq hout'

end Cslib.Complexity
