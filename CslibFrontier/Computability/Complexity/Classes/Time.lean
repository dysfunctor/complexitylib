/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import CslibFrontier.Foundations.Data.Nat.AffineBound

/-!
# Time classes

The three parametric time classes, each relative to an encoding `enc : α ↪ List Bool` of
instances, with a bound `t : ℕ → ℕ` of the length `n` of the encoded instance, up to constants
`c₁ * t n + c₂`:

* `Cslib.Complexity.DTIME enc t` and `Cslib.Complexity.NTIME enc t` (re-exported from
  `CslibFrontier.Computability.Complexity.Classes.Time.Basic`): deterministic and nondeterministic
  time [Arora and Barak, Definitions 1.12 and 2.5][AroraBarak09].
* `Cslib.Complexity.BPTIME enc t`: decided with bounded error by a fair-coin machine within time
  `O(t n)` (`Turing.MultiTapePTM.DecidesWithBoundedErrorInTime`): every run on `T` coins has
  halted, for the clock `T = c₁ * t n + c₂`, and the run outputs the right answer, `[true]` for
  members and `[false]` for the others, with probability at least `2 / 3`
  [Arora and Barak, Definition 7.2][AroraBarak09].

The unbounded-error class `Cslib.Complexity.PPTIME enc t`, decided by strict majority by the same
fair-coin machines, is in `CslibFrontier.Computability.Complexity.Classes.PP.Time`. The
characterizations of the concrete polynomial classes `P`, `NP`, and `BPP` as unions of
`DTIME (n ^ k)`, `NTIME (n ^ k)`, and `BPTIME (n ^ k)` live in
`CslibFrontier.Computability.Complexity.Classes.Time.PolyTime`, keeping this core layer free of
`P`, `NP`, `BPP`, and `SharpP`.

## Main definitions

* `Turing.MultiTapePTM.DecidesWithBoundedErrorInTime`: bounded error within a clock.
* `Cslib.Complexity.BPTIME`: bounded-error probabilistic time.

## Main results

* `Cslib.Complexity.BPTIME_mono_of_le_mul_add`, `Cslib.Complexity.BPTIME_mono`,
  `Cslib.Complexity.BPTIME_mono_of_eventually_le`: monotonicity and constant absorption for
  `BPTIME`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Turing.MultiTapePTM

open Cslib

variable {k : ℕ} {State : Type} {α : Type*}

/-- `machine` decides `A` with bounded error within `t`, relative to the encoding `enc`: on every
encoded instance `enc a`, every run of `t a` steps with fair coins has halted, and the run outputs
`[true]` if `a ∈ A`, and `[false]` otherwise, with probability at least `2 / 3`. -/
def DecidesWithBoundedErrorInTime (machine : MultiTapePTM k Bool State) (enc : α ↪ List Bool)
    (A : Set α) (t : α → ℕ) : Prop :=
  ∀ a, (∀ final ∈ (ProbComp.eval
      (machine.runClosedConfigFrom (t a) (machine.initialConfig (enc a)))).support,
      final.tapes.state = none) ∧
    2 / 3 ≤ ProbComp.eval (machine.runClosed (t a) (enc a)) [MultiTapeTM.indicator A a]

/-- Time bounds can be increased: a halted run ignores further coins. -/
theorem DecidesWithBoundedErrorInTime.mono {machine : MultiTapePTM k Bool State}
    {enc : α ↪ List Bool} {A : Set α} {t t' : α → ℕ}
    (h : machine.DecidesWithBoundedErrorInTime enc A t) (ht : ∀ a, t a ≤ t' a) :
    machine.DecidesWithBoundedErrorInTime enc A t' := fun a => by
  obtain ⟨hhalt, hprob⟩ := h a
  refine ⟨?_, ?_⟩
  · rw [machine.eval_runClosedConfigFrom_eq_of_halted _ (ht a) hhalt]
    exact hhalt
  · rwa [machine.eval_runClosed_eq_of_halted _ (ht a) hhalt]

end Turing.MultiTapePTM

namespace Cslib.Complexity

open _root_.Turing Filter

variable {α : Type*}

/-! ### Bounded-error probabilistic time -/

/-- The problems decidable with bounded error within time `O(t n)`, that is `c₁ * t n + c₂` for
constants `c₁` and `c₂`, on instances whose encoding under `enc` has length `n`, by a fair-coin
machine with a binary alphabet and finitely many states: every run of that many steps has halted,
and outputs the right answer with probability at least `2 / 3`
[Arora and Barak, Definition 7.2][AroraBarak09]. -/
def BPTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : MultiTapePTM k Bool State),
      machine.DecidesWithBoundedErrorInTime enc A fun a => c₁ * t (enc a).length + c₂}

/-- `BPTIME` absorbs constant factors: a bound `t₁ n ≤ C * t₂ n + C` puts `BPTIME enc t₁` inside
`BPTIME enc t₂`. -/
theorem BPTIME_mono_of_le_mul_add {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : BPTIME enc t₁ ⊆ BPTIME enc t₂ := by
  rintro A ⟨c₁, c₂, k, State, hfinite, machine, hA⟩
  exact ⟨c₁ * C, c₁ * C + c₂, k, State, hfinite, machine,
    hA.mono fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (h _) c₁ c₂⟩

/-- `BPTIME` is monotone in the time bound. -/
theorem BPTIME_mono {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    BPTIME enc t₁ ⊆ BPTIME enc t₂ :=
  BPTIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- `BPTIME` only depends on the time bound eventually. -/
theorem BPTIME_mono_of_eventually_le {enc : α ↪ List Bool} {t₁ t₂ : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) : BPTIME enc t₁ ⊆ BPTIME enc t₂ :=
  let ⟨_, hC⟩ := Nat.exists_le_mul_add_of_eventually_le h
  BPTIME_mono_of_le_mul_add hC

end Cslib.Complexity
