/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Alternation
public import CslibFrontier.Computability.Complexity.Classes.Constructible
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Classes.Alternation.LogSpaceGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.OutView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space

/-!
# Deterministic time `2 ^ O(s)` in alternating space `s`

A deterministic machine running within `c₁ * 2 ^ (c * s n) + c₂` steps is simulated by an
alternating machine within space `O(s n)`, when `s` is space-constructible and `⌊log₂ n⌋ ≤ s n`
(`Cslib.Complexity.DTIME_two_pow_mul_subset_ASPACE_of_spaceConstructible`). The alternating machine
computes the step count `T = 2 ^ E`, with `E = O(s n)`, in binary within space `O(s n)`, and plays
the local circuit-value game on the tableau of `T` steps of the deterministic machine
(`Cslib.Complexity.exists_decidesInSpace_of_runFrom`). This is
[Chandra, Kozen and Stockmeyer, Theorem 3.4][ChandraKozenStockmeyer1981],
`DTIME(T(n)) ⊆ ASPACE(c · log T(n))`, at `T(n) = 2 ^ (c * s n)` and for space-constructible bounds
only.

`ASPACE` bounds the space of every configuration reachable from the initial one, whichever player
chooses (`Turing.MultiTapeATM.RecognizesInSpace`), and asks every branch to halt. The proof of
[Chandra, Kozen and Stockmeyer, Theorem 3.4][ChandraKozenStockmeyer1981] guesses the step and the
cell existentially, without a bound, which suffices under their Definition 2.5, where only the
accepting computations of accepted instances are bounded. Under the bound of `ASPACE`, guessing the
step count, or doubling it while a game shows that the deterministic machine has not yet halted,
does not suffice: a branch cannot wait for the value of a game, so the branch that continues after
a false claim that the machine has not halted is reachable, and on it the step count grows without
bound. Here the hypothesis bounds the step count on every branch instead, as in
[Chandra, Kozen and Stockmeyer, Theorem 2.6(b)][ChandraKozenStockmeyer1981].

## Main results

* `Cslib.Complexity.DTIME_two_pow_mul_subset_ASPACE_of_spaceConstructible`:
  `DTIME(2 ^ (c * s n)) ⊆ ASPACE(s n)` for space-constructible `s` with `⌊log₂ n⌋ ≤ s n`.

## References

* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

variable {α : Type} {enc : α ↪ List Bool}

/-- **`DTIME(2 ^ O(s)) ⊆ ASPACE(s)` for space-constructible `s`.** This is
[Chandra, Kozen and Stockmeyer, Theorem 3.4][ChandraKozenStockmeyer1981] restricted to
space-constructible bounds, not that theorem in full: it additionally assumes `s`
space-constructible (`Cslib.Complexity.SpaceConstructible`), so that the alternating machine can
write the step count `2 ^ (c * s n)` in binary within its space bound. With `⌊log₂ n⌋ ≤ s n`, as
in the source, every problem decided by a deterministic machine within time `O(2 ^ (c * s n))` is
decided by a multi-tape alternating machine with a binary alphabet and finitely many states within
space `O(s n)`, every branch halting, on instances whose encoding under `enc` has length `n`. -/
theorem DTIME_two_pow_mul_subset_ASPACE_of_spaceConstructible {s : ℕ → ℕ}
    (hs : SpaceConstructible s) (hlog : ∀ n, Nat.log2 n ≤ s n) (c : ℕ) :
    DTIME enc (fun n => 2 ^ (c * s n)) ⊆ ASPACE enc s := by
  intro A ⟨c₁, c₂, k, State, hfin, tm, htm⟩
  -- the space bound `S = s n + 1` and the step count `T = 2 ^ E`
  set n : α → ℕ := fun a => (enc a).length
  set S : α → ℕ := fun a => s (n a) + 1
  set E : α → ℕ := fun a => c * s (n a) + (c₁ + c₂) + s (n a)
  set T : α → ℕ := fun a => 2 ^ E a
  obtain ⟨_, hsO⟩ := hs.computableInO
  have hsn : ComputableInSpaceWithOutput (fun a => s (enc a).length) enc encNat S :=
    ((of_inO hsO).of_encIn_eq (fun a => enc a) fun _ => rfl).mono_le fun _ => Nat.le_succ _
  have hE : ComputableInSpaceWithOutput E enc encNat S := by space [E]
  have hT : ComputableInSpaceWithOutput T enc encNat S :=
    budget_natPow_constBase 2 hE ⟨c + c₁ + c₂ + 2, fun a => by
      simp only [E, S]
      nlinarith⟩
  have hnT (a : α) : (enc a).length < 2 * T a := by
    have := hlog (enc a).length
    dsimp only [T, E, n]
    nat_log
  have hA (a : α) :
      a ∈ A ↔ OutView.ofList (tm.runFrom (tm.initCfg (enc a)) (T a)).output = .one true := by
    have hle : c₁ * 2 ^ (c * s (enc a).length) + c₂ ≤ T a := by
      have : c₁ * 2 ^ (c * s (n a)) + c₂ ≤ 2 ^ (c₁ + c₂) * 2 ^ (c * s (n a)) := by
        nlinarith [Nat.one_le_two_pow (n := c * s (n a)), Nat.lt_two_pow_self (n := c₁ + c₂)]
      dsimp only [T, E, n] at this ⊢
      nat_log
    rw [((htm a).runFrom_of_le hle).2]
    by_cases h : a ∈ A <;> simp [h, indicator, OutView.ofList]
  obtain ⟨k', State', hfin', atm, c', hatm⟩ := exists_decidesInSpace_of_runFrom tm T S hT
    (fun _ => Nat.succ_le_succ (hlog _))
    ⟨c + c₁ + c₂ + 2, fun a => by simp only [T, S, E, Nat.size_pow]; nlinarith⟩ hnT hA
  exact ⟨k', State', hfin', atm, c', c', hatm.mono fun _ => by
    simp only [S, n, Nat.mul_succ, le_refl]⟩

end Cslib.Complexity
