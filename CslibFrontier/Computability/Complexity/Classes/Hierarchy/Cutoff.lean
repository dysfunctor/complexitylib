/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# The diagonal on descriptions below a cutoff

The clocked diagonal `Cslib.Complexity.clockedDiagonal J` of
`CslibFrontier.Computability.Complexity.Classes.Hierarchy` runs the machine described at the start
of its input `x` on `x` for `J |x|` steps. `Cslib.Complexity.cutDiagonal ℓ J` applies it only when
the framed description is shorter than the cutoff, `|undelimit x| < ℓ |x|`, and answers `false`
otherwise. With the cutoff `Nat.size` it is the diagonal on short descriptions
`Cslib.Complexity.timeDiagonal` of `Hierarchy.Time`; a cutoff that grows more slowly lets the
universal machine's overhead, a polynomial in the length of the description, stay below any
polylogarithmic factor (`Hierarchy.TimeCutoff`).

## Main definitions

* `Cslib.Complexity.cutDiagonal`: the clocked diagonal on descriptions below a cutoff.

## Main results

* `Cslib.Complexity.setOf_cutDiagonal_notMem_DTIME`: the diagonal argument. If the cutoff tends to
  infinity and the clock beats every `c * f n + c` at infinitely many lengths, the problem of the
  diagonal is not in `DTIME f`. A description can be padded to every sufficiently large length,
  so no monotonicity is needed.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Theorem 3.1][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*, Theorem 9.10][Sipser2013]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter

/-- **The clocked diagonal on descriptions below a cutoff.** The clocked diagonal
`Cslib.Complexity.clockedDiagonal J` when the description framed at the start of `x` has fewer than
`ℓ |x|` bits, and `false` otherwise. -/
def cutDiagonal (ℓ J : ℕ → ℕ) (x : List Bool) : Bool :=
  if (undelimit x).length < ℓ x.length then clockedDiagonal J x else false

/-- **The diagonal argument for a cutoff.** If the cutoff tends to infinity and the clock
dominates each linear bound `c * f n + c` at arbitrarily large lengths, the problem of the
diagonal is not decidable in time `O(f)`: a machine that decides it is described by a code, which
can be padded to every length beyond `2 |code| + 1` at which the cutoff exceeds `|code|`, and on
a length where the clock beats its running time it would answer the negation of its answer. -/
theorem setOf_cutDiagonal_notMem_DTIME {f ℓ J : ℕ → ℕ} (hℓ : ∀ L, ∀ᶠ n in atTop, L < ℓ n)
    (hJ : ∀ c, ∃ᶠ n in atTop, c * f n + c ≤ J n) :
    {x | cutDiagonal ℓ J x = true} ∉ DTIME encBits f := by
  rintro ⟨c₁, c₂, hA⟩
  obtain ⟨g, ⟨k, State, hfinite, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hA
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let code := eDesc (desc eS eBit tm)
  obtain ⟨n, ⟨hℓn, hn⟩, htime⟩ :=
    (((hℓ code.length).and (eventually_ge_atTop (2 * code.length + 1))).and_frequently
      (hJ (max c₁ c₂))).exists
  let pad := List.replicate (n - (2 * code.length + 1)) false
  have hlen : (delimit code ++ pad).length = n := by
    simp only [List.length_append, length_delimit, pad, List.length_replicate]; omega
  have hshort : (undelimit (delimit (eDesc (desc eS eBit tm)) ++ pad)).length <
      ℓ (delimit (eDesc (desc eS eBit tm)) ++ pad).length := by
    rw [undelimit_delimit_append, hlen]
    exact hℓn
  have htime : c₁ * f (delimit (eDesc (desc eS eBit tm)) ++ pad).length + c₂ ≤
      J (delimit (eDesc (desc eS eBit tm)) ++ pad).length := by
    rw [hlen]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
      (le_max_right _ _)).trans htime
  obtain ⟨hhalt, hout⟩ := (htm _).runFrom_of_le htime
  have hd := clockedDiagonal_desc eS tm pad J hhalt hout
  have hgx := hg (delimit (eDesc (desc eS eBit tm)) ++ pad)
  simp only [Set.mem_ofPred_eq, cutDiagonal, hshort, ↓reduceIte, hd] at hgx
  revert hgx
  cases g (delimit (eDesc (desc eS eBit tm)) ++ pad) <;> decide

end Cslib.Complexity
