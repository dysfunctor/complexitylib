/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Immune.PolyTimeCore
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Immune.DelayedDiagonal
import CslibFrontier.Computability.Complexity.Classes.Ladner.Stages
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Tactic.PolyTime

/-!
# Recursive polynomial complexity cores

[Lynch, Lemma 1][Lynch1975] shows that a recursive set outside `P` has an infinite *recursive*
polynomial complexity core. This module proves it for problems on bit strings, with a core that is
also *proper*, that is, inside the set: a decidable problem `A` outside `P` has an infinite
decidable subset `X` on which every machine deciding `A` runs in superpolynomial time almost
everywhere (`Cslib.Complexity.exists_infinite_isDecidable_isPolyTimeCore`). Lynch's core need not
lie inside the set. The proper and recursive form is a strengthening proved here, by a standard
delayed diagonalization; we did not verify a primary source stating it in this form. The
class-generic core theorem (`Cslib.Complexity.exists_infinite_isComplexityCore_P_subset`) gives a
proper core that is not claimed to be decidable.

The statement is restricted to bit strings (`encBits`). The construction runs a decider of `A` on
every bit string and enumerates every bit string as a candidate. Under a general encoding `enc`, a
decider of `A` only answers on the range of `enc`, so the construction would need at least that the
range of `enc` be decidable on all bit strings, which a general encoding does not provide.

## The construction

The core is the delayed diagonalization of `Cslib.Complexity.DelayedDiagonal`
(`Immune.DelayedDiagonal`) for the class `P`.

* **Requirements.** Requirement `e` (`Cslib.Complexity.RecursiveCore.requirement`) is the problem
  of the words `w` that the machine with index `e` (`Cslib.Complexity.Ladner.runIndexed`) accepts
  within `(2 |w| + 2) ^ e` steps (`Cslib.Complexity.Ladner.clock`). Every requirement is in `P`,
  and every problem in `P` is a requirement: the clock of a large enough index exceeds the time
  bound of its decider (`Cslib.Complexity.RecursiveCore.exists_requirement_eq`).
* **Stages.** Stage `n` decides whether the `n`-th word (`Cslib.Complexity.Ladner.word`) is
  selected. It runs at most `n` machines on words with indices below `n` for at most `n` steps, so
  the decisions are polynomial-time in `n` in unary, and `selected d` is in `E`
  (`Cslib.Complexity.RecursiveCore.selected_mem_E`, through
  `Cslib.Complexity.Ladner.setOf_index_mem_E_of_computableInPolyTime`). The core `A ∩ selected d`
  (`Cslib.Complexity.RecursiveCore.core`) is therefore decidable.

## Main definitions

* `Cslib.Complexity.RecursiveCore.requirement`: the problems in `P`, by clocked machine index.
* `Cslib.Complexity.RecursiveCore.selected`, `Cslib.Complexity.RecursiveCore.core`: the words
  selected by the stages, and the core.

## Main results

* `Cslib.Complexity.RecursiveCore.exists_requirement_eq`: every problem in `P` is a requirement.
* `Cslib.Complexity.RecursiveCore.selected_mem_E`: the selected words form a problem in `E`.
* `Cslib.Complexity.RecursiveCore.isComplexityCore_core`,
  `Cslib.Complexity.RecursiveCore.infinite_core`: the core is a complexity core for `P`, and it is
  infinite when the problem is outside `P`.
* `Cslib.Complexity.exists_infinite_isDecidable_isPolyTimeCore`: Lynch's Lemma 1 with a proper
  core, for problems on bit strings.
* `Cslib.Complexity.notMem_P_iff_exists_infinite_isDecidable_isPolyTimeCore`: a decidable problem
  is outside `P` exactly when it has an infinite decidable polynomial complexity core inside it.

## References

* [N. Lynch, *On reducibility to complex or sparse sets*][Lynch1975]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Ladner

/-! ### `P` requirements and recursive complexity cores -/

namespace RecursiveCore

/-- **Requirement `e`**: the problem of the words `w` that the machine with index `e` accepts within
`clock e |w| = (2 |w| + 2) ^ e` steps. -/
def requirement (e : ℕ) : Set (List Bool) :=
  {w | runIndexed e w (clock e w.length) = ([eBit true], true)}

/-- Membership in requirement `e`, known at stage `n`: the clock of `e` on `w` is at most `n`, and
the machine accepts within the clock. The clock is computed capped at `n + 1`, so that this is
polynomial-time in `n` in unary. -/
def memReq (e n : ℕ) (w : List Bool) : Bool :=
  decide (capPow (2 * w.length + 2) e (n + 1) ≤ n) &&
    decide (runIndexed e w (capPow (2 * w.length + 2) e (n + 1)) = ([eBit true], true))

theorem memReq_iff {e n : ℕ} {w : List Bool} :
    memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ requirement e := by
  rw [memReq, capPow_gate_iff fun t => decide (runIndexed e w t = ([eBit true], true))]
  simp [requirement]

/-- **Every requirement is in `P`**: its clock is a polynomial. -/
theorem requirement_mem_P (e : ℕ) : requirement e ∈ P encBits := by
  refine ⟨fun w => decide (runIndexed e w (clock e w.length) = ([eBit true], true)), ?_,
    fun w => by simp [requirement]⟩
  fun_prop [clock]

/-- **Every problem in `P` is a requirement**, with arbitrarily large indices: machines of
arbitrarily large index decide it within their clock (`Ladner.exists_index_of_mem_P`). -/
theorem exists_requirement_eq {B : Set (List Bool)} (hB : B ∈ P encBits) (N : ℕ) :
    ∃ e, N ≤ e ∧ requirement e = B := by
  obtain ⟨f, hf, e, he, hrun⟩ := exists_index_of_mem_P hB N
  refine ⟨e, he, Set.ext fun w => ?_⟩
  simp [requirement, hrun w, ← hf w, eBit.injective.eq_iff]

section Stages

variable (d : Desc)

/-- The words selected by their stage. -/
def selected : Set (List Bool) := DelayedDiagonal.selected memReq d

/-- **The core**: the selected words of `A`. -/
def core (A : Set (List Bool)) : Set (List Bool) := DelayedDiagonal.core memReq d A

theorem computableInPolyTime_memReq :
    ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool := by
  fun_prop [memReq]

/-- **The selected words form a problem in `E`**: the decision at each stage is polynomial-time in
the stage (`Cslib.Complexity.Ladner.setOf_index_mem_E_of_computableInPolyTime`). -/
theorem selected_mem_E : selected d ∈ E encBits := by
  rw [selected, DelayedDiagonal.selected_eq]
  exact setOf_index_mem_E_of_computableInPolyTime
    (DelayedDiagonal.computableInPolyTime_selects computableInPolyTime_memReq d)

theorem isDecidable_selected : IsDecidable (selected d) encBits :=
  isDecidable_of_mem_E (selected_mem_E d)

/-- **The core of a decidable problem is decidable.** -/
theorem isDecidable_core {A : Set (List Bool)} (hA : IsDecidable A encBits) :
    IsDecidable (core d A) encBits := by
  rw [core, DelayedDiagonal.core_eq]
  exact hA.inter (isDecidable_selected d)

theorem core_subset (A : Set (List Bool)) : core d A ⊆ A :=
  DelayedDiagonal.core_subset memReq d A

end Stages

section Correctness

variable {d : Desc} {A : Set (List Bool)}

/-- **The core is a complexity core of `A` for `P`.** A problem in `P` inside `A` is a requirement
`e` that is never refuted. If the core is infinite, the count eventually exceeds `e`, so past the
stages where the clock of `e` has not yet run out, the core avoids the problem. -/
theorem isComplexityCore_core
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) :
    IsComplexityCore (P encBits) A (core d A) :=
  DelayedDiagonal.isComplexityCore_core memReq_iff
    (fun _ hB => let ⟨e, _, he⟩ := exists_requirement_eq hB 0; ⟨e, he⟩) hc

/-- **The core is infinite when `A` is not in `P`.** If the core were finite, the count would stay
below its size. The requirements below that size that are not inside `A` are refuted from some
stage on, and from then on every word of `A` outside the core lies in one of the finitely many
requirements below that size inside `A`. Then `A` would be in `P`. -/
theorem infinite_core
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    (hA : A ∉ P encBits) : (core d A).Infinite :=
  DelayedDiagonal.infinite_core memReq_iff requirement_mem_P (fun _ hF => hF.mem_P)
    (fun _ hx _ hy => union_mem_P hx hy) hc hA

end Correctness

end RecursiveCore

/-- **Decidable problems outside `P` have infinite decidable polynomial complexity cores inside
them** ([Lynch, Lemma 1][Lynch1975], strengthened to a proper core; for problems on bit strings): a
decidable problem `A` outside `P` has an infinite decidable subset on which every machine deciding
`A` runs in superpolynomial time almost everywhere. -/
theorem exists_infinite_isDecidable_isPolyTimeCore {A : Set (List Bool)}
    (hdec : IsDecidable A encBits) (hA : A ∉ P encBits) :
    ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolyTimeCore encBits A X := by
  obtain ⟨d, -, hc⟩ := (isDecidable_iff_isComputable_indicator.mp hdec).exists_runBool
  exact ⟨RecursiveCore.core d A, RecursiveCore.core_subset d A,
    RecursiveCore.infinite_core hc hA, RecursiveCore.isDecidable_core d hdec,
    (RecursiveCore.isComplexityCore_core hc).isPolyTimeCore⟩

/-- **A decidable problem is outside `P` exactly when it has an infinite decidable polynomial
complexity core inside it.** -/
theorem notMem_P_iff_exists_infinite_isDecidable_isPolyTimeCore {A : Set (List Bool)}
    (hdec : IsDecidable A encBits) :
    A ∉ P encBits ↔ ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolyTimeCore encBits A X :=
  ⟨exists_infinite_isDecidable_isPolyTimeCore hdec,
    fun ⟨_, _, hX, _, h⟩ hA => hX (h.finite_of_mem_P hA)⟩

end Cslib.Complexity
