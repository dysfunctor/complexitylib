/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Data.BitString.AffineSubspace
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment

/-!
# Restricted MCSP Definitions for Unknown-Order OBDDs, Affine Subspaces, and Linear Juntas

Defines the four total-truth-table restricted MCSP languages studied in this directory together
with their shared Word-RAM input word encoding and canonical output register:

1. `Cslib.MCSP.PermOBDDWidthMCSP`: unknown-order 1-pass layered OBDD width MCSP.
2. `Cslib.MCSP.PermOBDDReducedNodeMCSP`: unknown-order 1-pass Bryant reduced OBDD decision-node
   count MCSP.
3. `Cslib.MCSP.AffineSubspaceMCSP`: non-empty affine-subspace indicator MCSP over `𝔽₂ⁿ`.
4. `Cslib.MCSP.LinearJuntaDimMCSP`: linear-junta dimension MCSP over `𝔽₂ⁿ`.

## Main definitions

* `Cslib.MCSP.PermOBDDAndAffineSubspace.encodeMCSPWords`,
  `Cslib.MCSP.PermOBDDAndAffineSubspace.outReg`: Word-RAM input word layout and output register.
* `Cslib.MCSP.reducedOBDDNodes`: Bryant reduced OBDD decision-node count in standard order.
* `Cslib.MCSP.invarianceSubspace`: translational invariance subspace `{δ | ∀ x, f (x + δ) = f x}`.
* `Cslib.MCSP.PermOBDDWidthMCSP`, `Cslib.MCSP.PermOBDDReducedNodeMCSP`,
  `Cslib.MCSP.AffineSubspaceMCSP`, `Cslib.MCSP.LinearJuntaDimMCSP`: the four restricted MCSP sets.

## Implementation notes

Keeping these problem definitions separate from the Word-RAM deciders and bitmask machinery lets
purely combinatorial and Fourier-analytic modules (`OBDDCharacterization`,
`AffineCharacterization`, `LinearJuntaCharacterization`) avoid Word-RAM dependencies. The input
word list `[arity, threshold, table[0], …, table[2 ^ arity - 1]]` places `arity` at memory
address `1`, `threshold` at `2`, and truth-table entry `j` at `3 + j` under `WordRAM.Data.init`.
-/

public section

namespace Cslib.MCSP

open Cslib.Circuits.Boolean Cslib.BranchingPrograms Cslib.BitString

namespace PermOBDDAndAffineSubspace

/-- Word-RAM input word list for an `MCSP.Instance`: `[x.arity, x.threshold]` followed by the
`2 ^ x.arity` truth-table entries in `{0, 1}` in `BitString.equivFin` order. -/
@[expose] def encodeMCSPWords (x : MCSP.Instance) : List ℕ :=
  x.arity :: x.threshold :: List.ofFn fun i : Fin (2 ^ x.arity) => (x.table i).toNat

/-- Canonical output register (register `0`) for Word-RAM MCSP deciders. -/
abbrev outReg {r : ℕ} : Fin (r + 1) := ⟨0, Nat.succ_pos r⟩

end PermOBDDAndAffineSubspace

variable {n : ℕ}

/-- Number of non-redundant Bryant reduced OBDD decision nodes of `g : BooleanFunction n` in the
standard variable order `0, 1, …, n - 1`: at each level `i`, count distinct subfunctions obtained
by fixing coordinates `< i` that genuinely depend on coordinate `i`. -/
@[expose] def reducedOBDDNodes (g : BooleanFunction n) : ℕ :=
  ∑ i : Fin n,
    ((subfunctions g (Finset.univ.filter fun j : Fin n => i.val ≤ j.val)).filter
      fun h => ∃ x : BitString n,
        h (Function.update x i false) ≠ h (Function.update x i true)).card

/-- The `𝔽₂`-subspace of translational invariance periods `{δ | ∀ x, f (x + δ) = f x}` of a
Boolean function `f : BooleanFunction n`. -/
@[expose] def invarianceSubspace (f : BooleanFunction n) : Submodule Bool (BitString n) where
  carrier := {δ | ∀ x : BitString n, f (x + δ) = f x}
  add_mem' {δ₁ δ₂} h₁ h₂ x := by rw [← add_assoc, h₂, h₁]
  zero_mem' x := by rw [add_zero]
  smul_mem' c {δ} hδ x := by
    cases c
    · change f (x + (0 : Bool) • δ) = f x
      rw [zero_smul, add_zero]
    · change f (x + (1 : Bool) • δ) = f x
      rw [one_smul, hδ]

/-- **Unknown-Order 1-Pass Layered OBDD Width MCSP (`PermOBDDWidthMCSP`)**: instances `(n, T, w)`
for which some variable permutation `π : Equiv.Perm (Fin n)` admits a canonical
`ReadOnceProgram n (Fin w) Bool` computing `x ↦ T (x ∘ π.symm)` (after Friedman–Supowit 1990 and
Sieling–Wegener 1993). -/
@[expose] def PermOBDDWidthMCSP : Set MCSP.Instance :=
  {x | ∃ (π : Equiv.Perm (Fin x.arity)) (P : ReadOnceProgram x.arity (Fin x.threshold) Bool),
    ∀ a : BitString x.arity, P.eval (a ∘ π) = x.function a}

/-- **Unknown-Order 1-Pass Reduced OBDD Node-Count MCSP (`PermOBDDReducedNodeMCSP`)**: instances
`(n, T, s)` admitting a variable permutation `π : Equiv.Perm (Fin n)` under which the Bryant
reduced OBDD of `x.function ∘ (· ∘ π.symm)` has at most `s` non-redundant decision nodes
(after Friedman–Supowit 1990). -/
@[expose] def PermOBDDReducedNodeMCSP : Set MCSP.Instance :=
  {x | ∃ π : Equiv.Perm (Fin x.arity),
    reducedOBDDNodes (fun a => x.function (a ∘ π.symm)) ≤ x.threshold}

/-- **Affine Subspace Indicator MCSP (`AffineSubspaceMCSP`)**: instances `(n, T, s)` whose `true`
set `{a | x.function a = true}` is a non-empty `AffineSubspace Bool (BitString n)` of codimension
`n - Module.finrank Bool A.direction ≤ s`. -/
@[expose] def AffineSubspaceMCSP : Set MCSP.Instance :=
  {x | ∃ A : AffineSubspace Bool (BitString x.arity),
    (A : Set (BitString x.arity)).Nonempty ∧
      x.arity - Module.finrank Bool A.direction ≤ x.threshold ∧
      ∀ a : BitString x.arity, (x.function a = true ↔ a ∈ A)}

/-- **Linear-Junta Dimension MCSP (`LinearJuntaDimMCSP`)**: instances `(n, T, k)` factoring through
an `𝔽₂`-linear map of rank at most `k` (`n - finrank Bool (invarianceSubspace x.function) ≤ k`). -/
@[expose] def LinearJuntaDimMCSP : Set MCSP.Instance :=
  {x | x.arity - Module.finrank Bool (invarianceSubspace x.function) ≤ x.threshold}

end Cslib.MCSP
