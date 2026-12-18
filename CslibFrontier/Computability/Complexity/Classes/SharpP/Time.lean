/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Complexity.Classes.SharpP.Characterization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Alternative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ChoiceTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Time-bounded accepting-path counting

`SharpTIME enc t` consists of the natural-valued functions counting the accepting terminal
branches of one fixed finite-control binary native List-choice machine. Every branch halts by
`c₁ * t n + c₂` on instances whose encoding has length `n`; the constants and machine are fixed
before the input. Transition occurrences, including repeated identical actions, are separate
choices. Acceptance means the terminal output is exactly `[true]`.

This reuses the native counting model of `SharpP.Machine`. The machine is globally nonblocking,
as in the existing native characterization of `SharpP`; all-branch halting is required on the
image of the instance encoding. Increasing a sufficient clock does not multiply the count:
a terminal branch is counted once, with no extra choices after its first halt. Thus `SharpTIME`
is distinct from a count of freely padded fair-coin strings.

## Main definitions

* `Cslib.Complexity.SharpTIME`: time-bounded accepting terminal-path counting.

## Main results

* `Cslib.Complexity.mem_SharpTIME`: the fixed-machine and exact terminal-count contract.
* `Cslib.Complexity.SharpTIME_mono`: larger sufficient clocks preserve membership and counts.
* `Cslib.Complexity.SharpTIME_mono_of_le_mul_add`: constant factors of the clock are absorbed.
* `Cslib.Complexity.exists_choiceTable_of_mem_SharpTIME`: a count-preserving binary replay.
* `Cslib.Complexity.exists_verifier_of_mem_SharpTIME`: a linear-time verifier at every sufficient
  certificate length.
* `Cslib.Complexity.SharpTIME.add`, `Cslib.Complexity.SharpTIME.one_mem`: counts add and
  the constant one has a fixed clock.
* `Cslib.Complexity.SharpTIME_pow_mono`: polynomial slices are monotone in the degree.
* `Cslib.Complexity.SharpTIME.subset_SharpP`: every polynomial-time slice belongs to `SharpP`.
* `Cslib.Complexity.mem_SharpP_iff_exists_mem_SharpTIME`: their union is exactly `SharpP`.

## References

The occurrence-labelled counting model and its verifier correspondence are developed in
`MultiTape.Counting` and `Classes.SharpP.Machine`, with the source references recorded there.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α : Type}

/-- Exact accepting terminal-branch counts of fixed nonblocking finite-control native machines
whose every branch halts within time `c₁ * t n + c₂`. Repeated transition occurrences retain
multiplicity, while post-halting padding contributes no new branch. -/
@[expose] def SharpTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (α → ℕ) :=
  {f | ∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State)
      (machine : MultiTapeCTM k Bool State), machine.Nonblocking ∧ ∀ a,
        machine.HaltsWithin (c₁ * t (enc a).length + c₂) (Cfg.init machine.initial (enc a)) ∧
        machine.acceptCount (c₁ * t (enc a).length + c₂)
          (Cfg.init machine.initial (enc a)) = f a}

variable {enc : α ↪ List Bool} {t : ℕ → ℕ} {f : α → ℕ}

/-- The native machine, its constants and finite control are chosen before the input; the count
is the accepting terminal-path count at the all-branches clock. -/
theorem mem_SharpTIME : f ∈ SharpTIME enc t ↔
    ∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State)
      (machine : MultiTapeCTM k Bool State), machine.Nonblocking ∧ ∀ a,
        machine.HaltsWithin (c₁ * t (enc a).length + c₂) (Cfg.init machine.initial (enc a)) ∧
        machine.acceptCount (c₁ * t (enc a).length + c₂)
          (Cfg.init machine.initial (enc a)) = f a :=
  Iff.rfl

/-- Constant factors and additive constants of the time bound are absorbed by the constants of
`SharpTIME`. This uses stability of terminal counts after a sufficient all-branches clock, rather
than freely padding accepting coin strings. -/
theorem SharpTIME_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ} (h : ∀ n, t₁ n ≤ C * t₂ n + C) :
    SharpTIME enc t₁ ⊆ SharpTIME enc t₂ := by
  rintro f ⟨c₁, c₂, k, State, hfinite, machine, hnon, hm⟩
  refine ⟨c₁ * C, c₁ * C + c₂, k, State, hfinite, machine, hnon, fun a => ?_⟩
  obtain ⟨hhalt, hcount⟩ := hm a
  have hle := Nat.mul_add_le_mul_add_of_le_mul_add (h (enc a).length) c₁ c₂
  refine ⟨hhalt.mono hle, ?_⟩
  change machine.branchCount (· == [true]) _ _ = f a
  rw [hhalt.branchCount_eq hle]
  exact hcount

/-- `SharpTIME` is monotone in the time bound. -/
theorem SharpTIME_mono {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    SharpTIME enc t₁ ⊆ SharpTIME enc t₂ :=
  SharpTIME_mono_of_le_mul_add (C := 1) fun n => by have := h n; omega

/-- Polynomial slices are monotone in the degree: a smaller degree gives a smaller class. At
input length `0` the clocks are `0 ^ d ≤ 0 ^ D + 1`, which the additive constant absorbs. -/
theorem SharpTIME_pow_mono {d D : ℕ} (h : d ≤ D) :
    SharpTIME enc (· ^ d) ⊆ SharpTIME enc (· ^ D) :=
  SharpTIME_mono_of_le_mul_add (C := 1) fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · simp [Nat.zero_pow hd]
    · simpa only [one_mul] using (Nat.pow_le_pow_right hn h).trans (Nat.le_succ _)

/-- The constant one is a time-bounded count even at the zero clock, since the additive
constant can cover a machine that writes `[true]` and halts. -/
theorem SharpTIME.one_mem : (fun _ : α => 1) ∈ SharpTIME enc t := by
  obtain ⟨clock, k, State, hfinite, machine, hm⟩ :=
    computableInTimeAndSpace_of_const (encIn := enc) (encOut := encBool) true
  let counter := MultiTapeCTM.ofDeterministic machine
  refine ⟨0, clock, k, State, hfinite, counter,
    MultiTapeCTM.nonblocking_ofDeterministic machine, fun a => ?_⟩
  have hr := (hm a).runFrom_of_le (le_refl clock)
  change (machine.runFrom (Cfg.init machine.q₀ (enc a)) clock).Halted ∧
    (machine.runFrom (Cfg.init machine.q₀ (enc a)) clock).output = [true] at hr
  simp only [Nat.zero_mul, Nat.zero_add]
  refine ⟨(MultiTapeCTM.haltsWithin_ofDeterministic_iff machine _ _).mpr hr.1, ?_⟩
  change counter.branchCount (· == [true]) clock (Cfg.init machine.q₀ (enc a)) = 1
  rw [MultiTapeCTM.branchCount_ofDeterministic machine _ _ _ hr.1, hr.2]
  rfl

/-- Adding a selector instruction and running either component adds their accepting terminal
counts at the same asymptotic time bound. -/
theorem SharpTIME.add {g : α → ℕ} (hf : f ∈ SharpTIME enc t) (hg : g ∈ SharpTIME enc t) :
    (fun a => f a + g a) ∈ SharpTIME enc t := by
  obtain ⟨c₁, c₂, k₁, Q₁, hf₁, m₁, hnon₁, h₁⟩ := hf
  obtain ⟨d₁, d₂, k₂, Q₂, hf₂, m₂, hnon₂, h₂⟩ := hg
  let left : MultiTapeCTM (k₁ + k₂) Bool Q₁ := m₁.extendTapes (Fin.castAddEmb k₂)
  let right : MultiTapeCTM (k₁ + k₂) Bool Q₂ := m₂.extendTapes (Fin.natAddEmb k₁)
  have hnleft : left.Nonblocking := hnon₁.extendTapes _
  have hnright : right.Nonblocking := hnon₂.extendTapes _
  refine ⟨c₁ + d₁, c₂ + d₂ + 1, k₁ + k₂, _, inferInstance,
    MultiTapeCTM.alternative left right, hnleft.alternative hnright, fun a => ?_⟩
  let fuel := (c₁ + d₁) * t (enc a).length + (c₂ + d₂)
  have hc : (c₁ + d₁) * t (enc a).length + (c₂ + d₂ + 1) = fuel + 1 := by
    simp only [fuel, Nat.add_assoc]
  have hle₁ : c₁ * t (enc a).length + c₂ ≤ fuel := by
    simp only [fuel, Nat.add_mul]
    omega
  have hle₂ : d₁ * t (enc a).length + d₂ ≤ fuel := by
    simp only [fuel, Nat.add_mul]
    omega
  obtain ⟨hh₁, hc₁⟩ := h₁ a
  obtain ⟨hh₂, hc₂⟩ := h₂ a
  rw [hc]
  refine ⟨MultiTapeCTM.HaltsWithin.alternative hnleft hnright _ (enc a)
    (MultiTapeCTM.HaltsWithin.extendTapes hnon₁ _ _ _ (hh₁.mono hle₁))
    (MultiTapeCTM.HaltsWithin.extendTapes hnon₂ _ _ _ (hh₂.mono hle₂)), ?_⟩
  change (MultiTapeCTM.alternative left right).branchCount (· == [true]) _ _ = _
  rw [MultiTapeCTM.branchCount_alternative]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (MultiTapeCTM.branchCount_extendTapes m₁ (Fin.castAddEmb k₂) (enc a) fuel
      (· == [true])).trans ((hh₁.branchCount_eq hle₁ _).trans hc₁)
  · exact (MultiTapeCTM.branchCount_extendTapes m₂ (Fin.natAddEmb k₁) (enc a) fuel
      (· == [true])).trans ((hh₂.branchCount_eq hle₂ _).trans hc₂)

/-- At every sufficiently large binary horizon, one fixed choice table has exactly the native
terminal count. The table keeps transition occurrences distinct and forces a unique continuation
after halting. -/
theorem exists_choiceTable_of_mem_SharpTIME (hf : f ∈ SharpTIME enc t) :
    ∃ (c k : ℕ) (State : Type) (_ : Finite State) (table : MultiTapePTM k Bool State),
      ∀ a length, c * t (enc a).length + c ≤ length → table.acceptCount (enc a) length = f a := by
  obtain ⟨c₁, c₂, k, State, hfinite, machine, _, hm⟩ := hf
  obtain ⟨width, hwidth, hcodes⟩ := machine.exists_branchWidth
  refine ⟨(c₁ + c₂) * width, _, _, inferInstance,
    MultiTapeCTM.CountingChoice.table hwidth machine, ?_⟩
  intro a length hl
  obtain ⟨hhalt, hcount⟩ := hm a
  have htime : c₁ * t (enc a).length + c₂ ≤ (c₁ + c₂) * t (enc a).length + (c₁ + c₂) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  have hle : (c₁ * t (enc a).length + c₂) * width ≤ length := by
    refine (Nat.mul_le_mul_right _ htime).trans ?_
    convert hl using 1
    ring
  exact (MultiTapeCTM.CountingChoice.acceptCount_table_of_halts hwidth machine (enc a)
    (hcodes (enc a)) hhalt hle).trans hcount

/-- A time-bounded native count has a deterministic verifier that is linear in the encoded
input–certificate pair. At every certificate length above the affine threshold, there is
exactly one accepted certificate per accepting terminal branch. -/
theorem exists_verifier_of_mem_SharpTIME (hf : f ∈ SharpTIME enc t) :
    ∃ (V : α × List Bool → Bool) (c : ℕ),
      MultiTapeTM.ComputableInOWithOutput V (encProd enc encBits) encBool
        (fun p => (encProd enc encBits p).length) (fun p => (encProd enc encBits p).length) ∧
      ∀ a length, c * t (enc a).length + c ≤ length → acceptCount V a length = f a := by
  obtain ⟨c, _, _, hfinite, table, hcount⟩ := exists_choiceTable_of_mem_SharpTIME hf
  exact ⟨fun p => decide (table.runClosedCoins p.2 (enc p.1) = [true]), c,
    MultiTapePTM.computableInO_decide_runClosedCoins table, hcount⟩

/-- A polynomial-time accepting-path counter belongs to the existing verifier-defined `#P`.
This is the forward native-machine correspondence, with its affine polynomial clock. -/
theorem SharpTIME.subset_SharpP (d : ℕ) : SharpTIME enc (· ^ d) ⊆ SharpP enc := by
  rintro f ⟨c₁, c₂, k, State, hfinite, machine, _, hm⟩
  let p : Polynomial ℕ := Polynomial.C c₁ * Polynomial.X ^ d + Polynomial.C c₂
  have heq : f = fun a => machine.acceptCount (p.eval (enc a).length)
      (Cfg.init machine.initial (enc a)) :=
    funext fun a => by simpa [p] using (hm a).2.symm
  exact heq ▸ machine.acceptCount_mem_SharpP enc p

/-- The existing verifier-defined `#P` is the union of the polynomial-time native counting
classes. The all-branches clock can be enlarged to an affine power without changing the count. -/
theorem mem_SharpP_iff_exists_mem_SharpTIME :
    f ∈ SharpP enc ↔ ∃ d, f ∈ SharpTIME enc (· ^ d) := by
  refine ⟨fun hf => ?_, fun ⟨d, hf⟩ => SharpTIME.subset_SharpP d hf⟩
  obtain ⟨k, State, hfinite, machine, p, hnon, hm⟩ :=
    mem_SharpP_iff_exists_machine.mp hf
  obtain ⟨c, d, hbound⟩ :=
    polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
  refine ⟨d, c * 2 ^ d, c, k, State, hfinite, machine, hnon, fun a => ?_⟩
  obtain ⟨hhalt, hcount⟩ := hm a
  have hle : p.eval (enc a).length ≤ c * 2 ^ d * (enc a).length ^ d + c :=
    (hbound _).trans (Nat.mul_add_one_pow_le_two_pow c d _)
  exact ⟨hhalt.mono hle, (hhalt.branchCount_eq hle _).trans hcount⟩

end Cslib.Complexity
