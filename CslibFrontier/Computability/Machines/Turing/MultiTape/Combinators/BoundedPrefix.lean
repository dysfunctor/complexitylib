/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Evaluating functions that depend only on a bounded suffix prefix

If `f : α × List Bool → β` is computable in polynomial time on `encProd encA encBits`,
`cap : α → ℕ` is unary polynomial-time on `encA`, and `f (a, raw) = f (a, raw.take (cap a + 1))`
for all `a` and `raw`, then `f` is computed by a single deterministic multi-tape Turing machine
whose worst-case time and space on `(a, raw)` are bounded by polynomials in `(encA a).length`
alone, completely independent of `raw.length`.

Conversely, any deterministic multi-tape Turing machine on `encProd encA encBits` whose time bound
`t (encA p.1).length` depends only on the framed first coordinate depends only on the
`t (encA a).length`-bit prefix of the suffix `raw` (`inputClocked_eq_take_of_le`), and whenever `t`
is polynomially bounded the function is polynomial-time on the full pair encoding
(`computableInPolyTime_of_inputClocked`).

This eliminates arbitrary raw-input length dependence for bounded-length verifiers (for example,
cryptographic verifiers that reject oversized prover strings before parsing them) and captures
sequential prefix locality for input-length-clocked advice deciders.

The forward machine is the composition of `f` with the projections of
`Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame` and
`Turing.MultiTapeTM.ComputableInOWithOutput.takeAfterFrame`.

## Main results

* `Turing.MultiTapeTM.computableInTimeAndSpace_boundedPrefix`: polynomial-time functions depending
  only on a bounded prefix of the suffix run in time and space polynomial in `(encA a).length`.
* `Turing.MultiTapeTM.inputClocked_eq_take_of_le`: prefix locality for functions timed in
  `(encA p.1).length`.
* `Turing.MultiTapeTM.computableInPolyTime_of_inputClocked`: functions timed polynomially in
  `(encA p.1).length` are computable in polynomial time on `encProd encA encBits`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib

/-- Any polynomial-time function `f : α × List Bool → β` whose value on `(a, raw)` depends only on
`raw.take (cap a + 1)` — where `cap : α → ℕ` is unary polynomial-time — can be computed by one
multi-tape Turing machine whose worst-case time and space on `(a, raw)` are bounded by polynomials
in `(encA a).length` alone, independent of `raw.length`. -/
theorem computableInTimeAndSpace_boundedPrefix
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {cap : α → ℕ} {f : α × List Bool → β}
    (hcap : ComputableInPolyTime cap encA encUnary)
    (hf : ComputableInPolyTime f (encProd encA encBits) encB)
    (hagree : ∀ a (raw : List Bool), f (a, raw) = f (a, raw.take (cap a + 1))) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State)
      (t s : ℕ → ℕ),
      PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      tm.ComputesFunInTimeAndSpace (encProd encA encBits) encB f
        (fun p => t (encA p.1).length) (fun p => s (encA p.1).length) := by
  have hcap' := ComputableInPolyTime.unary_add' hcap (ComputableInPolyTime.const 1)
  obtain ⟨Tc, Sc, hTc, hSc, hc⟩ := hcap'.exists_computableInO
  obtain ⟨Tf, Sf, hTf, hSf, hv⟩ := hf.exists_computableInO
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩ :=
    hv.comp
      ((ComputableInOWithOutput.fstAfterFrame encA encBits).prod
      (ComputableInOWithOutput.takeAfterFrame hc))
  let size (p : α × List Bool) := (encA p.1).length
  obtain ⟨t, ht, htle⟩ : PolyBounded size fun p =>
      c * (size p + (size p + Tc p.1) + Tf (p.1, p.2.take (cap p.1 + 1)) + 1) := by
    growth_poly
  obtain ⟨s, hs, hsle⟩ : PolyBounded size fun p =>
      c * (size p + (size p + Sc p.1) + Sf (p.1, p.2.take (cap p.1 + 1)) + 1) := by
    growth_poly
  refine ⟨k, State, hfin, tm, t, s, ht, hs, fun p => ?_⟩
  have h := htm p
  simp only [Function.comp_apply, ← hagree] at h
  exact ⟨h.1, h.2.1.mono (htle p), h.2.2.mono (hsle p)⟩

/-- Prefix locality for a function `f : α × List Bool → β` computed on `encProd encA encBits`
within time `t (encA p.1).length` (with any space bound `s`): whenever `t (encA a).length ≤ m`,
`f (a, raw.take m) = f (a, raw)`. -/
theorem inputClocked_eq_take_of_le {α β : Type*} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α × List Bool → β} {t : ℕ → ℕ} {s : α × List Bool → ℕ}
    (hf : ComputableInTimeAndSpace f (encProd encA encBits) encB
      (fun p => t (encA p.1).length) s)
    (a : α) (raw : List Bool) {m : ℕ} (hm : t (encA a).length ≤ m) :
    f (a, raw.take m) = f (a, raw) := by
  rcases le_or_gt raw.length m with hlen | hlen
  · rw [List.take_of_length_le hlen]
  · obtain ⟨k, State, _, tm, htm⟩ := hf
    have h1 := (htm (a, raw.take m)).runFrom_of_le (le_refl (t (encA a).length))
    have h2 := (htm (a, raw)).runFrom_of_le (le_refl (t (encA a).length))
    have hmatch := tm.matches_runFrom_append (delimit (encA a) ++ raw.take m) (raw.drop m)
      (t := t (encA a).length)
      (by simp only [List.length_append, List.length_take_of_le hlen.le]; omega)
    have hout : (tm.runFrom (tm.initCfg (encProd encA encBits (a, raw.take m)))
          (t (encA a).length)).output =
        (tm.runFrom (tm.initCfg (encProd encA encBits (a, raw)))
          (t (encA a).length)).output := by
      have h := hmatch.output
      rw [List.append_assoc, List.take_append_drop] at h
      exact h
    rw [h1.2, h2.2] at hout
    exact encB.injective hout

/-- Any function `f : α × List Bool → β` computed on `encProd encA encBits` in time polynomially
bounded in `(encA p.1).length` (with any space bound `s`) is
`ComputableInPolyTime f (encProd encA encBits) encB`. -/
theorem computableInPolyTime_of_inputClocked {α β : Type*}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α × List Bool → β} {t : ℕ → ℕ} {s : α × List Bool → ℕ}
    (ht : PolynomiallyBounded t)
    (hf : ComputableInTimeAndSpace f (encProd encA encBits) encB
      (fun p => t (encA p.1).length) s) :
    ComputableInPolyTime f (encProd encA encBits) encB := by
  obtain ⟨ct, dt, ht_le⟩ := polynomiallyBounded_iff_le.mp ht
  exact (hf.mono (fun p => (ht_le (encA p.1).length).trans <|
    Nat.mul_le_mul_left ct (Nat.pow_le_pow_left
      (Nat.add_le_add_right (length_le_encProd_left encA encBits p) 1) dt))
    (fun _ => le_rfl)).computableInPolyTime (t := fun n => ct * (n + 1) ^ dt) (by fun_prop)

end Turing.MultiTapeTM
