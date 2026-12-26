/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-! Binary fold and course-of-values stage-table clients: a growing natural accumulator, a captured
Boolean input, zero iterations, uninhabited-type and `ComputableInPolySpace`-combine `rangeFold`
boundaries, `anyRange`/`allRange` scans, and `bitsCourseOfValues`. -/

public section

namespace CslibFrontierTests.PolySpaceFold

open Turing.MultiTapeTM

/-- Count from zero to a binary input using the invariant-based interface. -/
theorem count_spec :
    ComputableInPolySpace (fun n : ℕ => n.fold (fun _ _ a => a + 1) 0) encNat encNat ∧
      ∀ n : ℕ, n.fold (fun _ _ a => a + 1) 0 = n := by
  apply ComputableInPolySpace.natFold_spec
    (step := fun (_ : ℕ) _ a => a + 1) ComputableInPolyTime.id'
    (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.const 0))
    (ComputableInPolySpace.of_polyTime (by fun_prop))
    (fun _ k a => a = k) (fun _ => rfl) (fun _ _ _ _ h => congrArg (· + 1) h)
    ComputableInPolyTime.id'.polyBounded_length
  intro n k a hk ha
  rw [ha]
  exact length_encNat_mono hk

/-- The raw bound interface retains the original input across all iterations. -/
@[expose] def copyFlag (p : ℕ × Bool) : Bool := p.1.fold (fun _ _ _ => p.2) false

theorem copyFlag_computable :
    ComputableInPolySpace copyFlag (encProd encNat encBool) encBool := by
  apply ComputableInPolySpace.natFold
    (step := fun p _ _ => p.2) (ComputableInPolyTime.fst encNat encBool)
    (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.const false))
    (ComputableInPolySpace.of_polyTime (by fun_prop)) (PolyBounded.const 1)
  intro p k hk
  simp only [encBool_apply, List.length_singleton, le_refl]

end CslibFrontierTests.PolySpaceFold

end

namespace CslibFrontierTests.PolySpaceFold

open Turing.MultiTapeTM

example (n : ℕ) (b : Bool) :
    copyFlag (0, b) = false ∧ copyFlag (n + 1, b) = b ∧ n.fold (fun _ _ a => a + 1) 0 = n :=
  ⟨by simp only [copyFlag, Nat.fold_zero], by simp only [copyFlag, Nat.fold_succ], count_spec.2 n⟩

private inductive NoDefault : Type
  | seed

private def encNoDefault : NoDefault ↪ List Bool where
  toFun _ := []
  inj' a b _ := by cases a; cases b; rfl

private def encEmpty : Empty ↪ List Bool where
  toFun := Empty.elim
  inj' a := Empty.elim a

-- `rangeFold` needs neither `Inhabited γ` nor `Inhabited β`, and accepts a `ComputableInPolySpace`
-- (not only polynomial-time) combine function.
example {comb : List Bool → Bool → List Bool} {f : ℕ × ℕ → Bool}
    (hcomb : ComputableInPolySpace (fun p : List Bool × Bool => comb p.1 p.2)
      (encProd encBits encBool) encBits)
    (hcomb_len : ∀ acc b, (comb acc b).length ≤ acc.length + 1)
    (hf : ComputableInPolySpace (fun p : ℕ × ℕ => f p) (encProd encUnary encUnary) encBool) :
    ComputableInPolySpace (fun _ : Empty => (0 : ℕ).fold (fun _ _ acc => acc) NoDefault.seed)
      encEmpty encNoDefault ∧
    ComputableInPolySpace (fun n : ℕ => n.fold (fun i _ acc => comb acc (f (n, i))) [])
      encUnary encBits ∧
    (0 : ℕ).fold (fun i _ acc => comb acc (f (0, i))) [] = [] := by
  refine ⟨?_, ?_, Nat.fold_zero _ _⟩
  · exact ComputableInPolySpace.rangeFold (f := fun (_ : Empty) (_ : ℕ) => false)
      (fun acc (_ : Bool) => acc) NoDefault.seed
      (ComputableInPolyTime.of_finite _) (ComputableInPolySpace.of_polyTime (.of_finite _))
      (ComputableInPolySpace.of_polyTime (.fst encNoDefault encBool)) (.const 0)
      fun y => Empty.elim y
  · refine ComputableInPolySpace.rangeFold comb [] ComputableInPolyTime.id' hf hcomb
      (ComputableInPolyTime.id' (encIn := encUnary)).polyBounded_length fun n m hm => ?_
    have hlen (m : ℕ) : (m.fold (fun i _ acc => comb acc (f (n, i))) []).length ≤ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.fold_succ]
        exact (hcomb_len _ _).trans (Nat.succ_le_succ ih)
    simpa only [encBits_apply, encUnary_apply, List.length_replicate] using (hlen m).trans hm

-- `anyRange` and `allRange` handle abstract `ComputableInPolySpace` predicates and match empty
-- (`n = 0`) and nonempty range scans.
example {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {g : α → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hg : ComputableInPolySpace (fun p : α × ℕ => g p.1 p.2) (encProd enc encUnary) encBool) :
    ComputableInPolySpace (fun y => (List.range (n y)).any (g y)) enc encBool ∧
    ComputableInPolySpace (fun y => (List.range (n y)).all (g y)) enc encBool ∧
    ComputableInPolySpace (fun k : ℕ => (List.range k).any (fun i => decide (i = 1)))
      encUnary encBool ∧
    ComputableInPolySpace (fun k : ℕ => (List.range k).all (fun i => decide (i < 2)))
      encUnary encBool ∧
    ((List.range 0).any (fun i => decide (i = 1)) = false ∧
      (List.range 0).all (fun i => decide (i < 2)) = true ∧
      (List.range 2).any (fun i => decide (i = 1)) = true ∧
      (List.range 3).all (fun i => decide (i < 2)) = false) := by
  refine ⟨ComputableInPolySpace.anyRange hn hg, ComputableInPolySpace.allRange hn hg, ?_, ?_,
    ⟨rfl, rfl, by decide, by decide⟩⟩
  · exact ComputableInPolySpace.anyRange ComputableInPolyTime.id' (.of_polyTime (by polytime))
  · exact ComputableInPolySpace.allRange ComputableInPolyTime.id' (.of_polyTime (by polytime))

-- `bitsCourseOfValues` certifies stage-table recursion from any `ComputableInPolySpace` Boolean
-- step on `encBits` with no extra element bound, matching concrete stage tables at `n = 0` and `4`.
example {step : List Bool → Bool} (hstep : ComputableInPolySpace step encBits encBool) :
    let altStep : List Bool → Bool := fun T => !T.getD (T.length - 1) true
    ComputableInPolySpace (Cslib.ForMathlib.List.courseOfValues step) encUnary encBits ∧
    ComputableInPolySpace (Cslib.ForMathlib.List.courseOfValues altStep) encUnary encBits ∧
    Cslib.ForMathlib.List.courseOfValues altStep 0 = [] ∧
    Cslib.ForMathlib.List.courseOfValues altStep 4 = [false, true, false, true] := by
  intro altStep
  refine ⟨ComputableInPolySpace.bitsCourseOfValues hstep,
    ComputableInPolySpace.bitsCourseOfValues (.of_polyTime ?_), rfl, by decide⟩
  unfold altStep
  polytime

end CslibFrontierTests.PolySpaceFold
