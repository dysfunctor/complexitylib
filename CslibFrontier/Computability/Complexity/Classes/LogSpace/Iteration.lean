/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.EquivalenceClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.UnaryHeader

/-!
# Iterating a bounded counter in logarithmic space

A deterministic step can read both the original input and the current counter.
Number each pair of a time and a counter value by a single vertex. Reversing
the edges makes predecessors unique, so a directed reachability test in L can
locate the final value. There are no waiting edges, even for a stationary step.

## Main results

* `Turing.MultiTapeTM.ComputableInLogSpace.iterate_unary` computes an exact
  iterate given the initial value, number of steps and a strict bound in unary.
-/

public section

open Cslib.Complexity Relation

namespace Turing.MultiTapeTM.ComputableInLogSpace

private def advance (n : ℕ) (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  n * (p / n + 1) + f (p % n)

private theorem iterate_iff {n t s i : ℕ} {f : ℕ → ℕ}
    (bound : ∀ k ≤ t, f^[k] s < n) (hi : i < n) :
    let N := (t + 1) * n
    let edge := fun p q => p < N ∧ q < N ∧ p = advance n f q
    n * t + i < N ∧ s < N ∧ ReflTransGen edge (n * t + i) s ↔ i = f^[t] s := by
  intro N edge
  have pos := Nat.zero_lt_of_lt hi
  have step (k : ℕ) (hk : k ≤ t) :
      advance n f (n * k + f^[k] s) = n * (k + 1) + f^[k + 1] s := by
    simp [advance, Nat.mul_add_div pos, Nat.div_eq_of_lt (bound k hk),
      Nat.mod_eq_of_lt (bound k hk), Function.iterate_succ_apply']
  have small (k : ℕ) (hk : k ≤ t) : n * k + f^[k] s < N :=
    Nat.mul_add_lt_mul_of_lt_of_lt (Nat.lt_succ_of_le hk) (bound k hk)
  constructor
  · rintro ⟨_, _, path⟩
    have inv {p : ℕ} (h : ReflTransGen edge p s) : ∃ k ≤ t, p = n * k + f^[k] s := by
      induction h using ReflTransGen.head_induction_on with
      | refl => exact ⟨0, Nat.zero_le _, by simp⟩
      | @head x y e _ ih =>
        obtain ⟨k, hk, rfl⟩ := ih
        have eq := e.2.2.trans (step k hk)
        refine ⟨k + 1, ?_, eq⟩
        have lt : x < (t + 1) * n := e.1
        rw [eq, Nat.mul_comm (t + 1)] at lt
        have lt := (Nat.le_add_right _ _).trans_lt lt
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left lt)
    obtain ⟨k, hk, eq⟩ := inv path
    have ht := congrArg (· / n) eq
    simp only [Nat.mul_add_div pos, Nat.div_eq_of_lt hi,
      Nat.div_eq_of_lt (bound k hk), Nat.add_zero] at ht
    subst k
    exact Nat.add_left_cancel eq
  · rintro rfl
    have path (k : ℕ) (hk : k ≤ t) : ReflTransGen edge (n * k + f^[k] s) s := by
      induction k with
      | zero => simpa using ReflTransGen.refl (r := edge) (a := s)
      | succ k ih =>
        have le := Nat.le_of_succ_le hk
        exact .head ⟨small _ hk, small _ le, (step k le).symm⟩ (ih le)
    exact ⟨small t le_rfl, by simpa using small 0 (Nat.zero_le _), path t le_rfl⟩

/-- Iterate a logspace step a unary number of times. The unary state need
only stay below the supplied unary bound along the actual computation. -/
theorem iterate_unary {α : Type} {e : α ↪ List Bool} {n s t : α → ℕ}
    {f : α → ℕ → ℕ}
    (hn : ComputableInLogSpace n e encUnary) (hs : ComputableInLogSpace s e encUnary)
    (ht : ComputableInLogSpace t e encUnary)
    (hf : ComputableInLogSpace (fun z : α × ℕ => f z.1 z.2) (encProd e encUnary) encUnary)
    (bound : ∀ a k, k ≤ t a → (f a)^[k] (s a) < n a) :
    ComputableInLogSpace (fun a => (f a)^[t a] (s a)) e encUnary := by
  let edge : Set ((α × ℕ) × ℕ × ℕ) :=
    {((a, _), p, q) | p = advance (n a) (f a) q}
  have he : edge ∈ L (encProd (encProd e encUnary) (encProd encUnary encUnary)) := by
    refine ⟨fun z => decide (z.2.1 = advance (n z.1.1) (f z.1.1) z.2.2), ?_,
      fun _ => decide_eq_true_iff.symm⟩
    fun_prop [advance]
  have size : ComputableInLogSpace (fun z : α × ℕ => (t z.1 + 1) * n z.1)
      (encProd e encUnary) encUnary := by fun_prop
  have target : ComputableInLogSpace (fun z : α × ℕ => n z.1 * t z.1 + z.2)
      (encProd e encUnary) encUnary := by fun_prop
  obtain ⟨A, ⟨test, htest, spec⟩, path⟩ :=
    reflTransGen_mem_L_of_unique_predecessor size target (hs.comp' (fst e encUnary)) he
  refine ((bitsFindIdx _root_.id).comp' (hn.mapToBits_range htest)).congr_fun fun x => ?_
  have ok (i : ℕ) (hi : i < n x) : test (x, i) = true ↔ i = (f x)^[t x] (s x) := by
    rw [← spec, path (x, i) fun _ _ _ _ l r _ => l.2.2.trans r.2.2.symm]
    exact iterate_iff (bound x) hi
  symm
  rw [List.findIdx_map]
  apply (List.findIdx_eq (by simpa using bound x (t x) le_rfl)).mpr
  simp only [Function.comp_apply, id_eq, List.getElem_range]
  exact ⟨(ok _ (bound _ _ le_rfl)).mpr rfl, fun j hj => Bool.eq_false_iff.mpr fun h =>
    hj.ne ((ok j (hj.trans (bound _ _ le_rfl))).mp h)⟩

end Turing.MultiTapeTM.ComputableInLogSpace
