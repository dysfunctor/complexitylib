/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Summing and counting over a range with a stored counter

`Turing.MultiTapeTM.ComputableInSpaceWithOutput.countWith` counts the indices `i < m a` that satisfy
a
predicate `p (i, a)` of a stored index and the input, where `p` is in the context form of
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.loopWith`. The registers are the bound, the index
and the
count, so the space is that of the bound and of `p`, plus the logarithm of the length of the
input, for any number of indices. Majority and existence over the range are corollaries.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.sumWith`: a sum of natural weights when the budget
  also
  covers the length of their total.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.countWith`: the number of indices below a computed
  bound
  that satisfy a predicate in context form.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.majorityWith`: whether more than half of them do.
* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.anyWith`: whether one of them does.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpaceWithOutput Finset

/-- The registers of the counting loop. -/
private structure CountState where
  /-- The number of indices to enumerate. -/
  bound : ℕ
  /-- The next index. -/
  idx : ℕ
  /-- The accumulated weight of the indices below `idx`. -/
  count : ℕ

/-- Registers of the counting loop, as their fields. -/
private enc_structure encCountState : CountState logspace where
  bound : encNat, idx : encNat, count : encNat

/-- Add the next weight to the accumulator, or stop at the range bound. -/
private def sumStep {α : Type} (f : ℕ × α → ℕ) (q : CountState × α) : Option CountState :=
  if q.1.idx < q.1.bound then
    some ⟨q.1.bound, q.1.idx + 1, q.1.count + f (q.1.idx, q.2)⟩
  else none

/-- **Summing with a stored counter.** The range bound and each term are computed on the
read-only input, with the current binary index available to the term computation. The budget
also bounds the encoded total. All terms are natural, so partial sums meet the same bound. -/
theorem ComputableInSpaceWithOutput.sumWith {α : Type} {encA : α ↪ List Bool} {m : α → ℕ}
    {f : ℕ × α → ℕ} {S : α → ℕ} (hm : ComputableInSpaceWithOutput m encA encNat S)
    (hf : ComputableInSpaceWithOutput f (encProd encNat encA) encNat
      fun q => (encNat q.1).length + S q.2)
    (hsum : (fun a => (encNat (∑ i ∈ range (m a), f (i, a))).length) ≼ S) :
    ComputableInSpaceWithOutput (fun a => ∑ i ∈ range (m a), f (i, a)) encA encNat
      fun a => S a + Nat.log2 (encA a).length := by
  obtain ⟨cm, hmout⟩ := hm.length_le
  obtain ⟨cs, hcs⟩ := hsum
  have hreg :
    ComputableInSpaceWithOutput (fun q : CountState × α => q.1) (encProd encCountState encA)
      encCountState
      fun q => (encCountState q.1).length + (S q.2 + Nat.log2 (encA q.2).length) :=
    ((ComputableInLogSpace.fst _ encA).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)).mono_le fun _ => by omega
  have hfq : ComputableInSpaceWithOutput (fun q : CountState × α => f (q.1.idx, q.2))
      (encProd encCountState encA) encNat
      fun q => (encCountState q.1).length + (S q.2 + Nat.log2 (encA q.2).length) :=
    hf.comp_logSpace_context (f := fun q : CountState × α => (q.1.idx, q.2))
      (S := fun a => S a + Nat.log2 (encA a).length)
      (by fun_prop)
      (.of_le fun q => by enc_len [encCountState_apply, encCountStateFields])
      fun _ => by omega
  have hstep : ComputableInSpaceWithOutput (sumStep f) (encProd encCountState encA)
      (encSilentOption encCountState)
      fun q => (encCountState q.1).length + (S q.2 + Nat.log2 (encA q.2).length) := by
    space [sumStep]
  have hinit : ComputableInSpaceWithOutput (fun a => (⟨m a, 0, 0⟩ : CountState)) encA encCountState
      fun a => S a + Nat.log2 (encA a).length := by
    have _ : ComputableInSpaceWithOutput m encA encNat (fun a => S a + Nat.log2 (encA a).length) :=
      hm.mono_le fun _ => Nat.le_add_right _ _
    space
  have hloop := ComputableInSpaceWithOutput.loopWith (step := sumStep f)
    (B := fun a => 4 * (encNat (m a)).length + cs * (S a + 1) + 3 +
      (S a + Nat.log2 (encA a).length))
    (fun a j => ⟨m a, j, ∑ i ∈ range j, f (i, a)⟩) m
    hinit hstep (fun _ => rfl)
    (fun a j hj => by simp [sumStep, hj, sum_range_succ])
    (fun a => by simp [sumStep])
    (fun a j hj => by
      have h₁ := length_encNat_mono hj
      have h₂ : (encNat (∑ i ∈ range j, f (i, a))).length ≤ cs * (S a + 1) :=
        (length_encNat_mono (sum_mono_set (fun i => f (i, a)) (range_mono hj))).trans (hcs a)
      enc_len [encCountState_apply, encCountStateFields])
  refine (encCountState_count_budget hloop).weaken ⟨4 * cm + cs + 6, fun a => ?_⟩
  dsimp only
  have hn := hmout a
  dsimp only at hn
  nlinarith [Nat.zero_le (cm * Nat.log2 (encA a).length),
    Nat.zero_le (cs * Nat.log2 (encA a).length)]

/-- **Counting with a stored counter.** If the bound `m` is computable within `S`, and the
predicate `p` takes a stored index and the input within the length of the index plus `S`, then the
number of indices `i < m a` with `p (i, a)` is computable within `S + log₂ n` on inputs of length
`n`. -/
theorem ComputableInSpaceWithOutput.countWith {α : Type} {encA : α ↪ List Bool} {m : α → ℕ}
    {p : ℕ × α → Bool} {S : α → ℕ} (hm : ComputableInSpaceWithOutput m encA encNat S)
    (hp : ComputableInSpaceWithOutput p (encProd encNat encA) encBool
      fun q => (encNat q.1).length + S q.2) :
    ComputableInSpaceWithOutput (fun a => (List.range (m a)).countP fun i => p (i, a)) encA encNat
      fun a => S a + Nat.log2 (encA a).length := by
  let weight (q : ℕ × α) := if p q then 1 else 0
  have heq (a : α) (j : ℕ) : (∑ i ∈ range j, weight (i, a)) =
      (List.range j).countP (fun i => p (i, a)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih, List.range_succ, List.countP_append]
      cases h : p (j, a) <;> simp [weight, h]
  obtain ⟨cm, hcm⟩ := hm.length_le
  have hs := hm.sumWith (f := weight) (budget_ite hp (budget_const 1) (budget_const 0))
    ⟨cm, fun a => by
      dsimp only
      rw [heq]
      have hc := (List.range (m a)).countP_le_length (p := fun i => p (i, a))
      exact (length_encNat_mono (hc.trans_eq List.length_range)).trans (hcm a)⟩
  exact hs.of_enc_eq fun a => congrArg encNat (heq a _).symm

/-- **Majority over a range.** Whether more than half of the indices `i < m a` satisfy
`p (i, a)`, within `S + log₂ n`. -/
theorem ComputableInSpaceWithOutput.majorityWith {α : Type} {encA : α ↪ List Bool} {m : α → ℕ}
    {p : ℕ × α → Bool} {S : α → ℕ} (hm : ComputableInSpaceWithOutput m encA encNat S)
    (hp : ComputableInSpaceWithOutput p (encProd encNat encA) encBool
      fun q => (encNat q.1).length + S q.2) :
    ComputableInSpaceWithOutput
      (fun a => decide (m a < 2 * (List.range (m a)).countP fun i => p (i, a)))
      encA encBool fun a => S a + Nat.log2 (encA a).length :=
  budget_natLt (hm.mono_le fun _ => Nat.le_add_right _ _)
    (budget_natMul (ComputableInSpaceWithOutput.budget_const 2)
      (hm.countWith hp))

/-- **Existence over a range.** Whether some index `i < m a` satisfies `p (i, a)`, within
`S + log₂ n`. -/
theorem ComputableInSpaceWithOutput.anyWith {α : Type} {encA : α ↪ List Bool} {m : α → ℕ}
    {p : ℕ × α → Bool} {S : α → ℕ} (hm : ComputableInSpaceWithOutput m encA encNat S)
    (hp : ComputableInSpaceWithOutput p (encProd encNat encA) encBool
      fun q => (encNat q.1).length + S q.2) :
    ComputableInSpaceWithOutput (fun a => (List.range (m a)).any fun i => p (i, a)) encA encBool
      fun a => S a + Nat.log2 (encA a).length :=
  (budget_natLt (ComputableInSpaceWithOutput.budget_const 0)
    (hm.countWith hp)).of_enc_eq fun a => by
      congr 1
      rw [Bool.eq_iff_iff]
      simp [List.countP_pos_iff]

end Turing.MultiTapeTM
