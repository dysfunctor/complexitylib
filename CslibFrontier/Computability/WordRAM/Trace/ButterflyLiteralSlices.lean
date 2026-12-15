/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock

/-!
# Literal slices of the physical public description

The padding is before the first advice write. Each bucket receives an interval of
the original description by intersecting its absolute row range with that write
segment. The interval lengths sum to exactly the original description length.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices

open Layers Probe

/-- Number of description words strictly preceding the given physical row. -/
def cut (pad length row : ℕ) := min length (row - pad)

/-- Source words to copy for a bucket with the stated first row and capacity. -/
def count (pad length base size : ℕ) := cut pad length (base + size) - cut pad length base

/-- The copied interval is exactly the set of description addresses physically in the bucket. -/
theorem mem_iff {pad length base size i : ℕ} :
    cut pad length base ≤ i ∧ i < cut pad length base + count pad length base size ↔
      i < length ∧ base ≤ pad + i ∧ pad + i < base + size := by
  simp only [cut, count]
  omega

/-- Source offsets and lengths always remain within the description. -/
theorem end_le (pad length base size : ℕ) :
    cut pad length base + count pad length base size ≤ length := by
  simp only [cut, count]
  omega

/-- A bucket never receives more words than it has physical rows. -/
theorem count_le (pad length base size : ℕ) : count pad length base size ≤ size := by
  simp only [count, cut]
  omega

private theorem telescope (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ) :
    ∑ i : Fin n, (f (i.val + 1) - f i.val) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have h0 : f 0 ≤ f n := hf (Nat.zero_le n)
    have hn : f n ≤ f (n + 1) := hf (Nat.le_succ n)
    omega

/-- Across all physical lanes every advice word is charged once. -/
theorem sum_counts (h low t length : ℕ) (cap : length + t ≤ 2 ^ (h + low)) :
    let S := 2 ^ low
    let pad := 2 ^ (h + low) - (length + t)
    ∑ l : Lane h, count pad length (l.val * S) S = length := by
  intro S pad
  let f := fun i => cut pad length (i * S)
  have hf : Monotone f := by
    intro i j hij
    dsimp only [f, cut]
    exact min_le_min_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hij) _)
  have step (l : Lane h) : count pad length (l.val * S) S = f (l.val + 1) - f l.val := by
    simp [count, f, Nat.succ_mul]
  simp only [step]
  rw [telescope f hf]
  simp only [f, cut, Nat.zero_mul, Nat.zero_sub, Nat.min_zero, Nat.sub_zero]
  rw [show 2 ^ h * S = 2 ^ (h + low) by simp [S, pow_add]]
  dsimp [pad]
  omega

/-- Position i of the description is the actual native advice write, with empty
command bits. This holds for repeated advice addresses and zero-length buckets. -/
theorem event_at {w : ℕ} (h low t : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (i : Fin advice.length) :
    let pad := 2 ^ (h + low) - (advice.length + t)
    (Clock.literals h low t advice)[pad + i.val]? =
      some (Fin.append (probeBits true (advice.get i).1 (advice.get i).2) (fun _ => false)) := by
  intro pad
  unfold Clock.literals
  rw [List.getElem?_append_right (by simp [pad])]
  simp [pad]

/-- Assigning intact buckets to any finite list of jobs charges each literal once,
including when a job receives several buckets or none. -/
theorem sum_assigned {h low : ℕ} (t length : ℕ) (cap : length + t ≤ 2 ^ (h + low))
    {J : Type*} [Fintype J] [DecidableEq J] (owner : Lane h → J) :
    let S := 2 ^ low
    let pad := 2 ^ (h + low) - (length + t)
    (∑ j, ∑ l, if owner l = j then count pad length (l.val * S) S else 0) = length := by
  intro S pad
  rw [Finset.sum_comm]
  simpa using sum_counts h low t length cap

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.LiteralSlices
