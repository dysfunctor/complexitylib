/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshPaddingTape

/-!
# Read prepared fields after writes to evolving source memory

The padding loop writes to the current memory, so a later field may read an
earlier prepared field. Pairwise disjoint destinations preserve all writes.
Addresses outside the destinations keep their initial values.
-/

public section

namespace Cslib.RotationMap.NativeRefreshPadding.Tape

open Cslib.WordRAM

/-- The current request writes the specified padded bit at its physical address. -/
theorem Request.outputMemory_at (q : Request) (mem : ℕ → ℕ) (i : Fin q.padded) :
    q.outputMemory mem (q.dst + i.val) =
      (BitString.zeroExtend (d' := q.padded) q.bits i).toNat := by
  have owns := And.intro (Nat.le_add_right q.dst i.val) (Nat.add_lt_add_left i.isLt q.dst)
  unfold Request.outputMemory
  rw [dite_eq_left owns]
  exact congrArg (fun j => (BitString.zeroExtend (d' := q.padded) q.bits j).toNat)
    (Fin.ext (by dsimp; omega))

/-- Every address excluded from the request intervals keeps its initial value. -/
theorem fold_frame (xs : List Request) (mem : ℕ → ℕ) (a : ℕ)
    (outside : ∀ q ∈ xs, a < q.dst ∨ q.dst + q.padded ≤ a) :
    xs.foldl (fun mem q => q.outputMemory mem) mem a = mem a := by
  induction xs generalizing mem with
  | nil => rfl
  | cons q xs ih =>
    rw [List.foldl_cons, ih _ (fun q h => outside q (List.mem_cons_of_mem _ h))]
    exact q.outputMemory_outside mem (outside q List.mem_cons_self)

/-- A request's written cells persist when all destination intervals are pairwise disjoint. -/
theorem fold_reads (xs : List Request) (mem : ℕ → ℕ)
    (apart : xs.Pairwise (fun q t => q.dst + q.padded ≤ t.dst ∨ t.dst + t.padded ≤ q.dst))
    (q : Request) (member : q ∈ xs) (i : Fin q.padded) :
    xs.foldl (fun mem q => q.outputMemory mem) mem (q.dst + i.val) =
      (BitString.zeroExtend (d' := q.padded) q.bits i).toNat := by
  induction xs generalizing mem with
  | nil => exact (List.not_mem_nil member).elim
  | cons t xs ih =>
    obtain ⟨outside, tail⟩ := List.pairwise_cons.mp apart
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with eq | member
    · subst t
      have other (t : Request) (ht : t ∈ xs) :
          q.dst + i.val < t.dst ∨ t.dst + t.padded ≤ q.dst + i.val := by
        have disjoint := outside t ht
        have bound := i.isLt
        omega
      exact (fold_frame xs _ _ other).trans (q.outputMemory_at mem i)
    · exact ih _ tail member

end Cslib.RotationMap.NativeRefreshPadding.Tape
