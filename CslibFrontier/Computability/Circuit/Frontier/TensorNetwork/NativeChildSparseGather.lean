/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather

/-!
# Native gathers into disjoint intervals of the child tape

The child site supplies only its incident fields. The existing three-word gather
cursor can copy these directly into a larger tape at absolute destinations.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather

open WordRAM Finset

variable {n : ℕ}

/-- The complete physical image of a sparse three-word gather row tape. -/
structure Intervals (rows low high : ℕ) (mem : ℕ → ℕ)
    (source target width : Fin n → ℕ) : Prop where
  rowsBefore : rows + 3 * n ≤ low
  sourceBefore : ∀ i, source i + width i ≤ low
  destinationAfter : ∀ i, low ≤ target i
  destinationBefore : ∀ i, target i + width i ≤ high
  sources : ∀ i, mem (rows + 3 * i.val) = source i
  targets : ∀ i, mem (rows + 3 * i.val + 1) = target i
  widths : ∀ i, mem (rows + 3 * i.val + 2) = width i
  disjoint : ∀ i j, i ≠ j → ∀ k : Fin (width i),
    ¬(target j ≤ target i + k.val ∧ target i + k.val < target j + width j)

/-- Gather each physical row whose source lies entirely before or entirely after the output band.
Each source endpoint has its own word-size bound. All cells outside the copied intervals,
including gaps between child fields, keep their initial values. -/
theorem gather_intervals_exec_of_source_separated {w rows low high : ℕ} {mem : ℕ → ℕ}
    {source target width : Fin n → ℕ} (rowsBefore : rows + 3 * n ≤ low)
    (sourceSeparated : ∀ i, source i + width i ≤ low ∨ high ≤ source i)
    (sourceFits : ∀ i, Fits w (source i + width i))
    (destinationAfter : ∀ i, low ≤ target i)
    (destinationBefore : ∀ i, target i + width i ≤ high)
    (sources : ∀ i, mem (rows + 3 * i.val) = source i)
    (targets : ∀ i, mem (rows + 3 * i.val + 1) = target i)
    (widths : ∀ i, mem (rows + 3 * i.val + 2) = width i)
    (disjoint : ∀ i j, i ≠ j → ∀ k : Fin (width i),
      ¬(target j ≤ target i + k.val ∧ target i + k.val < target j + width j))
    (one : Fits w 1) (room : Fits w (max low high)) :
    ∃ y, ExecWithin w code (initial rows n mem) y (7 * (∑ i, width i) + 13 * n + 2) ∧
      (∀ (i : Fin n) (b : Fin (width i)), y.mem (target i + b.val) = mem (source i + b.val)) ∧
      ∀ a, (∀ i, ¬(target i ≤ a ∧ a < target i + width i)) → y.mem a = mem a := by
  let I (j : ℕ) (x : Data 10) :=
    j ≤ n ∧ x.regs cursor = rows + 3 * j ∧ x.regs limit = rows + 3 * n ∧
    (∀ (i : Fin n), i.val < j → ∀ b : Fin (width i),
      x.mem (target i + b.val) = mem (source i + b.val)) ∧
    ∀ a, (∀ i, ¬(target i ≤ a ∧ a < target i + width i)) → x.mem a = mem a
  let layout : FieldTape (Fin n) n := ⟨Equiv.refl _, width⟩
  let cost (j : ℕ) := 7 * pending layout j + 13 * (n - j)
  let x := initial rows n mem
  have start : I 0 x := by
    refine ⟨Nat.zero_le _, ?_, rfl, fun i h => (Nat.not_lt_zero i.val h).elim, fun _ _ => rfl⟩
    change (initial rows n mem).regs cursor = rows + 3 * 0
    have distinct : cursor ≠ limit := by decide
    simp only [initial, Function.update_of_ne distinct, Function.update_self,
      Nat.mul_zero, Nat.add_zero]
  have lowerFit := room.of_le (Nat.le_max_left low high)
  have upperFit := room.of_le (Nat.le_max_right low high)
  have advance : ∀ j x, I j x → (Cond.lt cursor limit).Holds x →
      ∃ j' y ticks, ExecWithin w body x y ticks ∧ I j' y ∧ ticks + 2 + cost j' ≤ cost j := by
    intro j x state go
    obtain ⟨hj, atIndex, atEnd, written, frame⟩ := state
    change x.regs cursor < x.regs limit at go
    rw [atIndex, atEnd] at go
    have jr : j < n := by omega
    let i : Fin n := ⟨j, jr⟩
    have outsideBand (a : ℕ) (ha : a < low ∨ high ≤ a) : x.mem a = mem a := by
      apply frame
      intro k inside
      have lower := destinationAfter k
      have upper := destinationBefore k
      omega
    have sourceAt : x.mem (rows + 3 * j) = source i :=
      (outsideBand _ (Or.inl (by omega))).trans (sources i)
    have targetAt : x.mem (rows + 3 * j + 1) = target i :=
      (outsideBand _ (Or.inl (by omega))).trans (targets i)
    have widthAt : x.mem (rows + 3 * j + 2) = width i :=
      (outsideBand _ (Or.inl (by omega))).trans (widths i)
    have copySeparated : source i + width i ≤ target i ∨ target i + width i ≤ source i :=
      (sourceSeparated i).imp (fun h => h.trans (destinationAfter i))
        (fun h => (destinationBefore i).trans h)
    obtain ⟨y, run, next, stop, memory⟩ :=
      body_exec_of_separated x atIndex one (lowerFit.of_le (by omega)) sourceAt targetAt widthAt
        (sourceFits i) (upperFit.of_le (destinationBefore i)) copySeparated
    refine ⟨j + 1, y, _, run, ?_, ?_⟩
    · refine ⟨jr, next.trans (by omega), stop.trans atEnd, ?_, ?_⟩
      · intro k hk b
        rw [memory]
        by_cases same : k = i
        · subst k
          rw [ArrayCopy.copyPrefix_read b.isLt]
          apply outsideBand
          exact (sourceSeparated i).imp
            (fun h => (Nat.add_lt_add_left b.isLt _).trans_le h)
            (fun h => h.trans (Nat.le_add_right ..))
        · rw [ArrayCopy.copyPrefix_outside (disjoint k i same b)]
          have hne : k.val ≠ j := fun eq => same (Fin.ext eq)
          exact written k (by omega) b
      · intro a outside
        rw [memory, ArrayCopy.copyPrefix_outside (outside i)]
        exact frame a outside
    · have budget : pending layout j = width i + pending layout (j + 1) :=
        pending_next layout i
      dsimp only [cost]
      rw [budget, Nat.mul_add]
      omega
  obtain ⟨j, y, run, done, stopped⟩ := ExecWithin.loop_potential_state I cost advance start
  obtain ⟨jLe, atIndex, atEnd, written, frame⟩ := done
  have final : j = n := by
    change ¬y.regs cursor < y.regs limit at stopped
    rw [atIndex, atEnd] at stopped
    omega
  have startCost : cost 0 = 7 * (∑ i, width i) + 13 * n := by
    simp only [cost, pending, Nat.zero_le, ite_true, Nat.sub_zero]
    rfl
  rw [startCost] at run
  exact ⟨y, run, fun i b => written i (final.symm ▸ i.isLt) b, frame⟩

/-- Copy the exact interval of each physical row with all sources below the output band.
All cells outside the copied intervals, including gaps between child fields, keep their
initial values. -/
theorem gather_intervals_exec {w rows low high : ℕ} {mem : ℕ → ℕ}
    {source target width : Fin n → ℕ} (image : Intervals rows low high mem source target width)
    (one : Fits w 1) (room : Fits w (max low high)) :
    ∃ y, ExecWithin w code (initial rows n mem) y (7 * (∑ i, width i) + 13 * n + 2) ∧
      (∀ (i : Fin n) (b : Fin (width i)), y.mem (target i + b.val) = mem (source i + b.val)) ∧
      ∀ a, (∀ i, ¬(target i ≤ a ∧ a < target i + width i)) → y.mem a = mem a :=
  gather_intervals_exec_of_source_separated image.rowsBefore
    (fun i => Or.inl (image.sourceBefore i))
    (fun i => room.of_le ((image.sourceBefore i).trans (Nat.le_max_left ..)))
    image.destinationAfter image.destinationBefore image.sources image.targets image.widths
    image.disjoint one room

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather
