/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitTransition

/-!
# Generate the complete public frame tape at arbitrary iteration depth

The input counter gives the number of rows. After the initial decrement the loop counts
linked visits, followed by a single terminal visit. Zero depth preserves the entire memory.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Schedule

open WordRAM Geometry ShrinkVertexStep Control

variable {K D : Type} [Fintype D] {T : BlockTables K D} {i t : Params}
variable {e l f w : ℕ} {link last : Code .exact (regs e)} {lb fb : State → ℕ}

def loop (p : Code .exact (regs e)) : Code .exact (regs e) :=
  .loop (positive e) (.seq (decrement e) p)

def code (link last : Code .exact (regs e)) : Code .exact (regs e) :=
  .branch (positive e) (.seq (decrement e) (.seq (loop link) last))
    (.op (.copy (flag e 0) (flag e 0)))

private theorem nonempty (hl : Phase T i t true e l link lb) (hf : Phase T i t false e f last fb)
    (k : ℕ) (s : State) (x : Data (regs e)) (live : Live (counted s k) x)
    (pos : 0 < s.n) (counter : Fits w k) (fits : Fits w (peak T i t lb fb k s)) :
    ∃ z y, ExecWithin w (loop link) x z ((l + 3) * k + 2) ∧ ExecWithin w last z y f ∧
      (image T i t s (k + 1)).Writes s.address x.mem y.mem := by
  induction k generalizing s x with
  | zero =>
    obtain ⟨y, finish, rowAt, frame, _⟩ := hf (counted s 0) x w live fits
    have writes : (row T i t false (counted s 0)).Writes s.address x.mem y.mem := ⟨rowAt, frame⟩
    refine ⟨x, y, ?_, finish, ?_⟩
    · exact ExecWithin.loop_exit (fun h => Nat.not_lt_zero _ ((positive_iff live).mp h))
    · rw [image_one]
      exact writes.append (InputWords.writes_empty _ _)
  | succ k ih =>
    let v := counted s k
    let next := following T i t s k
    have go : (positive e).Holds x := (positive_iff live).mpr (Nat.zero_lt_succ _)
    have small : Fits w k := counter.of_le (Nat.le_succ k)
    obtain ⟨a, tick, am, av⟩ := decrement_exec s x live small
    obtain ⟨b, write, bytes, outside, bv⟩ := hl v a w av (fits.of_le (le_max_left ..))
    have nextLive : Live (counted next k) b := bv
    have nextPos : 0 < next.n := positive_next T pos
    obtain ⟨z, y, tail, done_, rows⟩ := ih next b nextLive nextPos small
      (fits.of_le (le_max_right ..))
    have head : (row T i t true v).Writes s.address x.mem b.mem :=
      ⟨bytes, fun j hj => (outside j hj).trans (congrFun am j)⟩
    refine ⟨z, y, (ExecWithin.loop_iter go (tick.seq write) tail).mono ?_, done_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [image_step T i t s k pos]
      exact head.append rows

/-- Largest of the actual visit capacities and the loop counter. -/
def capacity (T : BlockTables K D) (i t : Params) (s : State) : ℕ :=
  match s.remaining with
  | 0 => 0
  | k + 1 => max k (peak T i t (phaseBound T i t 0 true) (phaseBound T i t 0 false) k s)

/-- A single fixed machine writes exactly the public rows used in the physical execution.
Its register count is independent of the input depth and its clock is linear in that depth. -/
theorem writer_with_capacity (T : BlockTables K D) (i t : Params) :
    ∃ (e cost : ℕ) (p : Code .exact (regs e)),
      ∀ s (x : Data (regs e)) w, Live s x → 0 < s.n → Fits w (capacity T i t s) →
        ∃ y, ExecWithin w p x y (cost * s.remaining + 3) ∧
          y.mem = (image T i t s s.remaining).install s.address x.mem := by
  obtain ⟨e, l, f, link, last, hl, hf⟩ := common_with_capacity T i t
  refine ⟨e, l + f + 5, code link last, ?_⟩
  intro s x w live pos fits
  cases h : s.remaining with
  | zero =>
    have stop : ¬(positive e).Holds x := by simp [positive_iff live, h]
    refine ⟨x, (ExecWithin.branch_neg stop ExecWithin.copy_self).mono (by omega), ?_⟩
    exact (InputWords.writes_empty _ _).eq_install
  | succ k =>
    have go : (positive e).Holds x := (positive_iff live).mpr (h ▸ Nat.zero_lt_succ _)
    have root : counted s (k + 1) = s := by cases s; simp_all [counted]
    have budget : Fits w (max k (peak T i t (phaseBound T i t 0 true)
        (phaseBound T i t 0 false) k s)) := by simpa only [capacity, h] using fits
    have small := budget.of_le (le_max_left ..)
    obtain ⟨a, tick, mem, av⟩ := decrement_exec s x (root.symm ▸ live) small
    obtain ⟨z, y, run, finish, written⟩ := nonempty hl hf k s a av pos small
      (budget.of_le (le_max_right ..))
    refine ⟨y, (ExecWithin.branch_pos go (tick.seq (run.seq finish))).mono ?_, ?_⟩
    · simp only [Nat.mul_succ, Nat.add_mul]
      omega
    · exact written.eq_install.trans (congrArg ((image T i t s (k + 1)).install s.address) mem)

/-- Package the schedule capacity with its register count and clock. -/
theorem exists_writer (T : BlockTables K D) (i t : Params) :
    ∃ (e cost : ℕ) (p : Code .exact (regs e)) (bound : State → ℕ),
      ∀ s (x : Data (regs e)) w, Live s x → 0 < s.n → Fits w (bound s) →
        ∃ y, ExecWithin w p x y (cost * s.remaining + 3) ∧
          y.mem = (image T i t s s.remaining).install s.address x.mem := by
  obtain ⟨e, cost, p, run⟩ := writer_with_capacity T i t
  exact ⟨e, cost, p, capacity T i t, run⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Schedule
