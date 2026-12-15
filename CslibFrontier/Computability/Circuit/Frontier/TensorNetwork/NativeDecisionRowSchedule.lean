/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRowPhase
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Native generation of every public decision row

The countdown starts from fourteen public words and emits the exact rows that the decision
loop loads. All register and instruction counts are fixed independently of the depth.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock Visit.Control

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- Fourteen public visit words and the two countdown constants. -/
def writerRegs (extra : ℕ) (s : Visit.State) : Fin (regs extra) → ℕ :=
  Fin.append (Fin.append (Visit.inputs s) (fun _ : Fin extra => 0)) ![0, 1]

theorem writer_live (e : ℕ) (s : Visit.State) (mem : ℕ → ℕ) :
    Live s (⟨writerRegs e s, mem⟩ : Data _) := by
  constructor
  · intro j
    change Fin.append _ _ ((j.castAdd e).castAdd 2) = _
    simp only [Fin.append_left]
  · exact Fin.append_right ..
  · exact Fin.append_right ..

/-- Public rows in the order of the deciding loop. -/
def decisionRows (i t : Params) (r shapes : ℕ) : (depth n : ℕ) → Cursor → ℕ → InputWords
  | 0, _, _, _ => .empty
  | k + 1, n, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    (InputWords.mk _ (rowState T i t f (nextSuffix T r k) (fun _ => 0)).regs).append
      (decisionRows i t r shapes k (T.nextBases n) (f.nextCursor T (T.nextBases n))
        (raw + f.indexWords T))

theorem decisionRows_size (i t : Params) (r shapes depth n : ℕ) (c : Cursor) (raw : ℕ) :
    (decisionRows T i t r shapes depth n c raw).size = rowSize T i t * depth := by
  induction depth generalizing n c raw with
  | zero => rfl
  | succ k ih =>
    change rowSize T i t + (decisionRows T i t r shapes k _ _ _).size = _
    rw [ih, Nat.mul_succ, Nat.add_comm]

/-- Room for the machine's arithmetic and table accesses, regardless of the contents of memory. -/
def TableLimits (i t : Params) (w low r shapes : ℕ) :
    (depth n base : ℕ) → Cursor → ℕ → Prop
  | 0, _, _, _, _ => True
  | k + 1, n, base, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    RowLimits T i t w low base f ∧ (∀ next, nextSuffix T r k = some next → LinkRoom T w f next) ∧
      TableLimits i t w low r shapes k (T.nextBases n) (base + rowSize T i t)
        (f.nextCursor T (T.nextBases n)) (raw + f.indexWords T)

theorem schedule_from_rows {i t : Params} {w low r shapes depth n base raw : ℕ} {c : Cursor}
    {mem : ℕ → ℕ} (limits : TableLimits T i t w low r shapes depth n base c raw)
    (rows : (decisionRows T i t r shapes depth n c raw).At base mem) :
    Schedule T i t w low r shapes mem depth n base c raw := by
  induction depth generalizing n base c raw with
  | zero => trivial
  | succ k ih =>
    obtain ⟨bounds, links, later⟩ := limits
    obtain ⟨head, tail⟩ := InputWords.append_at rows
    exact ⟨⟨bounds, head⟩, links, ih later tail⟩

def rowPeak (i t : Params) : ℕ → Visit.State → ℕ
  | 0, s => rowBound T i t false (counted s 0)
  | k + 1, s => max (rowBound T i t true (counted s k))
      (rowPeak i t k (advanceRow T i t (counted s k)))

def writerCapacity (i t : Params) (s : Visit.State) :=
  match s.remaining with
  | 0 => 0
  | k + 1 => max k (rowPeak T i t k s)

private theorem nonempty {i t : Params} {e w : ℕ} {ticks : Bool → ℕ}
    {p : Bool → Code .exact (regs e)}
    (phase : ∀ link s x w, Live s x → Fits w (rowBound T i t link s) →
      ∃ y, ExecWithin w (p link) x y (ticks link) ∧
        (phaseRow T i t link s).Writes s.address x.mem y.mem ∧ Live (phaseNext T i t link s) y)
    (k : ℕ) (s : Visit.State) (x : Data (regs e)) (live : Live (counted s k) x)
    (counter : Fits w k) (cap : Fits w (rowPeak T i t k s)) :
    ∃ z y, ExecWithin w (Visit.Schedule.loop (p true)) x z ((ticks true + 3) * k + 2) ∧
      ExecWithin w (p false) z y (ticks false) ∧
      (decisionRows T i t s.suffix s.shapes (k + 1) s.n s.cursor s.raw).Writes s.address
        x.mem y.mem := by
  induction k generalizing s x with
  | zero =>
    obtain ⟨y, finish, written, _⟩ := phase false (counted s 0) x w live cap
    refine ⟨x, y, ExecWithin.loop_exit (fun h => Nat.not_lt_zero _ ((positive_iff live).mp h)),
      finish, written.append (InputWords.writes_empty _ _)⟩
  | succ k ih =>
    let v := counted s k
    let next := advanceRow T i t v
    have go : (positive e).Holds x := (positive_iff live).mpr (Nat.zero_lt_succ _)
    have smaller : Fits w k := counter.of_le (Nat.le_succ k)
    obtain ⟨a, tick, am, av⟩ := decrement_exec s x live smaller
    obtain ⟨b, run, written, bv⟩ := phase true v a w av (cap.of_le (le_max_left ..))
    have nextLive : Live (counted next k) b := bv
    obtain ⟨z, y, tail, finish, rest⟩ := ih next b nextLive smaller (cap.of_le (le_max_right ..))
    have head : (phaseRow T i t true v).Writes s.address x.mem b.mem :=
      ⟨written.contents, fun j hj => (written.outside j hj).trans (congrFun am j)⟩
    refine ⟨z, y, (ExecWithin.loop_iter go (tick.seq run) tail).mono ?_, finish, head.append rest⟩
    rw [Nat.mul_succ]
    omega

/-- A single machine installs the full physical decision schedule from the compact public state. -/
theorem rows_program (i t : Params) :
    ∃ (e cost : ℕ) (p : Code .exact (regs e)), ∀ s (x : Data (regs e)) w, Live s x →
      Fits w (writerCapacity T i t s) →
      ∃ y, ExecWithin w p x y (cost * s.remaining + 3) ∧
        (decisionRows T i t s.suffix s.shapes s.remaining s.n s.cursor s.raw).Writes s.address
          x.mem y.mem := by
  obtain ⟨e, ticks, p, both⟩ := phase_programs T i t
  refine ⟨e, ticks true + ticks false + 5, Visit.Schedule.code (p true) (p false), ?_⟩
  intro s x w live cap
  cases h : s.remaining with
  | zero =>
    have stop : ¬(positive e).Holds x := by simp [positive_iff live, h]
    exact ⟨x, (ExecWithin.branch_neg stop ExecWithin.copy_self).mono (by omega),
      InputWords.writes_empty _ _⟩
  | succ k =>
    have go : (positive e).Holds x := (positive_iff live).mpr (h ▸ Nat.zero_lt_succ _)
    have root : counted s (k + 1) = s := by cases s; simp_all [counted]
    have budget : Fits w (max k (rowPeak T i t k s)) := by simpa only [writerCapacity, h] using cap
    obtain ⟨a, tick, mem, av⟩ := decrement_exec s x (root.symm ▸ live)
      (budget.of_le (le_max_left ..))
    obtain ⟨z, y, tail, finish, image⟩ := nonempty T both k s a av
      (budget.of_le (le_max_left ..)) (budget.of_le (le_max_right ..))
    refine ⟨y, (ExecWithin.branch_pos go (tick.seq (tail.seq finish))).mono ?_, mem ▸ image⟩
    simp only [Nat.mul_succ, Nat.add_mul]
    omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
