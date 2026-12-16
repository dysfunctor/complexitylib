/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationProgram

/-!
# Linear runtime of the native outer program

The actual sequence of term transitions determines its suffix and base sizes at every
depth. The position divisor covers the register reload and loop overhead as well as the
shrinking, refresh and relabeling code.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Valid block tables contain a first shrinking degree. -/
theorem degrees_cons (v : T.Valid) :
    T.degrees = T.degrees.headD T.port :: T.degrees.tail := by
  simp [List.head?_eq_some_head v.degrees_ne_nil]

/-- A stage has exactly the public number of bases after the refresh. -/
theorem Stage.nextBases (s : Stage T v) : T.nextBases s.n = s.nodes * 2 ^ T.port :=
  congrArg (fun ds => beforeRefresh ds s.n * 2 ^ T.port) (degrees_cons v)

/-- The first shrinking degree and the remaining schedule account for all input lanes. -/
theorem Stage.inputBits (r : ℕ) (v : T.Valid) :
    shrinkBits (T.degrees.headD T.port) (laneBits T.port r T.degrees.tail) =
      laneBits T.port r T.degrees :=
  congrArg (laneBits T.port r) (degrees_cons v).symm

/-- Free lane bits needed by the last selected refresh. -/
def finalSuffix (s : Stage T v) : List (Stage T v) → ℕ
  | [] => s.suffix
  | u :: us => finalSuffix u us

theorem stageTime_eq (i t : Params) (s : Stage T v) (ss : List (Stage T v))
    (links : Adjacent (s :: ss)) :
    s.suffix = T.inputLanes (finalSuffix s ss) ss.length ∧
      stageTime i t (s :: ss) =
        iterationTime T i t (finalSuffix s ss) (ss.length + 1) s.n := by
  induction ss generalizing s with
  | nil =>
    exact ⟨rfl, by simp [stageTime, iterationTime, Stage.cost, finalSuffix, BlockTables.inputLanes]⟩
  | cons u us ih =>
    obtain ⟨link, next⟩ := links
    obtain ⟨suffix, time⟩ := ih u next
    have eq := link.lanes.symm.trans (Stage.inputBits u.suffix v)
    have bases := s.nextBases.trans link.nodes.symm
    have tail : s.suffix = T.inputLanes (finalSuffix s (u :: us)) (u :: us).length := by
      rw [eq, suffix]
      rfl
    refine ⟨tail, ?_⟩
    change (s.cost i t + nextGraphTime u.n _) + stageTime i t (u :: us) = _
    rw [time]
    conv_rhs => rw [iterationTime]
    simp only [finalSuffix, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, bases, Stage.cost]
    rw [tail]
    rfl

private theorem position_depth (T : BlockTables K D) (v : T.Valid) (suffix depth n : ℕ)
    (hn : 0 < n) : depth + 1 ≤ n * 2 ^ T.inputLanes suffix depth := by
  induction depth generalizing n with
  | zero => exact Nat.mul_pos hn (Nat.two_pow_pos _)
  | succ k ih =>
    let r := T.inputLanes suffix k
    let q := T.nextBases n * 2 ^ r
    have eq : n * 2 ^ T.inputLanes suffix (k + 1) = q * divisor T.degrees :=
      T.positions_eq n r
    have pos : 0 < q * divisor T.degrees := eq ▸ Nat.mul_pos hn (Nat.two_pow_pos _)
    have hq : 0 < q := Nat.pos_of_mul_pos_right pos
    have nb : 0 < T.nextBases n := Nat.pos_of_mul_pos_right hq
    have tail := ih (T.nextBases n) nb
    change k + 1 ≤ q at tail
    rw [eq]
    exact (Nat.add_le_add tail hq).trans (by
      rw [← Nat.mul_two]
      exact Nat.mul_le_mul_left q v.positions.le)

/-- Real starting positions, including all lane bits reserved for the selected schedule. -/
def positions (s : Stage T v) := s.n * 2 ^ laneBits T.port s.suffix T.degrees

/-- The compiled loop, including its fixed register loads, is linear in the initial positions. -/
theorem driverTime_le (i t : Params) (s : Stage T v) (ss : List (Stage T v))
    (links : Adjacent (s :: ss)) (hn : 0 < s.n) :
    stageTime i t (s :: ss) + (2 * rowSize i t T + 5) * (s :: ss).length + 2 ≤
      positions s * (iterationUnit T i t + (2 * rowSize i t T + 5) + 2) := by
  obtain ⟨suffix, time⟩ := stageTime_eq i t s ss links
  let depth := ss.length + 1
  let r := finalSuffix s ss
  have size : s.n * 2 ^ T.inputLanes r depth = positions s := by
    unfold positions
    rw [suffix]
    rfl
  have main := iterationTime_le T i t r depth s.n hn v.positions.le
  have div := position_depth T v r depth s.n hn
  rw [size] at main div
  have loop : (2 * rowSize i t T + 5) * depth ≤ positions s * (2 * rowSize i t T + 5) := by
    rw [Nat.mul_comm (2 * rowSize i t T + 5)]
    exact Nat.mul_le_mul_right _ (by omega)
  have exitCost : 2 ≤ positions s * 2 := by omega
  rw [time, Nat.mul_add (positions s) _ 2, Nat.mul_add (positions s) (iterationUnit T i t)]
  exact Nat.add_le_add (Nat.add_le_add main loop) exitCost

/-- A single native program executes every nonempty compatible selection of the fixed tables
within a constant times the starting position count, retaining the selected outputs. -/
theorem exists_linear_program (T : BlockTables K D) (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (rowSize i t T + 3)),
      ∀ (w low base : ℕ) (s : Stage T v) (ss : List (Stage T v)) (mem : ℕ → ℕ),
        let xs := s :: ss
        0 < s.n → RowsAt i t mem base xs → base + rowSize i t T * xs.length ≤ low →
        Fits w low → (∀ a, Fits w (mem a)) → (∀ b ∈ xs, b.Prepared i t e w low mem) →
        Adjacent xs → Begins mem xs →
        ∃ y, ExecWithin w program (Loop.initial base xs.length mem) y
          (positions s * (iterationUnit T i t + (2 * rowSize i t T + 5) + 2)) ∧
          Images e xs mem y.mem := by
  obtain ⟨i, t, p, run⟩ := exists_iteration T v e
  refine ⟨i, t, p, ?_⟩
  intro w low base s ss mem xs hn rows range fit bounded prepared adj first
  obtain ⟨y, exec, images⟩ := run w low base xs mem rows range fit bounded prepared adj first
  exact ⟨y, exec.mono (driverTime_le i t s ss adj hn), images⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
