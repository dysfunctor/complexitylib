/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkRoomGrowth
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitDimensionBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkRoomGrowth
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockOutput

/-!
# Common arithmetic bound for the complete shrinking schedule

Every nested call uses its final workspace frontier and at most a fixed multiple of the
original volume times the square of the common width bound.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity

open WordRAM Geometry ShrinkVertexStep ForbiddenRows

variable {K D : Type} [Fintype D] (T : BlockTables K D)

private theorem nodes_positive (suffix shapes depth n : ℕ) (c : Cursor) (raw : ℕ) (pos : 0 < n) :
    ∀ x ∈ publicLayouts T suffix shapes depth n c raw, 0 < x.n := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts]
  | succ k ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact pos
    · exact ih _ _ _ (Visit.Schedule.positive_next T pos) _ later

/-- One explicit public bound covers the whole nested arithmetic component at every visit. -/
theorem schedule_room_le [Field K] [DecidableEq D] (v : T.Valid) (suffix shapes depth n : ℕ)
    (c : Cursor) (raw : ℕ) (pos : 0 < n) :
    let V := n * 2 ^ T.inputLanes suffix depth
    let W := width T depth c.widthBound
    let j := T.degrees.headD T.port
    ∀ x ∈ publicLayouts T suffix shapes depth n c raw,
      room T.grid T.port x.suffix T.degrees.tail x.n j x.cursor ≤
        c.base + 2 * V * Visit.Address.unit T +
          (V * W ^ 2) * roomRate T.grid T.port T.degrees.tail j := by
  intro V W j x hx
  have xn := nodes_positive T suffix shapes depth n c raw pos x hx
  have upper := (arenaEnd_le_frontier T x).trans ((frontier_le_next T x).trans
    (Visit.Address.schedule_le T v suffix shapes depth n c raw pos x hx))
  have vol := (Visit.Address.layout_ranges T v suffix shapes depth n c raw x hx).1
  have bits : x.suffix ≤ laneBits T.port x.suffix T.degrees := by rw [laneBits_eq]; omega
  have scale := (Nat.mul_le_mul_left x.n (Nat.pow_le_pow_right Nat.two_pos bits)).trans vol
  have growth : 0 < T.fieldGrowth := by unfold BlockTables.fieldGrowth; positivity
  have capped := (Nat.le_mul_of_pos_left (x.cursor.widthBound + 1) growth).trans
    (widths_le T suffix shapes depth n c raw x hx)
  have mass : kernelMass x.n x.suffix x.cursor.widthBound ≤ V * W ^ 2 :=
    Nat.mul_le_mul scale (Nat.pow_le_pow_left capped 2)
  exact (room_le T.grid T.port x.suffix T.degrees.tail x.n j x.cursor xn).trans
    (Nat.add_le_add upper (Nat.mul_le_mul_right _ mass))

private theorem mulFits {a b u w : ℕ} (ha : Fits u a) (hb : Fits w b) : Fits (u + w) (a * b) := by
  change a * b < 2 ^ (u + w)
  rw [pow_add]
  exact (Nat.mul_le_mul_right b ha.le).trans_lt (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _))

/-- Explicit bit count for all per-level arithmetic at all visits. -/
theorem schedule_room_fits [Field K] [DecidableEq D] (v : T.Valid) (suffix shapes depth n : ℕ)
    (c : Cursor) (raw : ℕ) (pos : 0 < n) :
    let h := T.inputLanes suffix depth
    let j := T.degrees.headD T.port
    let Wbits := depth * (Nat.log 2 (T.fieldGrowth + 1) + 1) + (Nat.log 2 (c.widthBound + 1) + 1)
    let C := c.base + 2 * Visit.Address.unit T + roomRate T.grid T.port T.degrees.tail j
    ∀ x ∈ publicLayouts T suffix shapes depth n c raw,
      Fits ((Nat.log 2 n + 1 + h) + (Wbits + Wbits) + (Nat.log 2 C + 1))
        (room T.grid T.port x.suffix T.degrees.tail x.n j x.cursor) := by
  intro h j Wbits C x hx
  let V := n * 2 ^ h
  let W := width T depth c.widthBound
  let M := V * W ^ 2
  have wpos : 0 < W := by dsimp only [W, width]; positivity
  have vp : 0 < V := Nat.mul_pos pos (Nat.two_pow_pos _)
  have vm : V ≤ M := Nat.le_mul_of_pos_right _ (pow_pos wpos _)
  have b := Nat.le_mul_of_pos_left c.base (vp.trans_le vm)
  have addr := Nat.mul_le_mul_right (2 * Visit.Address.unit T) vm
  have cover : c.base + 2 * V * Visit.Address.unit T + M * roomRate T.grid T.port T.degrees.tail j
      ≤ M * C := by
    dsimp only [C]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm 2 V, Nat.mul_assoc V]
    omega
  have vfits : Fits (Nat.log 2 n + 1 + h) V := by
    change n * 2 ^ h < 2 ^ (Nat.log 2 n + 1 + h)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
      (Nat.two_pow_pos _)
  have wfits : Fits Wbits W := width_fits T depth c.widthBound
  have sqfits : Fits (Wbits + Wbits) (W ^ 2) := by simpa only [sq] using mulFits wfits wfits
  have cfits : Fits (Nat.log 2 C + 1) C := Nat.lt_pow_succ_log_self Nat.one_lt_two C
  exact (mulFits (mulFits vfits sqfits) cfits).of_le
    ((schedule_room_le T v suffix shapes depth n c raw pos x hx).trans cover)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity
