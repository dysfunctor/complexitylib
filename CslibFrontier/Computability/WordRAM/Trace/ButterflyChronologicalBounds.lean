/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronological
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan

/-!
# Physical room for the native chronological sweep

The packet bound covers each selected terminal word and every incoming carry
word. At the first tick the only additional read is the fixed initial row.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological

open Layers Clock

/-- The entire occupied terminal word fits inside the outgoing packet buffer. -/
theorem terminal_room {h low r k w base m : ℕ} (v : Position h) (fixedAt pre ticks : ℕ) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    Fits m (base + 4 * P.slots) → ∀ o : Offset low, Fits m (L.current o.val + L.stride) := by
  intro L P hPacket o
  let count := SlotDirection.cells h low
  let first := (h + low) * (h + low) * 2 ^ low
  have slots : P.slots = (count + h) * L.stride := rfl
  have hf : first + o.val < count := by
    simp only [count, first, SlotDirection.cells, Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left o.isLt _
  have he : L.current o.val = base + (first + o.val) * L.stride := by
    simp only [L, Layout.current, physical, RelayScan.physical, Bool.toNat_false, Nat.zero_mul,
      Nat.add_zero, first, Nat.add_mul, Nat.add_assoc]
  have hs := Nat.mul_le_mul_right L.stride ((Nat.succ_le_of_lt hf).trans (Nat.le_add_right count h))
  apply hPacket.of_le
  calc
    L.current o.val + L.stride = base + (first + o.val + 1) * L.stride := by
      rw [he, Nat.add_mul _ 1, Nat.one_mul, Nat.add_assoc]
    _ ≤ base + P.slots := by rw [slots]; exact Nat.add_le_add_left hs _
    _ ≤ base + 4 * P.slots := by omega

/-- A noninitial lane's complete predecessor row fits inside its incoming carry buffer. -/
theorem carry_room {h low r k w base m : ℕ} (v : Position h) (fixedAt pre ticks : ℕ)
    (hLane : 0 < v.2.val) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    Fits m (base + 4 * P.slots) → Fits m (L.edge + L.stride) := by
  intro L P hPacket
  let count := SlotDirection.cells h low
  let j := Neighbors.carry v.2 hLane
  let side := decide (((finRotate _).symm v.1).val ≤ j.val)
  have slots : P.slots = (count + h) * L.stride := rfl
  have he : L.edge = P.incBase side + (count + j.val) * L.stride := by
    simp only [L, physical, hLane, dite_eq_left, P, side, j, count]
  have hb := Nat.mul_le_mul_right L.stride
    (Nat.add_le_add_left (Nat.succ_le_of_lt j.isLt) count)
  have hBig : P.incBase side + P.slots ≤ base + 4 * P.slots := by
    have hBase (b : Bool) : P.incBase b = base + (2 + b.toNat) * P.slots := rfl
    rw [hBase]
    cases side <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  apply hPacket.of_le
  calc
    L.edge + L.stride = P.incBase side + (count + (j.val + 1)) * L.stride := by
      rw [he, ← Nat.add_assoc count j.val 1, Nat.add_mul _ 1, Nat.one_mul, Nat.add_assoc]
    _ ≤ P.incBase side + P.slots := by rw [slots]; exact Nat.add_le_add_left hb _
    _ ≤ base + 4 * P.slots := hBig

/-- One packet bound and the fixed input extent supply the address and counter fits at
every chronological offset. -/
theorem address_bounds {h low r k w base m : ℕ} (v : Position h) (fixedAt pre ticks : ℕ) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    Fits m (2 ^ (h + low)) → Fits m (base + 4 * P.slots) → Fits m (fixedAt + (r + 2) * k) →
    Fits m (2 ^ low) ∧ ∀ o : Offset low,
      Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w) := by
  intro L P hTime hPacket hStart
  have hRow : (r + 2) * k ≤ tickWidth r k w := by rw [tickWidth]; omega
  have hStride : tickWidth r k w ≤ L.stride := by
    change tickWidth r k w ≤ tickWidth r k w + memoryWidth h low w
    omega
  have hEdge : Fits m (L.edge + (r + 2) * k) := by
    by_cases hLane : 0 < v.2.val
    · exact (carry_room (low := low) (r := r) (k := k) (w := w) (base := base) v fixedAt pre ticks
        hLane hPacket).of_le (Nat.add_le_add_left (hRow.trans hStride) _)
    · have he : L.edge = fixedAt := by simp only [L, physical, hLane, ↓reduceDIte]
      rw [he]
      exact hStart
  refine ⟨hTime.of_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)), ?_⟩
  intro o
  have hAbs : L.origin + o.val = (Batcher.row v.2 o).val := Nat.add_comm ..
  have hCur : Fits m (L.current o.val + tickWidth r k w) :=
    (terminal_room (r := r) (k := k) (w := w) (base := base) v fixedAt pre ticks hPacket o).of_le
      (Nat.add_le_add_left hStride _)
  refine ⟨hAbs ▸ hTime.of_le (Batcher.row v.2 o).isLt.le, ?_, hCur⟩
  rw [Layout.previous]
  split
  · exact hStart
  · split
    · exact hEdge
    · exact hCur.of_le (Nat.add_le_add (Nat.sub_le ..) hRow)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological
