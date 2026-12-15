/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryLocate
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBounds
import all CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryLocate
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native sorted-memory replay of a physical bucket

A fixed native loop checks the entire sorted-memory suffix, including the
first read at a bucket boundary. Its single verdict is the local memory
predicate of the weighted physical clock.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryBucket

open Layers Clock SortedMemoryGeometry Chronological.Prepare

private def step : Code .exact 89 :=
  .seq (pairCode SortedMemoryLocate.code
    (.op (.copy SortedMemoryRead.verdict SortedMemoryRead.verdict))) <|
    .seq (SortedMemoryRead.load SortedMemoryLocate.output)
      (SortedMemoryRead.code.rename (Fin.natAdd 31))

private abbrev stepVerdict : Fin 89 := Fin.natAdd 31 SortedMemoryRead.verdict

private def stepInitial (L : Chronological.Layout) (h low r k w o : ℕ) (mem : ℕ → ℕ) :
    Data 89 :=
  BucketLaunch.pair (SortedMemoryLocate.initial L o (skip h low r k w) w mem)
    (SortedMemoryRead.initial 0 0 (w + 1) w false mem)

private theorem stepInitial_set_offset (L : Chronological.Layout) (h low r k w old o : ℕ)
    (mem : ℕ → ℕ) :
    (stepInitial L h low r k w old mem).set 0 o = stepInitial L h low r k w o mem := by
  have hh : (Chronological.initial L old mem).set 0 o = Chronological.initial L o mem := by
    apply Data.ext
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Data.set_regs_self]
        rfl
      · rw [Data.set_regs, Function.update_of_ne (Fin.succ_ne_zero i)]
        rfl
    · rfl
  change (stepInitial L h low r k w old mem).set
    (Fin.castAdd 58 (Fin.castAdd 18 (0 : Fin 13))) o = _
  simp only [stepInitial, SortedMemoryLocate.initial, BucketLaunch.pair_set_left, hh]

private theorem address_room {h low r k w base m : ℕ} (v : Position h) (o : Offset low) :
    let L := layout v low r k w base
    let P := RelayScan.physical v.1 low L.stride base
    Fits m (2 ^ (h + low)) → Fits m (base + 4 * P.slots) →
    (L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) ∧
      Fits m (L.origin + o.val) ∧
      Fits m (L.current o.val + skip h low r k w + Memory.fields (w + 1) w) ∧
      Fits m (L.previous o.val + skip h low r k w + Memory.fields (w + 1) w) := by
  intro L P hTime hPacket
  have hAbs : L.origin + o.val = (Batcher.row v.2 o).val := Nat.add_comm ..
  have hWidth : skip h low r k w + Memory.fields (w + 1) w = L.stride :=
    Nat.add_assoc ..
  have hCurrent : Fits m (L.current o.val + L.stride) :=
    Chronological.terminal_room (r := r) (k := k) (w := w) (base := base) v 0 0 0 hPacket o
  have hPrevious : Fits m (L.previous o.val + L.stride) := by
    rw [Chronological.Layout.previous]
    split
    · exact hCurrent.of_le (by
        change L.terminal + L.stride ≤ L.current o.val + L.stride
        rw [Chronological.Layout.current]
        omega)
    · rename_i hNZ
      split
      · rename_i ho
        have hLane : 0 < v.2.val := by
          by_contra! hl
          apply hNZ
          change 2 ^ low * v.2.val + o.val = 0
          rw [Nat.eq_zero_of_le_zero hl, ho, Nat.mul_zero, Nat.add_zero]
        exact Chronological.carry_room (low := low) (r := r) (k := k) (w := w) (base := base)
          v 0 0 0 hLane hPacket
      · exact hCurrent.of_le (Nat.add_le_add_right (Nat.sub_le ..) _)
  refine ⟨⟨Nat.zero_le _, hAbs ▸ (Batcher.row v.2 o).isLt⟩,
    hAbs ▸ hTime.of_le (Batcher.row v.2 o).isLt.le, ?_, ?_⟩
  · rw [Nat.add_assoc (L.current o.val), hWidth]
    exact hCurrent
  · rw [Nat.add_assoc (L.previous o.val), hWidth]
    exact hPrevious

private theorem step_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (mem : ℕ → ℕ) (out inc : Bool → Port h low r k w → Bool) :
    let L := layout v low r k w base
    let P := RelayScan.physical v.1 low L.stride base
    Fits m (2 ^ (h + low)) → Fits m (base + 4 * P.slots) → w + 1 ≤ m →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    ∃ y, ExecWithin m step (stepInitial L h low r k w o.val mem) y (22 * (w + 1) + 33 * w + 75) ∧
      y.mem = mem ∧ y.regs stepVerdict ≤ 1 ∧ (y.regs stepVerdict = 1 ↔
        Memory.check (w + 1) w (payload v out o) (SortedMemoryGeometry.previous v out inc o)) := by
  intro L P hTime hPacket hw ho hi
  obtain ⟨hActive, hAbs, hCur, hPrev⟩ :=
    address_room (r := r) (k := k) (w := w) (base := base) v o hTime hPacket
  have hOne := hTime.of_le (Nat.two_pow_pos _)
  let s := skip h low r k w
  let T := SortedMemoryRead.initial 0 0 (w + 1) w false mem
  obtain ⟨a, ha, ham, hArgs⟩ := SortedMemoryLocate.exec (skip := s) (w := w) L mem hActive
    hAbs hOne hCur hPrev
  have hPresent : decide (0 < L.origin ∨ 0 < o.val) = present v o := by
    have h : (0 < L.origin) = (0 < v.2.val) := by
      apply propext
      constructor
      · intro hn
        by_contra! hl
        change 0 < 2 ^ low * v.2.val at hn
        rw [Nat.eq_zero_of_le_zero hl, Nat.mul_zero] at hn
        omega
      · exact Nat.mul_pos (Nat.two_pow_pos low)
    simp only [h, present]
  have runA : ExecWithin m (pairCode SortedMemoryLocate.code
      (.op (.copy SortedMemoryRead.verdict SortedMemoryRead.verdict)))
      (stepInitial L h low r k w o.val mem) (BucketLaunch.pair a T) 28 :=
    pair_exec ha (ExecWithin.copy_self (d := SortedMemoryRead.verdict))
      (SortedMemoryRead.initial_mem _ _ _ _ _ _).symm ham rfl
  have hInput (i : Fin 7) : a.regs (SortedMemoryLocate.output i) =
      SortedMemoryRead.pointerValue (L.current o.val + s) (L.previous o.val + s)
        (w + 1) w (present v o) i := by
    rw [← hPresent]
    exact hArgs i
  obtain ⟨b, hb, hbm, hReady⟩ :=
    SortedMemoryRead.load_exec SortedMemoryLocate.output a (present v o) hInput
  have runB : ExecWithin m (SortedMemoryRead.load SortedMemoryLocate.output)
      (BucketLaunch.pair a T) b 8 := by simpa only [ham, T] using hb
  obtain ⟨hImg, hBefore⟩ := images (base := base) v mem out inc ho hi o
  obtain ⟨c, hc, hcm, hcb, hcv⟩ := SortedMemoryRead.exec
    (payload v out o) (previousRead v out inc o) (present v o) mem hCur hPrev
      (by omega) hw (by omega) hOne hImg hBefore
  let f : Fin 58 → Fin 89 := Fin.natAdd 31
  have inj : f.Injective := Fin.natAdd_injective _ _
  let y := c.extend f b
  have runC : ExecWithin m SortedMemoryRead.code (b.comap f) c (22 * (w + 1) + 33 * w + 39) := by
    change ExecWithin m SortedMemoryRead.code (b.comap (Fin.natAdd 31)) c _
    rw [hReady, ham]
    exact hc
  have hRead : y.regs stepVerdict = c.regs SortedMemoryRead.verdict :=
    Data.extend_regs_of_eq inj c b _ _ rfl
  refine ⟨y, (runA.seq (runB.seq (runC.rename inj))).mono (by omega), hcm, hRead ▸ hcb, ?_⟩
  rw [hRead, previous_eq]
  exact hcv

/-- Fixed native sorted-memory loop with a reusable payload reader. -/
def code : Code .exact 182 := Chronological.OffsetSweep.code step (0 : Fin 89) stepVerdict

/-- The physical row geometry and one reusable scratch bank for the sorted pass. -/
def initial (L : Chronological.Layout) (h low r k w : ℕ) (mem : ℕ → ℕ) (scratch : Data 89) :
    Data 182 :=
  Chronological.OffsetSweep.initial (2 ^ low) (stepInitial L h low r k w 0 mem) scratch

/-- The sorted-memory template preserves the physical input memory. -/
@[simp] theorem initial_mem (L : Chronological.Layout) (h low r k w : ℕ) (mem : ℕ → ℕ)
    (scratch : Data 89) : (initial L h low r k w mem scratch).mem = mem := by
  change (stepInitial L h low r k w 0 mem).mem = mem
  rfl

/-- Final verdict of the sorted-memory bucket. -/
abbrev verdict : Fin 182 := Chronological.OffsetSweep.verdict 89

/-- The native pass checks `Memory.bucket` on the actual selected terminal and carry ports. -/
theorem exec {h low r k w base m : ℕ} (v : Position h) (mem : ℕ → ℕ) (scratch : Data 89)
    (out inc : Bool → Port h low r k w → Bool) :
    let L := layout v low r k w base
    let P := RelayScan.physical v.1 low L.stride base
    Fits m (2 ^ (h + low)) → Fits m (base + 4 * P.slots) → w + 1 ≤ m →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    ∃ y, ExecWithin m code (initial L h low r k w mem scratch) y
        (2 ^ low * (22 * (w + 1) + 33 * w + 170) + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        Memory.bucket (h + low) (w + 1) w (terminal v out) (edge v inc)) := by
  intro L P hTime hPacket hw ho hi
  let good (o : Offset low) :=
    Memory.check (w + 1) w (payload v out o) (SortedMemoryGeometry.previous v out inc o)
  let accept (i : ℕ) : Prop := ∀ h : i < 2 ^ low, good ⟨i, h⟩
  let template := stepInitial L h low r k w 0 mem
  have hMem : template.mem = mem := rfl
  have hN : Fits m (2 ^ low) :=
    hTime.of_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hStep (i : ℕ) (hi' : i < 2 ^ low) : ∃ b,
      ExecWithin m step (template.set 0 i) b (22 * (w + 1) + 33 * w + 75) ∧
      b.mem = template.mem ∧ b.regs stepVerdict ≤ 1 ∧ (b.regs stepVerdict = 1 ↔ accept i) := by
    let o : Offset low := ⟨i, hi'⟩
    obtain ⟨b, hb, hbm, hbb, hbv⟩ := step_exec (base := base) v o mem out inc hTime hPacket hw ho hi
    refine ⟨b, ?_, hbm.trans hMem.symm, hbb, hbv.trans ?_⟩
    · dsimp only [template]
      rw [stepInitial_set_offset]
      exact hb
    · exact ⟨fun h _ => h, fun h => h hi'⟩
  obtain ⟨y, hy, hm, hbit, hv⟩ := Chronological.OffsetSweep.exec step (0 : Fin 89)
    stepVerdict accept template scratch hN (hTime.of_le (Nat.two_pow_pos _)) hStep
  refine ⟨y, hy, hm.trans hMem, hbit, hv.trans ?_⟩
  change (∀ i < 2 ^ low, accept i) ↔ ∀ o, good o
  exact ⟨fun h o => h o.val o.isLt o.isLt, fun h i _ hi' => h ⟨i, hi'⟩⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryBucket
