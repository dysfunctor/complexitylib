/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixTape
public import CslibFrontier.Computability.WordRAM.Trace.NativeIndexGate

/-! # A native matrix step for the compressor tally -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs Cslib.Probability
open Cslib.WordRAM.RegisterTrace.BinaryChoice

variable {r w pc entry : ℕ} {program : List (Instruction .exact r)}

/-- Slots 0 and 1 hold the new index and its limit. Slot 2 is the coin.
Slots 3 and 4 hold one and zero. Slots 5 through 7 hold the old index, matrix
address and entry width. Slots 8 and 9 delimit the selected entry. -/
@[expose] def matrixStep (R : Fin 10 ↪ Fin r) (pc entry : ℕ) : List (Instruction .exact r) :=
  indexGate (R 0) (R 1) (R 2) (R 3) (R 4) pc (pc + 6) ++
    [.native (.op (.exactBin .mul (R 8) (R 1) (R 5))),
     .native (.op (.exactBin .add (R 8) (R 0) (R 8))),
     .native (.op (.exactBin .mul (R 8) (R 7) (R 8))),
     .native (.op (.exactBin .add (R 8) (R 6) (R 8))),
     .native (.op (.exactBin .add (R 9) (R 8) (R 7)))] ++
    bitMultiplicityGate (R 8) (R 9) (R 2) (R 3) (R 4) (pc + 11) entry

variable {s b d width : ℕ}

/-- Given a continuation of weight `a v` at each next index, execute exactly
the dot product of the selected row with these signed weights. -/
theorem matrixStep_weight {base : ℕ} (R : Fin 10 ↪ Fin r)
    (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ))
    (hrows : TableFits rows b width)
    (i : Fin s) (e : Fin b) (u : Fin d)
    (x : Data r) (fuel budget : ℕ) (f : Option (JobPath r) → ℤ) (a : Fin d → ℤ)
    (h : Cslib.Program.Contains program pc (matrixStep R pc entry))
    (hinit : x.regs (R 0) = 0) (hd : x.regs (R 1) = d)
    (hu : x.regs (R 3) = 1) (hz : x.regs (R 4) = 0) (hrow : x.regs (R 5) = u.val)
    (hbase : x.regs (R 6) = matrixAddress base d width b i.val e.val)
    (hbits : x.regs (R 7) = width)
    (hw : Fits w 1) (hdf : Fits w d) (hf : Fits w (base + (tableWords rows b width).length))
    (hread : ∀ k, ∀ hk : k < (tableWords rows b width).length,
      x.mem (base + k) = (tableWords rows b width)[k])
    (ht : budget + 5 * d + 6 * width + 9 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (hn : ∀ (v : Fin d) (y : Data r) (t : ℕ), budget ≤ t → y.mem = x.mem →
      y.regs (R 0) = v.val →
      (∀ j, j ≠ R 0 → j ≠ R 2 → j ≠ R 8 → j ≠ R 9 → y.regs j = x.regs j) →
      jobMass w program f t entry y = a v) :
    jobMass w program f fuel pc x =
      ∑ v, ((rows i).getD e.val 0 u v : ℤ) * a v := by
  unfold matrixStep at h
  have hi := h.append_left.append_left
  have ha := h.append_left.append_right
  change Cslib.Program.Contains program (pc + 6) _ at ha
  have hb := h.append_right
  change Cslib.Program.Contains program (pc + 11) _ at hb
  have ne {j k : Fin 10} (hjk : j ≠ k) : R j ≠ R k := fun he => hjk (R.injective he)
  refine indexGate_weight x d fuel (budget + 6 * width + 7) f
    (fun v => ((rows i).getD e.val 0 u v : ℤ) * a v) hi hu hz
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) hw (hd.symm ▸ hdf)
    (by omega) (by omega) hr ?_
  intro v y t htime hm hy hkeep
  obtain ⟨t, rfl, left⟩ := jobMass.split_fuel (budget := budget + 6 * width + 2) (cost := 5) htime
  rw [hinit, Nat.zero_add] at hy
  have fit : Fits w (base + entryOffset width i e u v + width) := by
    apply hf.of_le
    rw [Nat.add_assoc, length_tableWords]
    exact Nat.add_le_add_left (entryOffset_end_le width i e u v) _
  let pos := v.val + d * u.val
  -- Every intermediate address calculation fits below the selected entry's endpoint.
  have hoff := entryAddress_eq base width i e u v
  have hf₄ : Fits w (base + entryOffset width i e u v) := fit.of_le (Nat.le_add_right ..)
  have hf₃ : Fits w (width * pos) := hf₄.of_le (hoff.symm ▸ Nat.le_add_left ..)
  have hf₂ : Fits w pos := hf₃.of_le (Nat.le_mul_of_pos_left _ hrows.pos)
  have hf₁ : Fits w (d * u.val) := hf₂.of_le (Nat.le_add_left ..)
  have kept (k : Fin 10) (h0 : k ≠ 0 := by decide) (h2 : k ≠ 2 := by decide) :=
    hkeep (R k) (ne h0) (ne h2)
  change jobMass w program f (t + 5) (pc + 6) y = _
  erw [jobMass.exactBin f _ _ ha.head (by rw [kept 1, kept 5, hd, hrow]; rfl) hf₁,
    jobMass.exactBin f _ _ (ha.fetch 1) (by
      simp [R.injective.eq_iff, hy, pos, BinOp.evalExact]) hf₂,
    jobMass.exactBin f _ _ (ha.fetch 2) (by
      simp [R.injective.eq_iff, kept 7, hbits, BinOp.evalExact]) hf₃,
    jobMass.exactBin f _ _ (ha.fetch 3) (by
      simp [R.injective.eq_iff, kept 6, hbase, BinOp.evalExact, hoff, pos]) hf₄,
    jobMass.exactBin f _ _ (ha.fetch 4) (by
      simp [R.injective.eq_iff, kept 7, hbits, BinOp.evalExact]) fit]
  refine entry_weight rows i e u v (hrows.entry i e u v) _ t budget f (a v) hb ?_ ?_
    (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide)) hw fit ?_ ?_ ?_ left hr ?_
  · simpa [R.injective.eq_iff] using (kept 3).trans hu
  · simpa [R.injective.eq_iff] using (kept 4).trans hz
  · simp [R.injective.eq_iff]
  · simp [R.injective.eq_iff]
  · simpa [hm] using hread
  · intro z t' ht' hm' hrest
    refine hn v z t' ht' (hm'.trans hm) ?_ ?_
    · rw [hrest _ (ne (by decide)) (ne (by decide))]
      simp [R.injective.eq_iff, hy]
    · intro j h0 h2 h8 h9
      rw [hrest j h8 h2]
      simp [h8, h9, hkeep j h0 h2]

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
