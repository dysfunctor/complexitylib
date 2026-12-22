/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
import all CslibFrontier.Computability.WordRAM.Trace.PublicSlotTape
import all CslibFrontier.Computability.WordRAM.Trace.PublicStreamPipeline
import all CslibFrontier.Computability.WordRAM.Trace.SlotInstaller
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
import all CslibFrontier.Computability.WordRAM.Trace.StreamWriterBatch
import all CslibFrontier.Computability.WordRAM.Trace.StreamFinalRead

/-!
# Word bounds for the fixed auxiliary native writer
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Jobs Jobs.Writer EventOutput

private def fieldMax (f : Uniform.Record) : ℕ := max f.first (max f.second f.third)

private def operands : List ℕ := (List.ofFn fun dst : Fin 23 =>
  (writerInstructions dst).map (fun i => fieldMax (fields (some i)))).flatten

/-- All destination choices use one fixed finite bound for their assembly operands. -/
def writerOperandBound : ℕ := operands.sum

/-- The actual fixed writer instructions fit any word width that covers their operand bound. -/
theorem writer_fields_fit {w : ℕ} (dst : Fin 23) (hw : Fits w writerOperandBound)
    (pc : ℕ) : let f := fields (writerInstructions dst)[pc]?
      Fits w f.first ∧ Fits w f.second ∧ Fits w f.third := by
  dsimp only
  cases hi : (writerInstructions dst)[pc]? with
  | none => simp [fields, Fits]
  | some i =>
    let f := fields (some i)
    have hf : fieldMax f ≤ writerOperandBound := by
      apply List.le_sum_of_mem
      refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨dst, rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨i, List.mem_of_getElem? hi, rfl⟩
    have hmax := hw.of_le hf
    exact ⟨hmax.of_le (le_max_left _ _),
      hmax.of_le ((le_max_left _ _).trans (le_max_right _ _)),
      hmax.of_le ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem event_width_fit (w n : ℕ) (hn : 4096 ≤ n) (hwidth : Fits w n.sqrt) :
    Fits w (outputWidth w) := by
  have hw : 6 < w :=
    (Nat.pow_lt_pow_iff_right (by decide)).mp ((Nat.le_sqrt.mpr hn).trans_lt hwidth)
  have hp : 2 ^ (w - 2) * 2 ^ 2 = 2 ^ w := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hsmall : w - 2 < 2 ^ (w - 2) := Nat.lt_two_pow_self
  change ((w + 1) + w) + 1 + 3 < 2 ^ w
  omega

/-- Every initial register of the actual native writer fits the chosen word width. -/
theorem writer_initial_fit {r w n t : ℕ} (hn : 4096 ≤ n) (hwidth : Fits w n.sqrt)
    (h : WriterFits r w n t) : ∀ i, Fits w ((writerInitial r w n t).regs i) := by
  have hb := h.of_le (Nat.le_add_right (writerBase r w t) _)
  have hc : n / 8 ≤ (t + 2) * (n / 8) := Nat.le_mul_of_pos_left _ (by omega)
  have hchunk : Fits w (writerBase r w t + n / 8) := h.of_le
    (Nat.add_le_add_left (hc.trans ((Nat.le_add_right ..).trans (le_max_left ..))) _)
  have hreserve : Fits w (StreamPipeline.bitCount w n t) := h.of_le
    ((le_max_right ..).trans (Nat.le_add_left ..))
  have hout : Fits w (outputWidth w) := event_width_fit w n hn hwidth
  have hsource : Fits w (commandSource r w t 0) := hb.of_le (by
    unfold writerBase writerInput
    omega)
  have hin : Fits w (writerInput r w t) := hb.of_le (Nat.le_add_right ..)
  have ht : Fits w t := hb.of_le (by unfold writerBase; omega)
  have hsize := maxRecord_half n hn
  have hconst : Fits w 3 := hwidth.of_le (Nat.le_sqrt.mpr (by omega))
  have hzero : Fits w 0 := hconst.of_le (by decide)
  have hone : Fits w 1 := hconst.of_le (by decide)
  have htwo : Fits w 2 := hconst.of_le (by decide)
  have hcap : Fits w (n / 8) := hchunk.of_le (Nat.le_add_left ..)
  have hlength : Fits w (1 + headerWidth n + n.sqrt) := hcap.of_le (by omega)
  have hheader : Fits w (headerWidth n) := hcap.of_le (by omega)
  intro i
  simp only [StreamPipeline.initial, SlotInstaller.initial, initialTape,
    initialWriter, FinalRead.initial]
  fin_cases i <;> assumption

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
