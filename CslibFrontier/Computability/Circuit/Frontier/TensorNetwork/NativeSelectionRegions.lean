/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Separate the selected sources from every stage workspace

The shape grid is shared. The shrinking guesses and raw indices each advance by precisely
the length of the preceding stage, while the writable arena moves past the previous output.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep ForbiddenRows

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

theorem base_le_entry (n j base widths guesses cap : ℕ) :
    base ≤ (entryCursor n j base widths guesses cap).base := by
  simp only [entryCursor, NativeChildGraph.rawGraph, NativeNextLabels.frontier,
    NativeNextLabels.scratchBase, NativeNextLabels.labelBase]
  omega

/-- The total two tape lengths and the first stage addresses establish all later separations. -/
theorem PackedInputs.regions (xs : List (Stage T v)) (e : D ≃ Fin (Fintype.card D))
    (g raw shapes low : ℕ) (packed : PackedInputs xs)
    (head : ∀ s ss, xs = s :: ss →
      s.cursor.guesses = g ∧ s.raw = raw ∧ s.shapes = shapes ∧ low ≤ s.cursor.base)
    (guesses : g + (stageWords Stage.guesses xs).size ≤ low)
    (indices : raw + (stageWords (fun s => s.indices e) xs).size ≤ low)
    (grid : shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1) ≤ low) :
    ∀ s ∈ xs, s.Regions low := by
  induction xs generalizing g raw with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨sg, sr, sh, sb⟩ := head s ss rfl
    change g + (s.guessWords + (stageWords Stage.guesses ss).size) ≤ low at guesses
    change raw + (s.indexWords + (stageWords (fun u => u.indices e) ss).size) ≤ low at indices
    intro a ha
    rcases List.mem_cons.mp ha with eq | tail
    · subst a
      refine ⟨sb, ?_, sh ▸ grid, ?_⟩
      · change s.cursor.guesses + s.guessWords ≤ low
        omega
      · change s.raw + s.indexWords ≤ low
        omega
    · cases ss with
      | nil => simp at tail
      | cons u us =>
        obtain ⟨uc, ur, ush, more⟩ := packed
        apply ih (g + s.guessWords) (raw + s.indexWords) more _ (by omega) (by omega) a tail
        intro b bs eq
        cases eq
        rw [uc]
        refine ⟨?_, by omega, ush.trans sh, ?_⟩
        · change s.cursor.guesses + s.guessWords = g + s.guessWords
          rw [sg]
        · exact (sb.trans s.base_le_frontier).trans (base_le_entry ..)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
