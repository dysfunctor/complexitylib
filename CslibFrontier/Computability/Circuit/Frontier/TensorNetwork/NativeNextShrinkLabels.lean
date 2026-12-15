/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoutedIncidences
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoutedBase
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import CslibFrontier.Computability.WordRAM.Call

/-!
# Initialize the actual next shrinking graph's colors and tag offsets

The previously extracted directed graph remains in place. A fresh incidence
array serves the greedy color sweep. The color and offset sweeps reuse one
scratch row and leave the four owner lookup arrays for the next shrinking step.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels

open WordRAM PlacementTable

/-- Static graph input arrays all end before the new label workspace. -/
structure Below (T : Arrays) (n j base : ℕ) : Prop where
  targets : T.targets + n * 2 ^ j ≤ base
  inverse : T.inverse + n * 2 ^ j ≤ base
  shifts : T.shifts + n * 2 ^ j ≤ base

/-- The base of the dense color table, immediately after all incidence words. -/
@[expose] def labelBase (n j base : ℕ) : ℕ := base + 2 * (n * 2 ^ j)

/-- The input graph is unchanged and the two label arrays have fresh dense storage. -/
@[expose] def output (T : Arrays) (n j base : ℕ) : Arrays :=
  { T with colors := labelBase n j base, offsets := labelBase n j base + n }

/-- The greedy passes share scratch after both persistent arrays. -/
@[expose] def scratchBase (n j base : ℕ) : ℕ := labelBase n j base + n + n

/-- First unused address after the complete initialization workspace. -/
@[expose] def frontier (n j base : ℕ) : ℕ := scratchBase n j base + length (2 ^ j)

/-- The three arrays of the greedy incidence-color pass. -/
@[expose] def coloring (n j base : ℕ) : NativeBaseColors.Arrays :=
  ⟨base, labelBase n j base, scratchBase n j base⟩

private theorem degreeRoom (j : ℕ) : 2 * 2 ^ j + 1 ≤ length (2 ^ j) := by
  let d := 2 ^ j
  have pos : 0 < d := Nat.two_pow_pos _
  have factors : 2 ≤ (d + 1) + (d + 1) * (d + 1) := by omega
  have enough := Nat.mul_le_mul_left (2 * d) factors
  rw [Nat.mul_two] at enough
  change 2 * d + 1 ≤ (d + d) * ((d + 1) + (d + 1) * (d + 1))
  rw [← Nat.two_mul d]
  omega

private theorem colorsSpace {n j base w : ℕ} (room : Fits w (frontier n j base)) :
    NativeBaseColors.Space (coloring n j base) n
      (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))) w := by
  rw [NativeIncidences.degree_eq]
  constructor
  · change base + n * (2 * 2 ^ j) ≤ base + 2 * (n * 2 ^ j)
    exact le_of_eq (by ac_rfl)
  · change labelBase n j base + n ≤ labelBase n j base + n + n
    exact Nat.le_add_right ..
  · exact room.of_le (Nat.add_le_add_left ((Nat.le_succ _).trans (degreeRoom j)) _)

private abbrev incidentBank : Fin 10 → Fin 50 := Fin.castAdd 40
private abbrev colorBank : Fin 17 → Fin 50 := Fin.natAdd 10 ∘ Fin.castAdd 23
private abbrev offsetBank : Fin 23 → Fin 50 := Fin.natAdd 10 ∘ Fin.natAdd 17

/-- At a fixed shrinking degree, one program performs all three physical passes. -/
def code (j : ℕ) : Code .exact 50 := .seq
  (NativeIncidences.code.rename (Fin.castAdd 40))
  (.seq ((NativeBaseColors.code (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j)))).rename
      (Fin.natAdd 10 ∘ Fin.castAdd 23))
    ((NativeOffsets.code j).rename (Fin.natAdd 10 ∘ Fin.natAdd 17)))

/-- The three disjoint register banks have just their public array addresses and dimensions. -/
@[expose] def initial (T : Arrays) (n j base : ℕ) (mem : ℕ → ℕ) : Data 50 :=
  let i := NativeIncidences.initial T n (2 ^ j) base mem
  let c := NativeBaseColors.initial (coloring n j base) n
    (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))) mem
  let o := NativeOffsets.initial (output T n j base) n j (scratchBase n j base) mem
  ⟨Fin.append i.regs (Fin.append c.regs o.regs), mem⟩

/-- Replacing memory after the preceding graph pass preserves all public label arguments. -/
theorem initial_with_memory (T : Arrays) (n j base : ℕ) (old mem : ℕ → ℕ) :
    initial T n j base mem = ⟨(initial T n j base old).regs, mem⟩ := by
  simp only [initial, NativeIncidences.initial, NativeBaseColors.initial, NativeOffsets.initial]

/-- The exact pass budgets give a linear-in-vertices bound at each fixed degree. -/
@[expose] def time (n j : ℕ) : ℕ :=
  let d := Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))
  13 * (n * 2 ^ j) + 2 + (n * (8 * d + (6 * d + 4) * (d + 1) + 12) + 2) +
    (n * (NativeOffsets.visitTime j + 2) + 2)

/-- Run the initializer on the actual routed graph and produce the owner tables
for the given next shrinking step. All earlier graph, route and tensor cells are framed. -/
theorem exec {n j r out w base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    (T : Arrays) (mem : ℕ → ℕ) (graph : Graph A T mem) (before : Below T n j base)
    (room : Fits w (frontier n j base)) (lanes : Fits w (2 ^ shrinkBits j r))
    (tags : Fits w (2 ^ tagBits (2 ^ j))) :
    let tables := output T n j base
    ∃ y, ExecWithin w (code j) (initial T n j base mem) y (time n j) ∧
      tables.toTables.Allocated n (2 ^ j) (frontier n j base) ∧
      tables.toTables.Holds step y.mem ∧ Graph A tables y.mem ∧
      ∀ a < base, y.mem a = mem a := by
  intro tables
  let d := Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))
  let x := initial T n j base mem
  have base_le_labels : base ≤ labelBase n j base := Nat.le_add_right ..
  have base_le_offsets := base_le_labels.trans (Nat.le_add_right _ n)
  have labels_le_scratch : labelBase n j base + n ≤ scratchBase n j base := Nat.le_add_right ..
  have base_le_scratch := base_le_offsets.trans labels_le_scratch
  have scratch_le_front : scratchBase n j base ≤ frontier n j base := Nat.le_add_right ..
  have earlier := base_le_scratch.trans scratch_le_front
  have incidenceRoom : Fits w (base + 2 * (n * 2 ^ j)) :=
    room.of_le (((Nat.le_add_right _ n).trans labels_le_scratch).trans scratch_le_front)
  have scan := NativeIncidences.exec base (coloring n j base) rfl mem graph
    before.targets before.inverse incidenceRoom
  have enterIncidences : x.comap incidentBank = NativeIncidences.initial T n (2 ^ j) base mem :=
    Data.ext (funext fun i => Fin.append_left ..) rfl
  rw [← enterIncidences] at scan
  obtain ⟨a, incidenceRun, ⟨incident, incidenceFrame⟩, keepIncidence⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 10 40) scan
  have enterColors : a.comap colorBank =
      NativeBaseColors.initial (coloring n j base) n d a.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs, keepIncidence (colorBank i) (by decide +revert)]
    simp only [x, initial, colorBank, Function.comp_apply, Fin.append_right, Fin.append_left, d]
    rfl
  have coloringRun := step.nativeColors_exec (NativeIncidences.slotNumber (2 ^ j)).symm
    (coloring n j base) (colorsSpace room) a.mem incident
  change ∃ y, ExecWithin w (NativeBaseColors.code d)
    (NativeBaseColors.initial (coloring n j base) n d a.mem) y _ ∧ _ at coloringRun
  rw [← enterColors] at coloringRun
  obtain ⟨b, colorRun, ⟨colors, colorFrame⟩, keepColor⟩ :=
    ExecWithin.rename_post ((Fin.natAdd_injective 40 10).comp (Fin.castAdd_injective 17 23))
      coloringRun
  have saved (l : ℕ) (hl : l < base) : b.mem l = mem l :=
    (colorFrame l (.inl (hl.trans_le base_le_labels)) (.inl (hl.trans_le base_le_scratch))).trans
      (incidenceFrame l (.inl hl))
  have g : Graph A tables mem := ⟨graph.target, graph.shift, graph.inverse⟩
  have static : Graph A tables b.mem :=
    Graph.of_agree saved before.targets before.inverse before.shifts g
  have span : NativeEntry.Space tables n j r w := by
    exact ⟨room.of_le (before.targets.trans earlier), room.of_le (before.inverse.trans earlier),
      room.of_le (before.shifts.trans earlier), room.of_le scratch_le_front, lanes, tags⟩
  have hOffsets : NativeOffsets.Layout tables n j (scratchBase n j base) :=
    ⟨before.targets.trans base_le_offsets,
      before.inverse.trans base_le_offsets,
      before.shifts.trans base_le_offsets, le_refl _⟩
  have offsetsRun := NativeOffsets.exec step span hOffsets room b.mem static
  have enterOffsets : b.comap offsetBank =
      NativeOffsets.initial tables n j (scratchBase n j base) b.mem := by
    refine Data.ext (funext fun i => ?_) rfl
    rw [Data.comap_regs, keepColor (offsetBank i) (by decide +revert),
      keepIncidence (offsetBank i) (by decide +revert)]
    simp only [x, initial, offsetBank, Function.comp_apply, Fin.append_right, tables]
    rfl
  rw [← enterOffsets] at offsetsRun
  obtain ⟨y, offsetRun, ⟨offsets, frame⟩, _⟩ :=
    ExecWithin.rename_post ((Fin.natAdd_injective 40 10).comp (Fin.natAdd_injective 23 17))
      offsetsRun
  have early (l : ℕ) (hl : l < base) : y.mem l = mem l :=
    (frame l (.inl (hl.trans_le base_le_offsets)) (.inl (hl.trans_le base_le_scratch))).trans
      (saved l hl)
  have finalGraph : Graph A tables y.mem :=
    Graph.of_agree early before.targets before.inverse before.shifts g
  have alloc : tables.toTables.Allocated n (2 ^ j) (frontier n j base) :=
    ⟨labels_le_scratch.trans scratch_le_front, scratch_le_front,
      before.targets.trans earlier, before.shifts.trans earlier⟩
  refine ⟨y, (incidenceRun.seq (colorRun.seq offsetRun)).mono (le_of_eq (Nat.add_assoc ..).symm),
    alloc, ⟨?_, offsets, finalGraph.target, finalGraph.shift⟩, finalGraph, early⟩
  intro v
  have atColor : labelBase n j base + v.val < tables.offsets := by
    exact Nat.add_lt_add_left v.isLt _
  exact (frame _ (.inl atColor)
    (.inl (atColor.trans_le (Nat.le_add_right ..)))).trans (colors v)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels
