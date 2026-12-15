/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyIteration
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyStartupBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop

/-!
# Initialize the shared shape grid and run the selected physical butterfly

A fixed program writes the grid before initializing the root and running the selected iteration.
The length of every memory reservation is public. The clock is linear in the number of root
positions at a fixed choice of block tables.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- Execution and output of the initialized shrinking program for one selected history. -/
@[expose] def Executes {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    (i t : Params) (program : Code .exact (53 + (81 + (rowSize i t T + 3))))
    {suffix depth h : ℕ} {L : Level h T.degree (T.inputLanes suffix (depth + 1))}
    {F : Level (T.outputBases (depth + 1) h) T.degree suffix}
    (hist : VertexIteration T suffix (depth + 1) L F) (N : L.Network K) (M : F.Network K)
    (port base : ℕ) (old : ℕ → ℕ) (tape : Option (T.IterationTape suffix (depth + 1) h) := none) :
    Prop :=
  let j := T.degrees.headD T.port
  let shapes := inputEnd T i t base suffix (depth + 1) h
  let wb := shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1)
  ∃ (xs : List (Stage T v)) (mem : ℕ → ℕ),
    Encodes v suffix hist N M xs ∧ PackedFor v suffix (depth + 1) h xs tape ∧
    xs.map Stage.layoutArgs = rootLayouts T i t suffix (depth + 1) h port base shapes wb ∧
    (rootInput T i t e suffix (depth + 1) h port base shapes wb xs).At base mem ∧
    (∀ a, a < base ∨ shapes ≤ a → mem a = old a) ∧
    ∀ w, Fits w (startupBound T i t base h port) → (∀ a, Fits w (mem a)) →
      (∀ x ∈ rootLayouts T i t suffix (depth + 1) h port base shapes wb,
        x.WordLimits T i t w ∧ Fits w (T.fieldGrowth * (x.cursor.widthBound + 1))) →
      (∀ z, Fits w (T.grid.shape z).bound) →
      let args := Startup.driverInitial T i t base suffix (depth + 1) port mem
      args.Bounded w ∧ ∃ (y : Data _) (rootMem : ℕ → ℕ), ExecWithin w program args y
        ((h * 2 ^ h) * ((3 * ((T.grid.resolution + 1) * (T.grid.resolution + 1)) + 147 +
          rowSize i t T) +
          (26 * 2 ^ j + nextGraphTime 1 j + 2) +
          (iterationUnit T i t + (2 * rowSize i t T + 5) + 2))) ∧
        Images e xs rootMem y.mem ∧
        (∀ a < shapes, y.mem a = mem a) ∧
        NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
          shapes y.mem

/-- The initialized execution with a grid certificate for exactly its realized stages. -/
@[expose] def ExecutesAnnotated {T : BlockTables K D} {requireGrid : Prop}
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
    (i t : Params) (program : Code .exact (53 + (81 + (rowSize i t T + 3))))
    {suffix depth h : ℕ} {L : Level h T.degree (T.inputLanes suffix (depth + 1))}
    {F : Level (T.outputBases (depth + 1) h) T.degree suffix}
    (hist : VertexIteration T suffix (depth + 1) L F) (N : L.Network K) (M : F.Network K)
    (port base : ℕ) (old : ℕ → ℕ) (tape : Option (T.IterationTape suffix (depth + 1) h) := none) :
    Prop :=
  let j := T.degrees.headD T.port
  let shapes := inputEnd T i t base suffix (depth + 1) h
  let wb := shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1)
  ∃ (xs : List (Stage T v)) (mem : ℕ → ℕ),
    Encodes v suffix hist N M xs ∧ PackedFor v suffix (depth + 1) h xs tape ∧
    xs.map Stage.layoutArgs = rootLayouts T i t suffix (depth + 1) h port base shapes wb ∧
    (requireGrid → ∀ s ∈ xs, s.FollowsFixedGrid) ∧
    (rootInput T i t e suffix (depth + 1) h port base shapes wb xs).At base mem ∧
    (∀ a, a < base ∨ shapes ≤ a → mem a = old a) ∧
    ∀ w, Fits w (startupBound T i t base h port) → (∀ a, Fits w (mem a)) →
      (∀ x ∈ rootLayouts T i t suffix (depth + 1) h port base shapes wb,
        x.WordLimits T i t w ∧ Fits w (T.fieldGrowth * (x.cursor.widthBound + 1))) →
      (∀ z, Fits w (T.grid.shape z).bound) →
      let args := Startup.driverInitial T i t base suffix (depth + 1) port mem
      args.Bounded w ∧ ∃ (y : Data _) (rootMem : ℕ → ℕ), ExecWithin w program args y
        ((h * 2 ^ h) * ((3 * ((T.grid.resolution + 1) * (T.grid.resolution + 1)) + 147 +
          rowSize i t T) +
          (26 * 2 ^ j + nextGraphTime 1 j + 2) +
          (iterationUnit T i t + (2 * rowSize i t T + 5) + 2))) ∧
        Images e xs rootMem y.mem ∧
        (∀ a < shapes, y.mem a = mem a) ∧
        NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
          shapes y.mem

private theorem driver_time_le {volume setup copies root unit₁ unit₂ unit₃ : ℕ}
    (prep : setup + copies ≤ volume * unit₁) (body : root ≤ volume * unit₂) :
    setup + (copies + (root + volume * unit₃)) ≤ volume * (unit₁ + unit₂ + unit₃) := by
  simpa only [Nat.mul_add, Nat.add_assoc] using
    Nat.add_le_add prep (Nat.add_le_add_right body (volume * unit₃))

-- The grid writer, physical root, and iteration have independent register banks.
/-- From the contiguous selection image, initialize all shape bounds and root arcs and execute
the selected blocks, retaining the supplied annotation on their actual stages. -/
theorem exists_initialized_program_annotated_words (T : BlockTables K D) (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (53 + (81 + (rowSize i t T + 3)))),
      ∀ (suffix depth : ℕ),
        let h := T.inputLanes suffix (depth + 1)
        let hh := T.inputLanes_two_le v suffix (depth + 1) (Nat.zero_lt_succ _)
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (depth + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (depth + 1) L F) (N : L.Network K) (M : F.Network K),
          ∀ {requireGrid : Prop} {tape : T.IterationTape suffix (depth + 1) h},
          hist.MatchesAnnotatedWords T requireGrid v N M tape →
          ∀ (port base : ℕ) (old : ℕ → ℕ),
          (∀ a, N.width a = paddedButterflyWidth port a) →
          ExecutesAnnotated (requireGrid := requireGrid) v e i t program hist N M port base old
            (some tape) := by
  obtain ⟨i, t, p, run⟩ := exists_rooted_program_annotated_words T v e
  let bounds := fun z => (T.grid.shape z).bound
  refine ⟨i, t, Startup.driver T p, ?_⟩
  intro suffix depth h hh L F hist N M requireGrid tape choices port base old widths
  unfold ExecutesAnnotated
  intro j shapes wb
  let r := laneBits T.port (T.inputLanes suffix depth) T.degrees.tail
  let seed := NativeShapeGrid.install bounds shapes old
  obtain ⟨xs, mem, enc, packed, visits, fixed, words, outside, body⟩ :=
    run suffix depth hist N M choices port base seed widths
  let plain := fun a => if a < shapes then mem a else old a
  have recovers : NativeShapeGrid.install bounds shapes plain = mem :=
    NativeShapeGrid.restore _ _ _ _ (fun a ha => outside a (.inr ha))
  refine ⟨xs, plain, enc, packed, visits, fixed, ?_, ?_, ?_⟩
  · have sizes := enc.sizes e
    intro a
    have hi := a.isLt
    change a.val < (publicFrames T i t suffix shapes (depth + 1) h _ _).size +
      ((stageWords Stage.guesses xs).size + (stageWords (fun s => s.indices e) xs).size) at hi
    have lt : base + a.val < shapes := by
      dsimp only [shapes, inputEnd]
      simp only [publicFrames_size, sizes.1, sizes.2] at hi
      omega
    exact (show plain (base + a.val) = mem (base + a.val) by simp [plain, lt]).trans (words a)
  · intro a ha
    by_cases low : a < shapes
    · exact (show plain a = mem a by simp [plain, low]).trans
        ((outside a ha).trans (NativeShapeGrid.outside _ _ _ _ (.inl low)))
    · simp [plain, low]
  intro w capacity memory limits values args
  have stageLimits (s) (hs : s ∈ xs) := limits s.layoutArgs (visits ▸ List.mem_map_of_mem hs)
  refine ⟨startup_bounded T v i t base suffix depth port plain capacity memory, ?_⟩
  have bitsEq : shrinkBits j r = h := by
    change _ = laneBits T.port (T.inputLanes suffix depth) T.degrees
    conv_rhs => rw [degrees_cons v]
    rfl
  have regLimit := rootRegisterBound_le T v i t base suffix depth port
  have startFit : (rootInitial h j r port wb plain).Bounded w :=
    ⟨fun a => capacity.of_le ((Startup.rootRegs_le h j r port wb plain bitsEq a).trans regLimit),
      memory⟩
  have room : Fits w wb := startFit.1 (5 : Fin 81)
  have bounded : (rootInitial h j r port wb mem).Bounded w := by
    refine ⟨startFit.1, ?_⟩
    change ∀ a, Fits w (mem a)
    rw [← recovers]
    exact NativeShapeGrid.install_fits _ _ _ startFit.2 values
  have countFit := startFit.1 (((1 : Fin 17).castAdd 14).castAdd 50)
  change Fits w (h * 2 ^ j * 2 ^ h) at countFit
  have volumeFit := countFit.of_le (Nat.mul_le_mul_right (2 ^ h)
    (Nat.le_mul_of_pos_right h (Nat.two_pow_pos j)))
  obtain ⟨z, rest, step, images, _, frame⟩ := body w bounded room
    (fun s hs => (stageLimits s hs).1) (fun s hs => (stageLimits s hs).2)
    (NativeShapeGrid.holds bounds shapes old)
  obtain ⟨y, both, same⟩ := Startup.driver_exec T v i t base suffix depth port plain
    volumeFit room values (recovers.symm ▸ bounded) (recovers.symm ▸ step)
  have pos := Nat.zero_lt_two.trans_le hh
  have vol : 0 < h * 2 ^ h := Nat.mul_pos pos (Nat.two_pow_pos h)
  let cells := (T.grid.resolution + 1) * (T.grid.resolution + 1)
  have bits : 0 < laneBits T.port 0 T.degrees := by
    rw [degrees_cons v]
    simp only [laneBits]
    omega
  have depthBound : depth + 1 ≤ h * 2 ^ h := by
    have le := Nat.le_mul_of_pos_right (depth + 1) bits
    have formula := T.inputLanes_eq suffix (depth + 1)
    exact (le.trans ((Nat.le_add_right _ suffix).trans_eq formula.symm)).trans
      (Nat.le_mul_of_pos_right h (Nat.two_pow_pos h))
  let overhead := 81 + (rowSize i t T + 3) + 1
  have setup : 6 * (depth + 1) + 15 + (4 + (3 * cells + 1)) + (24 + 12) + overhead ≤
      (h * 2 ^ h) * (3 * cells + 147 + rowSize i t T) := by
    have fixed := Nat.le_mul_of_pos_left (3 * cells + 20 + 36 + overhead) vol
    have variablePart := Nat.mul_le_mul_right 6 depthBound
    calc
      _ = (3 * cells + 20 + 36 + overhead) + (depth + 1) * 6 := by omega
      _ ≤ _ := Nat.add_le_add fixed variablePart
      _ = _ := by dsimp [overhead]; ring
  refine ⟨y, rest, both.mono (driver_time_le setup (rootTime_le h j pos)),
    same.symm ▸ images, ?_, ?_⟩
  · intro a ha
    rw [same, frame _ (ha.trans_le (Nat.le_add_right shapes _))]
    simp [plain, ha]
  · intro z
    have index := (finProdFinEquiv (z SixPartyLayout.Demand.ab, z .cd)).isLt
    have lt : (z .ab).val * (T.grid.resolution + 1) + (z .cd).val <
        (T.grid.resolution + 1) * (T.grid.resolution + 1) := by
      convert index using 1
      simp only [finProdFinEquiv_apply_val]
      ring
    rw [same, frame _ (Nat.add_lt_add_left lt shapes), outside _ (.inr (Nat.le_add_right _ _))]
    exact NativeShapeGrid.holds bounds shapes old z

-- The grid writer, physical root, and iteration have independent register banks.
/-- From the contiguous selection image, initialize all shape bounds and root arcs and execute
the selected shrinking blocks in linear time in the number of root positions. -/
theorem exists_initialized_program_words (T : BlockTables K D) (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (53 + (81 + (rowSize i t T + 3)))),
      ∀ (suffix depth : ℕ),
        let h := T.inputLanes suffix (depth + 1)
        let hh := T.inputLanes_two_le v suffix (depth + 1) (Nat.zero_lt_succ _)
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (depth + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (depth + 1) L F) (N : L.Network K) (M : F.Network K),
          ∀ {tape : T.IterationTape suffix (depth + 1) h}, hist.MatchesWords T v N M tape →
          ∀ (port base : ℕ) (old : ℕ → ℕ),
          (∀ a, N.width a = paddedButterflyWidth port a) →
          Executes v e i t program hist N M port base old (some tape) := by
  obtain ⟨i, t, program, run⟩ := exists_initialized_program_annotated_words T v e
  refine ⟨i, t, program, ?_⟩
  intro suffix depth h hh L F hist N M tape choices port base old widths
  obtain ⟨xs, mem, enc, packed, visits, _, words, frame, execute⟩ :=
    run suffix depth hist N M (choices.annotated T) port base old widths
  exact ⟨xs, mem, enc, packed, visits, words, frame, execute⟩

/-- Initialize and execute any selected history with the same fixed program. -/
theorem exists_initialized_program (T : BlockTables K D) (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (53 + (81 + (rowSize i t T + 3)))),
      ∀ (suffix depth : ℕ),
        let h := T.inputLanes suffix (depth + 1)
        let hh := T.inputLanes_two_le v suffix (depth + 1) (Nat.zero_lt_succ _)
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (depth + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (depth + 1) L F) (N : L.Network K) (M : F.Network K),
          hist.HasSelections T v N M → ∀ (port base : ℕ) (old : ℕ → ℕ),
          (∀ a, N.width a = paddedButterflyWidth port a) →
          Executes v e i t program hist N M port base old := by
  obtain ⟨i, t, program, run⟩ := exists_initialized_program_words T v e
  refine ⟨i, t, program, ?_⟩
  intro suffix depth h hh L F hist N M selected port base old widths
  obtain ⟨tape, matchW⟩ := exists_matching_tape hist N M selected
  obtain ⟨xs, mem, enc, ⟨packed, _⟩, rest⟩ := run suffix depth hist N M matchW port base old widths
  exact ⟨xs, mem, enc, packed, rest⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
