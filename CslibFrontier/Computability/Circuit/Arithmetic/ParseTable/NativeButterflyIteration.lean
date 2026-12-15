/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRootEntry
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecodedInput
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketCallbackGeometry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionRegions
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationClock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Start the selected iteration on the original butterfly

A contiguous image holds the public frames, shrinking guesses and port indices. The shared
shape grid follows that image. The program initializes the actual butterfly and runs the
outer iteration with one fixed register bank independently of the depth.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- At a fixed port degree, startup costs a constant number of steps per root position. -/
theorem rootTime_le (h j : ℕ) (pos : 0 < h) :
    rootTime h j ≤ (h * 2 ^ h) * (26 * 2 ^ j + nextGraphTime 1 j + 2) := by
  have le := Nat.le_mul_of_pos_right h (Nat.two_pow_pos h)
  have graph := (graphTime_le h j pos).trans (Nat.mul_le_mul_right (nextGraphTime 1 j) le)
  have two : 2 ≤ (h * 2 ^ h) * 2 := by
    simpa using Nat.mul_le_mul_right 2 (pos.trans_le le)
  unfold rootTime
  calc
    _ ≤ (26 * (h * 2 ^ j * 2 ^ h) + ((h * 2 ^ h) * 2)) +
        (h * 2 ^ h) * nextGraphTime 1 j := Nat.add_le_add (Nat.add_le_add_left two _) graph
    _ = _ := by ring

/-- Numeric visits for the actual padded root, including all public workspace addresses. -/
@[expose] def rootLayouts (T : BlockTables K D) (i t : Params)
    (suffix depth h port base shapes wb : ℕ) : List FrameLayout :=
  let g := base + rowSize i t T * depth
  let c := entryCursor h (T.degrees.headD T.port) (rootBase h T.degree wb) wb g port
  publicLayouts T suffix shapes depth h c (g + guessSize T suffix depth h)

/-- Input image for the physical driver. All register rows depend only on the public input,
and the two trailing intervals contain the selected shrinking guesses and raw indices. -/
@[expose] def rootInput (T : BlockTables K D) {v : T.Valid} (i t : Params)
    (e : D ≃ Fin (Fintype.card D)) (suffix depth h port base shapes wb : ℕ)
    (xs : List (Stage T v)) : InputWords :=
  (layoutFrames T i t (rootLayouts T i t suffix depth h port base shapes wb)).append
    ((stageWords Stage.guesses xs).append (stageWords (fun s => s.indices e) xs))

-- The register banks are transported from the writer and graph passes into the iteration.
/-- From a weighted selection of the actual butterfly, one program writes its root graph,
executes the chosen blocks, and returns their fixed-grid annotation when supplied. -/
theorem exists_rooted_program_annotated_words (T : BlockTables K D) (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (81 + (rowSize i t T + 3))),
      ∀ (suffix depth : ℕ),
        let h := T.inputLanes suffix (depth + 1)
        let hh := T.inputLanes_two_le v suffix (depth + 1) (Nat.zero_lt_succ _)
        let j := T.degrees.headD T.port
        let r := laneBits T.port (T.inputLanes suffix depth) T.degrees.tail
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (depth + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (depth + 1) L F) (N : L.Network K) (M : F.Network K),
          ∀ {requireGrid : Prop} {tape : T.IterationTape suffix (depth + 1) h},
          hist.MatchesAnnotatedWords T requireGrid v N M tape →
          ∀ (port base : ℕ) (old : ℕ → ℕ),
          (∀ a, N.width a = paddedButterflyWidth port a) →
          let shapes := inputEnd T i t base suffix (depth + 1) h
          let wb := shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1)
          ∃ (xs : List (Stage T v)) (mem : ℕ → ℕ),
            Encodes v suffix hist N M xs ∧ PackedFor v suffix (depth + 1) h xs (some tape) ∧
            xs.map Stage.layoutArgs = rootLayouts T i t suffix (depth + 1) h port base shapes wb ∧
            (requireGrid → ∀ s ∈ xs, s.FollowsFixedGrid) ∧
            (rootInput T i t e suffix (depth + 1) h port base shapes wb xs).At base mem ∧
            (∀ a, a < base ∨ shapes ≤ a → mem a = old a) ∧
            ∀ w, (rootInitial h j r port wb mem).Bounded w → Fits w wb →
              (∀ s ∈ xs, s.WordLimits i t w) →
              (∀ s ∈ xs, Fits w (T.fieldGrowth * (s.cursor.widthBound + 1))) →
              NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
                shapes old →
              let args := NativeOrdered.banks (rootInitial h j r port wb mem)
                (Loop.initial (r := rowSize i t T) base (depth + 1) mem).regs
              ∃ (y : Data _) (rootMem : ℕ → ℕ), ExecWithin w program args y
                (rootTime h j + (h * 2 ^ h) * (iterationUnit T i t + (2 * rowSize i t T + 5) + 2)) ∧
                Images e xs rootMem y.mem ∧
                (∀ a < wb, rootMem a = mem a) ∧ ∀ a < wb, y.mem a = mem a := by
  obtain ⟨i, t, p, run⟩ := exists_iteration T v e
  refine ⟨i, t, NativeOrdered.followedBy (rootCode (T.degrees.headD T.port)) p, ?_⟩
  intro suffix depth h hh j r L F hist N M requireGrid tape choices port base old widths shapes wb
  let g := base + rowSize i t T * (depth + 1)
  let c := entryCursor h j (rootBase h T.degree wb) wb g port
  obtain ⟨xs, mem, enc, links, packed, trace, fixed, addr, words, rows, reads, outside⟩ :=
    encode_inputs_annotated_words hist N M choices i t e base c shapes old
  have len := enc.length
  cases xs with
  | nil => simp at len
  | cons s ss =>
    have tailSize : ss.length = depth := Nat.succ.inj len
    obtain ⟨hn, hs, bits, graph, network⟩ := enc.first
    rw [tailSize] at hs
    have root : Root s hh N := ⟨hn, bits, graph, network⟩
    obtain ⟨sc, _, _⟩ := addr s ss rfl
    have atCursor : s.cursor = c := sc
    have visits := enc.layouts_eq c (g + guessSize T suffix (depth + 1) h) shapes packed
      (fun b bs eq => addr b bs eq)
    unfold selectionWords at words
    rw [frameWords_layouts, visits] at words
    refine ⟨s :: ss, mem, enc, ⟨packed, trace⟩, visits, fixed, words, outside, ?_⟩
    intro w startFit room limits growth shape args
    have inWidth (a) : N.width a ≤ port := (widths a).trans_le (paddedButterflyWidth_le port a)
    have caps := enc.widths port inWidth packed (fun b bs eq => by rw [(addr b bs eq).1]; rfl)
    obtain ⟨gs, rs⟩ := enc.sizes e
    have regions := packed.regions (s :: ss) e g (g + guessSize T suffix (depth + 1) h)
      shapes wb (fun b bs eq => by
        obtain ⟨cur, raw, sh⟩ := addr b bs eq
        refine ⟨congrArg Cursor.guesses cur, raw, sh, ?_⟩
        rw [cur]
        exact (show wb ≤ rootBase h T.degree wb by unfold rootBase; omega).trans (base_le_entry ..))
      (by
        rw [gs]
        exact (Nat.le_add_right _ (indexSize T suffix (depth + 1) h)).trans
          (Nat.le_add_right shapes _))
      (by rw [rs]; exact Nat.le_add_right shapes _) (le_refl _)
    have prep := prepared_image i t e packed (fun _ _ eq => (addr _ _ eq).2.2) reads caps
      (fun b hb => ⟨limits b hb, regions b hb⟩) growth
      (fun z => (outside _ (.inr (Nat.le_add_right shapes _))).trans (shape z))
    have cEq : s.cursor = entryCursor h j (rootBase h T.degree wb) wb
        s.cursor.guesses s.cursor.widthBound := by rw [atCursor]; rfl
    obtain ⟨z, make, ready, saved⟩ :=
      root_exec hh N root port wb widths mem (prep s List.mem_cons_self) (le_refl _) cEq
    rw [hs] at make
    have bounded := make.bounded startFit
    have range : base + rowSize i t T * (s :: ss).length ≤ wb := by
      rw [len]
      dsimp only [wb, shapes, inputEnd]
      omega
    have rows' : RowsAt i t z.mem base (s :: ss) := by
      apply frameWords_rows
      have all : (frameWords i t (s :: ss)).At base mem := (frameWords_at_iff i t _ _ _).2 rows
      intro a
      have hi := a.isLt.trans_le (frameWords_size i t (s :: ss)).le
      exact (saved _ (by omega)).trans (all a)
    obtain ⟨u, body, images⟩ := run w wb base (s :: ss) z.mem rows' range room bounded.2
      (fun b hb => (prep b hb).reframe saved) links ready
    have bound := body.mono (enc.driver_bound i t (Nat.zero_lt_two.trans_le hh) links)
    rw [len] at bound
    obtain ⟨y, full, same⟩ := NativeOrdered.followedBy_exec make bound
    have low : wb ≤ s.cursor.base := (prep s List.mem_cons_self).base
    exact ⟨y, z.mem, full, same.symm ▸ images, saved,
      fun a ha => (congrFun same a).trans ((images.frame a (ha.trans_le low)).trans (saved a ha))⟩

-- The register banks are transported from the writer and graph passes into the iteration.
/-- From a weighted selection of the actual butterfly, one program writes its root graph,
executes the chosen blocks, and preserves the complete protected input prefix. -/
theorem exists_rooted_program_words (T : BlockTables K D) (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (81 + (rowSize i t T + 3))),
      ∀ (suffix depth : ℕ),
        let h := T.inputLanes suffix (depth + 1)
        let hh := T.inputLanes_two_le v suffix (depth + 1) (Nat.zero_lt_succ _)
        let j := T.degrees.headD T.port
        let r := laneBits T.port (T.inputLanes suffix depth) T.degrees.tail
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (depth + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (depth + 1) L F) (N : L.Network K) (M : F.Network K),
          ∀ {tape : T.IterationTape suffix (depth + 1) h}, hist.MatchesWords T v N M tape →
          ∀ (port base : ℕ) (old : ℕ → ℕ),
          (∀ a, N.width a = paddedButterflyWidth port a) →
          let shapes := inputEnd T i t base suffix (depth + 1) h
          let wb := shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1)
          ∃ (xs : List (Stage T v)) (mem : ℕ → ℕ),
            Encodes v suffix hist N M xs ∧ PackedFor v suffix (depth + 1) h xs (some tape) ∧
            xs.map Stage.layoutArgs = rootLayouts T i t suffix (depth + 1) h port base shapes wb ∧
            (rootInput T i t e suffix (depth + 1) h port base shapes wb xs).At base mem ∧
            (∀ a, a < base ∨ shapes ≤ a → mem a = old a) ∧
            ∀ w, (rootInitial h j r port wb mem).Bounded w → Fits w wb →
              (∀ s ∈ xs, s.WordLimits i t w) →
              (∀ s ∈ xs, Fits w (T.fieldGrowth * (s.cursor.widthBound + 1))) →
              NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
                shapes old →
              let args := NativeOrdered.banks (rootInitial h j r port wb mem)
                (Loop.initial (r := rowSize i t T) base (depth + 1) mem).regs
              ∃ (y : Data _) (rootMem : ℕ → ℕ), ExecWithin w program args y
                (rootTime h j + (h * 2 ^ h) * (iterationUnit T i t + (2 * rowSize i t T + 5) + 2)) ∧
                Images e xs rootMem y.mem ∧
                (∀ a < wb, rootMem a = mem a) ∧ ∀ a < wb, y.mem a = mem a := by
  obtain ⟨i, t, program, execute⟩ := exists_rooted_program_annotated_words T v e
  refine ⟨i, t, program, ?_⟩
  intro suffix depth h hh j r L F hist N M tape choices port base old widths shapes wb
  obtain ⟨xs, mem, enc, packed, visits, _, words, outside, run⟩ :=
    execute suffix depth hist N M (choices.annotated T) port base old widths
  exact ⟨xs, mem, enc, packed, visits, words, outside, run⟩

/-- Rooted execution for a history carrying a selection at every stage. -/
theorem exists_rooted_program (T : BlockTables K D) (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (81 + (rowSize i t T + 3))),
      ∀ (suffix depth : ℕ),
        let h := T.inputLanes suffix (depth + 1)
        let hh := T.inputLanes_two_le v suffix (depth + 1) (Nat.zero_lt_succ _)
        let j := T.degrees.headD T.port
        let r := laneBits T.port (T.inputLanes suffix depth) T.degrees.tail
        let L := paddedButterflyLevel hh T.degree
        ∀ {F : Level (T.outputBases (depth + 1) h) T.degree suffix}
          (hist : VertexIteration T suffix (depth + 1) L F) (N : L.Network K) (M : F.Network K),
          hist.HasSelections T v N M → ∀ (port base : ℕ) (old : ℕ → ℕ),
          (∀ a, N.width a = paddedButterflyWidth port a) →
          let shapes := inputEnd T i t base suffix (depth + 1) h
          let wb := shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1)
          ∃ (xs : List (Stage T v)) (mem : ℕ → ℕ),
            Encodes v suffix hist N M xs ∧ PackedInputs xs ∧
            xs.map Stage.layoutArgs = rootLayouts T i t suffix (depth + 1) h port base shapes wb ∧
            (rootInput T i t e suffix (depth + 1) h port base shapes wb xs).At base mem ∧
            (∀ a, a < base ∨ shapes ≤ a → mem a = old a) ∧
            ∀ w, (rootInitial h j r port wb mem).Bounded w → Fits w wb →
              (∀ s ∈ xs, s.WordLimits i t w) →
              (∀ s ∈ xs, Fits w (T.fieldGrowth * (s.cursor.widthBound + 1))) →
              NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
                shapes old →
              let args := NativeOrdered.banks (rootInitial h j r port wb mem)
                (Loop.initial (r := rowSize i t T) base (depth + 1) mem).regs
              ∃ (y : Data _) (rootMem : ℕ → ℕ), ExecWithin w program args y
                (rootTime h j + (h * 2 ^ h) * (iterationUnit T i t + (2 * rowSize i t T + 5) + 2)) ∧
                Images e xs rootMem y.mem ∧
                (∀ a < wb, rootMem a = mem a) ∧ ∀ a < wb, y.mem a = mem a := by
  obtain ⟨i, t, program, run⟩ := exists_rooted_program_words T v e
  refine ⟨i, t, program, ?_⟩
  intro suffix depth h hh j r L F hist N M selected port base old widths shapes wb
  obtain ⟨tape, matchW⟩ := exists_matching_tape hist N M selected
  obtain ⟨xs, mem, enc, ⟨packed, _⟩, out⟩ := run suffix depth hist N M matchW port base old widths
  exact ⟨xs, mem, enc, packed, out⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
