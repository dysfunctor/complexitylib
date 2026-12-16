/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedFamily
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Public addresses for the selected weighted family

The public frame count, total guess words and total raw refresh words are known before a
summand is chosen. The native row loader, shrinking admission and port input reads therefore
use one address layout for all summands at a size.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Number of shrinking words in one block at the current dimensions. -/
def BitInput.gCount (T : BlockTables K D) (r n : ℕ) :=
  guessRows T.port r (T.degrees.headD T.port :: T.degrees.tail) n * 8

/-- Number of refresh indices in one block at the current dimensions. -/
def BitInput.iCount (T : BlockTables K D) (r n : ℕ) :=
  beforeRefresh T.degrees n * 2 ^ r * (2 ^ T.port * Fintype.card D)

/-- Number of shrinking guess words over the prescribed physical dimensions. -/
def guessSize (T : BlockTables K D) (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => BitInput.gCount T (T.inputLanes r k) n + guessSize T r k (T.nextBases n)

/-- Number of raw refresh indices over those same dimensions. -/
def indexSize (T : BlockTables K D) (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => BitInput.iCount T (T.inputLanes r k) n + indexSize T r k (T.nextBases n)

theorem Encodes.sizes {n depth r : ℕ} {L : Level n T.degree (T.inputLanes r depth)}
    {F : Level (T.outputBases depth n) T.degree r} {N : L.Network K} {P : F.Network K}
    {h : VertexIteration T r depth L F} {xs : List (Stage T v)} (enc : Encodes v r h N P xs)
    (e : D ≃ Fin (Fintype.card D)) :
    (stageWords Stage.guesses xs).size = guessSize T r depth n ∧
      (stageWords (fun s => s.indices e) xs).size = indexSize T r depth n := by
  induction enc with
  | nil => exact ⟨rfl, rfl⟩
  | @cons k n L A F block rest N M P s ss choice first later ih =>
    obtain ⟨gs, rs⟩ := ih
    have nodes : s.nodes = beforeRefresh T.degrees n := by
      rw [← first.nodes, degrees_cons v]
      rfl
    constructor
    · change s.guessWords + _ = _
      unfold Stage.guessWords
      rw [first.nodes, first.suffix, gs]
      rfl
    · change s.indexWords + _ = _
      unfold Stage.indexWords
      rw [nodes, first.suffix, rs]
      rfl

/-- First free address after the combined register, shrinking and port index sections. -/
def inputEnd (T : BlockTables K D) (i t : Params) (base r depth n : ℕ) :=
  base + rowSize i t T * depth + guessSize T r depth n + indexSize T r depth n

/-- For any selected weighted history construct the actual register and private input image
using only public addresses. The annotation follows these same stages. -/
theorem encode_inputs_annotated_words {requireGrid : Prop} {r depth n : ℕ}
    {L : Level n T.degree (T.inputLanes r depth)}
    {F : Level (T.outputBases depth n) T.degree r} (hist : VertexIteration T r depth L F)
    (N : L.Network K) (P : F.Network K) {tape : T.IterationTape r depth n}
    (chosen : hist.MatchesAnnotatedWords T requireGrid v N P tape)
    (i t : Params) (e : D ≃ Fin (Fintype.card D)) (base : ℕ) (c : Cursor) (shapes : ℕ)
    (old : ℕ → ℕ) :
    let g := base + rowSize i t T * depth
    let raw := g + guessSize T r depth n
    ∃ (xs : List (Stage T v)) (mem : ℕ → ℕ), Encodes v r hist N P xs ∧ Adjacent xs ∧
      PackedInputs xs ∧ WordTrace v r depth n tape xs ∧
      (requireGrid → ∀ s ∈ xs, s.FollowsFixedGrid) ∧
      (∀ s ss, xs = s :: ss → s.cursor = { c with guesses := g } ∧ s.raw = raw ∧
        s.shapes = shapes) ∧
      (selectionWords i t e xs).At base mem ∧ RowsAt i t mem base xs ∧
      (∀ s ∈ xs, s.guesses.At s.cursor.guesses mem ∧ (s.indices e).At s.raw mem) ∧
      ∀ a, a < base ∨ inputEnd T i t base r depth n ≤ a → mem a = old a := by
  intro g raw
  obtain ⟨xs, enc, links, packed, trace, fixed, addr⟩ :=
    encode_iteration_annotated_words hist N P chosen { c with guesses := g } raw shapes
  obtain ⟨gs, rs⟩ := enc.sizes e
  have fs := (frameWords_size i t xs).trans (congrArg (rowSize i t T * ·) enc.length)
  obtain ⟨rows, reads, frame⟩ := selectionWords_inputs i t e xs base old packed (fun s ss eq => by
    obtain ⟨sc, sr, _⟩ := addr s ss eq
    rw [sc, sr, fs, gs]
    exact ⟨rfl, rfl⟩)
  refine ⟨xs, _, enc, links, packed, trace, fixed, addr,
    (selectionWords i t e xs).installed base old, rows, reads,
    fun a ha => frame a ?_⟩
  change a < base ∨ base + ((frameWords i t xs).size + ((stageWords Stage.guesses xs).size +
    (stageWords (fun s => s.indices e) xs).size)) ≤ a
  simpa only [fs, gs, rs, inputEnd, Nat.add_assoc] using ha

/-- For any selected weighted history construct the actual register and private input image
using only the size parameters for addresses. Every cell outside the full image is framed. -/
theorem encode_inputs_words {r depth n : ℕ} {L : Level n T.degree (T.inputLanes r depth)}
    {F : Level (T.outputBases depth n) T.degree r} (hist : VertexIteration T r depth L F)
    (N : L.Network K) (P : F.Network K) {tape : T.IterationTape r depth n}
    (chosen : hist.MatchesWords T v N P tape)
    (i t : Params) (e : D ≃ Fin (Fintype.card D)) (base : ℕ) (c : Cursor) (shapes : ℕ)
    (old : ℕ → ℕ) :
    let g := base + rowSize i t T * depth
    let raw := g + guessSize T r depth n
    ∃ (xs : List (Stage T v)) (mem : ℕ → ℕ), Encodes v r hist N P xs ∧ Adjacent xs ∧
      PackedInputs xs ∧ WordTrace v r depth n tape xs ∧
      (∀ s ss, xs = s :: ss → s.cursor = { c with guesses := g } ∧ s.raw = raw ∧
        s.shapes = shapes) ∧
      (selectionWords i t e xs).At base mem ∧ RowsAt i t mem base xs ∧
      (∀ s ∈ xs, s.guesses.At s.cursor.guesses mem ∧ (s.indices e).At s.raw mem) ∧
      ∀ a, a < base ∨ inputEnd T i t base r depth n ≤ a → mem a = old a := by
  intro g raw
  obtain ⟨xs, mem, enc, links, packed, trace, _, addr, words, rows, reads, frame⟩ :=
    encode_inputs_annotated_words hist N P (chosen.annotated T) i t e base c shapes old
  exact ⟨xs, mem, enc, links, packed, trace, addr, words, rows, reads, frame⟩

/-- For any selected weighted history construct the actual register and private input image
using only the size parameters for addresses. Every cell outside the full image is framed. -/
theorem encode_inputs {r depth n : ℕ} {L : Level n T.degree (T.inputLanes r depth)}
    {F : Level (T.outputBases depth n) T.degree r} (hist : VertexIteration T r depth L F)
    (N : L.Network K) (P : F.Network K) (chosen : hist.HasSelections T v N P)
    (i t : Params) (e : D ≃ Fin (Fintype.card D)) (base : ℕ) (c : Cursor) (shapes : ℕ)
    (old : ℕ → ℕ) :
    let g := base + rowSize i t T * depth
    let raw := g + guessSize T r depth n
    ∃ (xs : List (Stage T v)) (mem : ℕ → ℕ), Encodes v r hist N P xs ∧ Adjacent xs ∧
      PackedInputs xs ∧
      (∀ s ss, xs = s :: ss → s.cursor = { c with guesses := g } ∧ s.raw = raw ∧
        s.shapes = shapes) ∧
      (selectionWords i t e xs).At base mem ∧ RowsAt i t mem base xs ∧
      (∀ s ∈ xs, s.guesses.At s.cursor.guesses mem ∧ (s.indices e).At s.raw mem) ∧
      ∀ a, a < base ∨ inputEnd T i t base r depth n ≤ a → mem a = old a := by
  intro g raw
  obtain ⟨w, matchW⟩ := exists_matching_tape hist N P chosen
  obtain ⟨xs, mem, enc, adj, packed, _, start, image, rows, reads, outside⟩ :=
    encode_inputs_words hist N P matchW i t e base c shapes old
  exact ⟨xs, mem, enc, adj, packed, start, image, rows, reads, outside⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
