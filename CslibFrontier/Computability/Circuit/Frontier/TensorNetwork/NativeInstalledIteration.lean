/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput

/-!
# Execute an installed weighted selection

The public loop rows and the two finite private source intervals are installed together.
The graph and shape hypotheses now concern the root network and the shared grid table.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- Shared grid cells and the two installed private intervals satisfy every block input
record once its public arithmetic bounds and the propagated field cap are known. -/
theorem prepared_image {T : BlockTables K D} {v : T.Valid} (i t : Params)
    (e : D ≃ Fin (Fintype.card D)) {xs : List (Stage T v)} {mem : ℕ → ℕ} {w low shapes : ℕ}
    (packed : PackedInputs xs) (start : ∀ s ss, xs = s :: ss → s.shapes = shapes)
    (reads : ∀ s ∈ xs, s.guesses.At s.cursor.guesses mem ∧ (s.indices e).At s.raw mem)
    (caps : ∀ s ∈ xs, (∀ a, s.N.width a ≤ s.cursor.widthBound) ∧
      ∀ a, s.network.width a ≤ T.fieldGrowth * (s.cursor.widthBound + 1))
    (limits : ∀ s ∈ xs, s.Limits i t w low)
    (growth : ∀ s ∈ xs, Fits w (T.fieldGrowth * (s.cursor.widthBound + 1)))
    (shape : NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
      shapes mem) : ∀ s ∈ xs, s.Prepared i t e w low mem := by
  have allShapes : ∀ s ∈ xs, s.shapes = shapes := by
    induction xs with
    | nil => simp
    | cons x ys ih =>
      have head := start x ys rfl
      intro b hb
      rcases List.mem_cons.mp hb with eq | rest
      · exact eq ▸ head
      · cases ys with
        | nil => simp at rest
        | cons y ys =>
          obtain ⟨_, _, next, tail⟩ := packed
          apply ih tail _ (fun s hs => reads s (.tail _ hs)) (fun s hs => caps s (.tail _ hs))
            (fun s hs => limits s (.tail _ hs)) (fun s hs => growth s (.tail _ hs)) b rest
          intro u us same
          cases same
          exact next.trans head
  intro s hs
  obtain ⟨g, raw⟩ := reads s hs
  obtain ⟨ws, bound⟩ := caps s hs
  exact ⟨limits s hs, ws, fun a => (growth s hs).of_le (bound a),
    s.guessImage_of_at mem g, s.reads_guesses mem g,
    allShapes s hs ▸ shape, s.reads_indices e mem raw⟩

/-- For every actual weighted selection, place its words and run the same public program
at every depth. The code reads the installed images at the size-determined offsets. -/
theorem exists_installed_program (T : BlockTables K D) (v : T.Valid)
    (e : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (program : Code .exact (rowSize i t T + 3)),
      ∀ {n depth r : ℕ} {L : Level n T.degree (T.inputLanes r depth)}
        {F : Level (T.outputBases depth n) T.degree r} (h : VertexIteration T r depth L F)
        (N : L.Network K) (M : F.Network K), h.HasSelections T v N M →
        ∀ (base : ℕ) (c : Cursor) (shapes : ℕ) (old : ℕ → ℕ),
        ∃ (xs : List (Stage T v)) (mem : ℕ → ℕ),
          Encodes v r h N M xs ∧ PackedInputs xs ∧
          (∀ s ss, xs = s :: ss → s.cursor = { c with guesses := base + rowSize i t T * depth } ∧
            s.raw = base + rowSize i t T * depth + guessSize T r depth n ∧ s.shapes = shapes) ∧
          (∀ a, a < base ∨ inputEnd T i t base r depth n ≤ a → mem a = old a) ∧
          ∀ (w low : ℕ), 0 < n → inputEnd T i t base r depth n ≤ shapes →
            inputEnd T i t base r depth n ≤ low → Fits w low → (∀ a, Fits w (mem a)) →
            (∀ a, N.width a ≤ c.widthBound) → (∀ s ∈ xs, s.Limits i t w low) →
            (∀ s ∈ xs, Fits w (T.fieldGrowth * (s.cursor.widthBound + 1))) →
            NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
              shapes old →
            Begins mem xs →
            ∃ y, ExecWithin w program (Loop.initial base depth mem) y
              ((n * 2 ^ T.inputLanes r depth) *
                (iterationUnit T i t + (2 * rowSize i t T + 5) + 2)) ∧ Images e xs mem y.mem := by
  obtain ⟨i, t, p, run⟩ := exists_iteration T v e
  refine ⟨i, t, p, ?_⟩
  intro n depth r L F h N M choices base c shapes old
  obtain ⟨xs, mem, enc, links, packed, addr, _, rows, read, outside⟩ :=
    encode_inputs h N M choices i t e base c shapes old
  refine ⟨xs, mem, enc, packed, addr, outside, ?_⟩
  intro w low hn tableAfter fitsLow fit currentFit widths limits growth shape root
  have caps := enc.widths c.widthBound widths packed (fun s ss eq => by
    rw [(addr s ss eq).1])
  have prep := prepared_image i t e packed (fun s ss eq => (addr s ss eq).2.2) read caps limits
    growth (fun b => (outside _ (.inr (tableAfter.trans (Nat.le_add_right ..)))).trans (shape b))
  have range : base + rowSize i t T * xs.length ≤ low := by
    rw [enc.length]
    unfold inputEnd at fitsLow
    omega
  obtain ⟨y, exec, images⟩ := run w low base xs mem rows range fit currentFit prep links root
  have final := exec.mono (enc.driver_bound i t hn links)
  rw [enc.length] at final
  exact ⟨y, final, images⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
