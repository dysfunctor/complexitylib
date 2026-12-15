/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink

/-!
# Immutable data for the successive selected stages

All guess rows, raw port indices and shared shape cells are in a single protected prefix.
Once these data have been placed, every later stage reads its part of the same prefix.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep PortRefresh RefreshNumbering ForbiddenRows
open NativeIndexedPayload (index_lt)
open NativeWidths (rowIndex)

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- Arithmetic and register capacity requirements for a single shrinking block. -/
structure FrameLayout.WordLimits (s : FrameLayout) (T : BlockTables K D) (i t : Params)
    (w : ℕ) : Prop where
  grid : GridBounds T.grid w
  room : Room T.grid w T.port s.suffix T.degrees.tail s.n (T.degrees.headD T.port) s.cursor
  registers : ∀ j, Fits w (arguments T.grid i t T.port s.suffix s.shapes T.degrees.tail s.n
    (T.degrees.headD T.port) s.cursor j)
  denominator : T.power * T.resolution ≠ 0
  envelope : Fits w (NativeShape.wordEnvelope (s.work T).arrays (s.nodes T) T.port s.suffix T.degree
    (Fintype.card D) T.resolution T.power ((T.grid.fieldFactor + 1) ^ (T.degrees.tail.length + 1) *
      (s.cursor.widthBound + 1)))
  entryFit : Fits w s.cursor.base
  laneFit : Fits w
    (2 ^ shrinkBits (T.degrees.headD T.port) (laneBits T.port s.suffix T.degrees.tail))
  tagFit : Fits w (2 ^ tagBits T.degree)

namespace Stage

/-- The machine-word requirements of a stage depend only on its public dimensions. -/
abbrev WordLimits (s : Stage T v) (i t : Params) (w : ℕ) := s.layoutArgs.WordLimits T i t w

/-- The stage input intervals are disjoint from its writable workspace. -/
structure Regions (s : Stage T v) (low : ℕ) : Prop where
  base : low ≤ s.cursor.base
  guessEnd : s.cursor.guesses + guessRows T.port s.suffix
    ((T.degrees.headD T.port) :: T.degrees.tail) s.n * 8 ≤ low
  shapeEnd : s.shapes + (T.grid.resolution + 1) * (T.grid.resolution + 1) ≤ low
  indexEnd : s.raw + s.nodes * 2 ^ s.suffix * (2 ^ T.port * Fintype.card D) ≤ low

/-- Physical region endpoints together with the machine-word bounds of a selected block. -/
structure Limits (s : Stage T v) (i t : Params) (w low : ℕ) : Prop
    extends s.WordLimits i t w, s.Regions low

/-- The admitted private input words and shape table accompany the physical and word bounds. -/
structure Prepared (s : Stage T v) (i t : Params) (e : D ≃ Fin (Fintype.card D)) (w low : ℕ)
    (rom : ℕ → ℕ) : Prop extends s.Limits i t w low where
  bounded : ∀ a, s.N.width a ≤ s.cursor.widthBound
  widthFit : ∀ a, Fits w (s.network.width a)
  guesses : s.GuessImage rom
  matched : MatchesGuessTape T.grid (.cons s.step s.after) s.N s.M
    (fun a col => rom (s.cursor.guesses + a.val * 8 + col.val))
  shape : NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound) s.shapes rom
  indices : ∀ v g (a : Fin (2 ^ T.port)) (d : D),
    rom (s.raw + (NativeIndexedPayload.regionNumber v g * (2 ^ T.port * Fintype.card D) +
      (a.val * Fintype.card D + (e d).val))) = ((s.indexed.indices (v, g)).val (a, d)).val

variable {i t : Params} {w low : ℕ} {e : D ≃ Fin (Fintype.card D)} {rom mem : ℕ → ℕ}

/-- Recover the exact shrinking guess and shape table from the preserved prefix. -/
theorem Prepared.read {s : Stage T v} (p : s.Prepared i t e w low rom)
    (kept : ∀ a < low, mem a = rom a) :
    MatchesGuessTape T.grid (.cons s.step s.after) s.N s.M
        (fun a col => mem (s.cursor.guesses + a.val * 8 + col.val)) ∧
      NativeGridAdmission.Holds T.grid.resolution (fun z => (T.grid.shape z).bound)
        s.shapes mem := by
  constructor
  · have eq (a : Fin (guessRows T.port s.suffix
        ((T.degrees.headD T.port) :: T.degrees.tail) s.n))
        (col : Fin 8) : mem (s.cursor.guesses + a.val * 8 + col.val) =
          rom (s.cursor.guesses + a.val * 8 + col.val) := by
        apply kept
        rw [Nat.add_assoc]
        exact (Nat.add_lt_add_left (rowIndex a col) s.cursor.guesses).trans_le p.guessEnd
    simpa only [eq] using p.matched
  · intro b
    exact (kept _ ((Nat.add_lt_add_left (rowIndex (b .ab) (b .cd)) s.shapes).trans_le
      p.shapeEnd)).trans (p.shape b)

/-- The selected inputs are unchanged by writes outside their protected prefix. -/
theorem Prepared.reframe {s : Stage T v} (p : s.Prepared i t e w low rom)
    (kept : ∀ a < low, mem a = rom a) : s.Prepared i t e w low mem := by
  obtain ⟨matched, shape⟩ := p.read kept
  refine ⟨p.toLimits, p.bounded, p.widthFit, p.guesses.of_frame s p.guessEnd kept,
    matched, shape, ?_⟩
  intro b g a d
  exact (kept _ ((Nat.add_lt_add_left (index_lt b g a (e d)) s.raw).trans_le p.indexEnd)).trans
    (p.indices b g a d)

/-- With the initialized graph and current widths, all executable block inputs now hold. -/
theorem Prepared.input {s : Stage T v} (p : s.Prepared i t e w low rom)
    (kept : ∀ a < low, mem a = rom a) (fit : ∀ a, Fits w (mem a))
    (ready : Ready T.grid s.cursor s.shapes s.step s.after s.N s.M mem) :
    s.Input i t e w mem :=
  ⟨p.guesses.of_frame s p.guessEnd kept, ready, p.grid, p.room, ⟨p.registers, fit⟩,
    p.denominator, p.indexEnd.trans p.base,
    (p.reframe kept).indices, p.widthFit, p.envelope⟩

end Stage

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
