/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop

import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWidthTable
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# A selected block of the iterated network

The public allocation and register row depend only on the block dimensions and the cursor.
The selected term determines which private words the pass reads and which physical network
and shrinking records it must leave in memory.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep BitString PortRefresh RotationMap
open RefreshNumbering

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- Addresses of the refreshed network and the auxiliary data needed to start its writer. -/
structure RefreshWorkspace where
  arrays : NativeHandoff.Arrays
  maxima : ℕ
  inputs : NativeIndexedPayload.Sources

/-- Allocate all refresh arrays directly after the terminal routes. -/
def workspace (a : Arena) (n port suffix restored edges raw : ℕ) : RefreshWorkspace :=
  let out := 2 ^ port
  let wt := a.routes + n * out * 2 ^ (port + suffix)
  let rt := wt + out * restored
  let maxima := rt + out * restored
  let regions := n * 2 ^ suffix
  let copies := maxima + regions
  let hdr := copies + regions
  let pay := hdr + 2 * regions
  let width := pay + regions * (out * edges)
  let route := width + n * out * restored * 2 ^ suffix
  ⟨⟨⟨a.widths, wt, hdr, pay, width⟩, ⟨a.routes, rt, route⟩⟩, maxima, copies, raw⟩

/-- The physical history and the admitted port term chosen for one block of the fixed tables. -/
structure Stage (T : BlockTables K D) (v : T.Valid) where
  n : ℕ
  suffix : ℕ
  cursor : Cursor
  raw : ℕ
  shapes : ℕ
  A : Level n T.degree (shrinkBits (T.degrees.headD T.port) (laneBits T.port suffix T.degrees.tail))
  B : Level (n * 2 ^ tagBits T.degree) (2 ^ T.degrees.tail.headD T.port)
    (laneBits T.port suffix T.degrees.tail)
  Z : Level (beforeRefresh T.degrees.tail (n * 2 ^ tagBits T.degree)) (2 ^ T.port) (T.port + suffix)
  step : ShrinkVertexStep A B
  after : ShrinkVertexHistory T.port suffix T.degrees.tail B Z
  N : A.Network K
  M : Z.Network K
  tape : PayloadTape (guessRows T.port suffix ((T.degrees.headD T.port) :: T.degrees.tail) n)
  matched : MatchesGuessTape T.grid (.cons step after) N M tape
  term : (plan Z M).PortTerm (G := T.graph) (K := K)
  indexed : term.IndexedPayload T.degree T.resolution T.power T.portRate T.portCharge

/-- The numerical state needed to generate one public register row. -/
structure FrameLayout where
  n : ℕ
  suffix : ℕ
  cursor : Cursor
  raw : ℕ
  shapes : ℕ

namespace FrameLayout

variable (x : FrameLayout) (T : BlockTables K D)

/-- Base vertices at the last shrinking step, before refresh. -/
def nodes := beforeRefresh T.degrees.tail (x.n * 2 ^ tagBits T.degree)

def arena := finalArena T.grid T.port x.suffix T.degrees.tail x.n (T.degrees.headD T.port) x.cursor

def work := workspace (x.arena T) (x.nodes T) T.port x.suffix T.degree (Fintype.card D) x.raw

/-- Shrinking register bank for the successive degrees. -/
def shrinkWords (i t : Params) := arguments T.grid i t T.port x.suffix x.shapes T.degrees.tail
  x.n (T.degrees.headD T.port) x.cursor

/-- Register bank of the public refresh and indexed payload programs. -/
def refreshWords : Fin 93 → ℕ :=
  let w := x.work T
  (NativePortTables.handoffInitial w.arrays w.maxima w.inputs (x.nodes T) T.port x.suffix
    T.degree (Fintype.card D) T.resolution T.power (T.slots (.inl ())).val (fun _ => 0)).regs

/-- Register words shared by every selection having these public dimensions and cursor. -/
def words (i t : Params) : Fin (registers i t T.degrees.tail + 93) → ℕ :=
  Fin.append (x.shrinkWords T i t) (x.refreshWords T)

end FrameLayout

namespace Stage

variable {T : BlockTables K D} {v : T.Valid} (s : Stage T v)

def layoutArgs : FrameLayout := ⟨s.n, s.suffix, s.cursor, s.raw, s.shapes⟩

def nodes := s.layoutArgs.nodes T

def arena := s.layoutArgs.arena T

def work := s.layoutArgs.work T

def words (i t : Params) := s.layoutArgs.words T i t

def cost (i t : Params) := blockTime i t T.port T.degree (Fintype.card D) s.suffix
  T.degrees.tail s.n (T.degrees.headD T.port)

def graph := s.Z.refresh T.graph v.portOrder v.loopless T.slots

noncomputable def network := termNetwork s.Z s.M v.portOrder v.loopless T.slots s.term

/-- The actual shrinking tape occupies its eight-column physical input interval. -/
def GuessImage (mem : ℕ → ℕ) : Prop :=
  ∀ i col, mem (s.cursor.guesses + i.val * 8 + col.val) = s.tape i col

theorem GuessImage.of_frame {mem next : ℕ → ℕ} (image : s.GuessImage mem)
    {endAt : ℕ} (cap : s.cursor.guesses + guessRows T.port s.suffix
      ((T.degrees.headD T.port) :: T.degrees.tail) s.n * 8 ≤ endAt)
    (keep : ∀ addr < endAt, next addr = mem addr) : s.GuessImage next := by
  intro i col
  have hi := i.isLt
  have hc := col.isLt
  exact (keep _ (by omega)).trans (image i col)

/-- Conditions on the actual words read by a selected block and its public word-size bounds. -/
structure Input (i t : Params) (edgeNumbers : D ≃ Fin (Fintype.card D)) (w : ℕ)
    (mem : ℕ → ℕ) : Prop where
  guesses : s.GuessImage mem
  ready : Ready T.grid s.cursor s.shapes s.step s.after s.N s.M mem
  grid : GridBounds T.grid w
  room : Room T.grid w T.port s.suffix T.degrees.tail s.n (T.degrees.headD T.port) s.cursor
  fits : (⟨arguments T.grid i t T.port s.suffix s.shapes T.degrees.tail s.n
    (T.degrees.headD T.port) s.cursor, mem⟩ : Data _).Bounded w
  denominator : T.power * T.resolution ≠ 0
  rawEnd : s.raw + s.nodes * 2 ^ s.suffix * (2 ^ T.port * Fintype.card D) ≤ s.cursor.base
  indices : ∀ v g (a : Fin (2 ^ T.port)) (e : D),
    mem (s.raw + (NativeIndexedPayload.regionNumber v g * (2 ^ T.port * Fintype.card D) +
      (a.val * Fintype.card D + (edgeNumbers e).val))) = ((s.indexed.indices (v, g)).val (a, e)).val
  widthFit : ∀ a, Fits w (s.network.width a)
  envelope : Fits w (NativeShape.wordEnvelope s.work.arrays s.nodes T.port s.suffix T.degree
    (Fintype.card D) T.resolution T.power ((T.grid.fieldFactor + 1) ^ (T.degrees.tail.length + 1) *
      (s.cursor.widthBound + 1)))

/-- Complete selected output of the native shrinking and refresh pass. -/
structure Output (edgeNumbers : D ≃ Fin (Fintype.card D)) (before mem : ℕ → ℕ) : Prop where
  templates : NativePortTables.Stored T.graph T.slots edgeNumbers s.work.arrays mem
  selected : NativeWidths.Selected s.term edgeNumbers s.work.arrays.widths mem
  widths : ∀ a, mem (s.work.arrays.widths.width + (arcNumber _ _ _ a).val) = s.network.width a
  routes : ∀ a, mem (s.work.arrays.routes.route + (arcNumber _ _ _ a).val) =
    (arcNumber _ _ _ (s.graph.route a)).val
  terminalWidths : ∀ a, mem (s.arena.widths + (arcNumber _ _ _ a).val) = s.M.width a
  terminalRoutes : ∀ a, mem (s.arena.routes + (arcNumber _ _ _ a).val) =
    (arcNumber _ _ _ (s.Z.route a)).val
  frame : ∀ a < s.cursor.base, mem a = before a
  history : Retained T.grid (.cons s.step s.after) s.N s.M s.cursor mem
  routing : RoutesRetained T.grid (.cons s.step s.after) s.cursor mem
  guessEnd : s.cursor.guesses + guessRows T.port s.suffix
    ((T.degrees.headD T.port) :: T.degrees.tail) s.n * 8 ≤ s.cursor.base
  guesses : s.GuessImage mem

/-- The program and both register budgets work for every stage of the iterated tables. -/
theorem exists_code (T : BlockTables K D) (v : T.Valid) (edgeNumbers : D ≃ Fin (Fintype.card D)) :
    ∃ (i t : Params) (p : Code .exact (registers i t T.degrees.tail + 93)),
      ∀ (s : Stage T v) (w : ℕ) (mem : ℕ → ℕ), s.Input i t edgeNumbers w mem →
        ∃ y, ExecWithin w p ⟨s.words i t, mem⟩ y (s.cost i t) ∧ s.Output edgeNumbers mem y.mem := by
  obtain ⟨i, t, p, run⟩ := exists_refresh_program
  refine ⟨i, t, p T.graph T.slots edgeNumbers (T.degrees.headD T.port) T.degrees.tail, ?_⟩
  intro s w mem h
  obtain ⟨y, exec, tmpl, sel, widths, routes, oldW, oldR, frame, records, routing⟩ :=
    run T.grid w T.port s.suffix s.shapes T.degrees.tail s.cursor s.step s.after s.N s.M mem
      T.graph v.portOrder v.loopless T.slots edgeNumbers s.term s.indexed
      h.ready h.grid h.room h.fits h.denominator h.rawEnd h.indices h.widthFit h.envelope
  exact ⟨y, exec, tmpl, sel, widths, routes, oldW, oldR, frame, records, routing,
    h.ready.guessesEnd,
    h.guesses.of_frame s h.ready.guessesEnd frame⟩

end Stage

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
