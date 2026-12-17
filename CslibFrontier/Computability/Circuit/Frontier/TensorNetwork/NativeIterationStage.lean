/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockOutput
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

end FrameLayout

namespace Stage

variable {T : BlockTables K D} {v : T.Valid} (s : Stage T v)

def layoutArgs : FrameLayout := ⟨s.n, s.suffix, s.cursor, s.raw, s.shapes⟩

def nodes := s.layoutArgs.nodes T

def work := s.layoutArgs.work T

def graph := s.Z.refresh T.graph v.portOrder v.loopless T.slots

noncomputable def network := termNetwork s.Z s.M v.portOrder v.loopless T.slots s.term

end Stage

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
