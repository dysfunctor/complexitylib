/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRestoredDecision
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryWeightedBlock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Public register image for a deciding compressor block

All three register banks and both tape address maps are determined by the frame and the tables.
The frame reads the same charged shrinking words and refresh indices used by the weighted family.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock PortRefresh RotationMap
open RefreshNumbering BundlePlan BundlePlan.NativeRegionAdmission

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

/-- Incoming graph, widths, and shapes required by the first physical shrinking scan. -/
def Root {K : Type} (S : ShrinkGrid K) (c : Cursor) (shapes p r n : ℕ) (mem : ℕ → ℕ) :
    (ds : List ℕ) → (A : Level n (2 ^ ds.headD p) (laneBits p r ds)) → A.Network K → Prop
  | [], _, _ => False
  | j :: js, A, N =>
    ∃ (F : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD p) (laneBits p r js))
      (source : ShrinkVertexStep A F), Inputs S c source N shapes mem

variable (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D))

abbrev registers (i t : Params) := size i t T.degrees.tail + 114 + 93
abbrev resultReg (i t : Params) : Fin (registers T i t) :=
  ((flag i t T.degrees.tail).castAdd 114).castAdd 93

def fullCode {i t : Params} (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :
    Code .exact (registers T i t) :=
  let check := RefreshNumbering.NativeGraphAdmission.guarded
    (shrink T.port (T.degrees.headD T.port) T.degrees.tail) (flag i t T.degrees.tail)
    T.port T.resolution (fun z => (T.table z).bound)
  NativeCheckedWriter.code check ((flag i t T.degrees.tail).castAdd 114)
    (NativePortTables.handoffCode T.graph T.slots e) writerZero

def middleBound (f : FrameLayout) := (T.grid.fieldFactor + 1) ^ T.degrees.length *
  (f.cursor.widthBound + 1)

def initialState (i t : Params) (f : FrameLayout) (mem : ℕ → ℕ) : Data (registers T i t) :=
  let x : Data (size i t T.degrees.tail) := ⟨args T.grid i t T.port f.suffix f.shapes
    T.degrees.tail f.n (T.degrees.headD T.port) f.cursor, mem⟩
  let a := f.arena T
  let n := f.nodes T
  let scan := RefreshNumbering.NativeGraphAdmission.initial (refreshArrays a) n T.port f.suffix
    T.resolution T.power T.degree T.portCharge (Fintype.card D) (middleBound T f) f.raw
    (refreshCopies a n f.suffix) (refreshDemands a n f.suffix) T.portRate mem
  NativeOrdered.banks (NativeOrdered.banks x scan.regs) (f.refreshWords T)

def tapeAt (f : FrameLayout) (mem : ℕ → ℕ) : T.SelectionTape f.n f.suffix :=
  (NativeCheckedTape.words (guessRows T.port f.suffix T.degrees f.n) f.cursor.guesses mem,
    RefreshNumbering.NativeGraphAdmission.rawWords (beforeRefresh T.degrees f.n) T.port f.suffix
      e f.raw mem)

def fullClock (i t : Params) (f : FrameLayout) :=
  ticks i t T.port f.suffix T.degrees.tail f.n (T.degrees.headD T.port) +
    (RefreshNumbering.NativeGraphAdmission.time (f.nodes T) T.port f.suffix T.resolution
      (Fintype.card D) + 3) +
      (refreshTime T.port T.degree (Fintype.card D) (f.nodes T) f.suffix + 3)

/-- Numeric bounds fixed before reading a block's candidate words. -/
structure FrameLimits (w : ℕ) (f : FrameLayout) : Prop where
  grid : GridBounds T.grid w
  room : Room T.grid w T.port f.suffix T.degrees.tail f.n (T.degrees.headD T.port) f.cursor
  guessesEnd : f.cursor.guesses + guessRows T.port f.suffix T.degrees f.n * 8 ≤ f.cursor.base
  rawEnd : f.raw + f.nodes T * 2 ^ f.suffix * (2 ^ T.port * Fintype.card D) ≤ f.cursor.base
  denominator : T.power * T.resolution ≠ 0
  scan : RefreshRoom w (f.nodes T) T.port f.suffix (Fintype.card D) T.degree T.resolution
    T.power T.portCharge (middleBound T f) f.raw (Finset.univ.sup fun z => (T.table z).bound)
    T.portRate (f.arena T)
  writer : Fits w (NativeShape.wordEnvelope (f.work T).arrays (f.nodes T) T.port f.suffix
    T.degree (Fintype.card D) T.resolution T.power (middleBound T f))
  fields : Fits w (T.fieldGrowth * (f.cursor.widthBound + 1))

/-- The live entry adds the input graph and the bounded register and memory image. -/
structure Entry (i t : Params) (w : ℕ) (f : FrameLayout)
    (A : Level f.n T.degree (laneBits T.port f.suffix T.degrees)) (N : A.Network K)
    (mem : ℕ → ℕ) : Prop extends FrameLimits T w f where
  root : Root T.grid f.cursor f.shapes T.port f.suffix f.n mem T.degrees A N
  bounded : (⟨args T.grid i t T.port f.suffix f.shapes T.degrees.tail f.n (T.degrees.headD T.port)
    f.cursor, mem⟩ : Data _).Bounded w

/-- The decoded network occupies the public output arrays, and the selected terms and shrinking
records are available in the same physical memory. -/
def Output (v : T.Valid) (f : FrameLayout)
    {A : Level f.n T.degree (laneBits T.port f.suffix T.degrees)}
    {F : Level (T.nextBases f.n) T.degree f.suffix}
    (path : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees A F)
    (N : A.Network K) (M : F.Network K) (before mem : ℕ → ℕ) : Prop :=
  let work := f.work T
  NativePortTables.Stored T.graph T.slots e work.arrays mem ∧
    (∀ a, mem (work.arrays.widths.width + (arcNumber _ _ _ a).val) = M.width a) ∧
    (∀ a, mem (work.arrays.routes.route + (arcNumber _ _ _ a).val) =
      (arcNumber _ _ _ (F.route a)).val) ∧
    ∃ chosen : T.BlockSelection v path N M, chosen.words T = tapeAt T e f before ∧
      NativeWidths.Selected chosen.term e work.arrays.widths mem ∧
      (∀ a, mem ((f.arena T).widths + (arcNumber _ _ _ a).val) = chosen.middle.width a) ∧
      (∀ a, mem ((f.arena T).routes + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ (path.middle.route a)).val) ∧
      Retained T.grid path.shrinking N chosen.middle f.cursor mem

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
