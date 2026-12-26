/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionFrame
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedLink

/-!
# Linked and terminal visits of a weighted iteration

A weighted iteration visits a sequence of blocks of fixed tables `BlockTables`. Each visit runs
in one row of registers: the registers of the visit of `NativeDecidingGraph.Block.fullCode`
followed by the two register banks of the graph link
`NativeRoutedBase.code.followedBy (ForbiddenRows.NativeNextLabels.code _)`, whose correctness is
`ForbiddenRows.NativeNextLabels.checked_link`. The last visit runs the visit alone. Every
earlier visit runs it under the link: on acceptance the link installs the next block's graph
from the widths and routes that the visit wrote. On rejection the link is skipped.

The rows are fixed before the memory is chosen. A row stored in memory, together with public
address bounds below a common boundary, runs from the memory whatever the memory holds above
that boundary. This is the `head` of a step of `WordRAM.RegisterLoop.Decision.Chain`.

## Main definitions

* `NativeDecidingGraph.Block.rowSize`, `NativeDecidingGraph.Block.rowFlag`,
  `NativeDecidingGraph.Block.rowState`: the registers of a row, its verdict register and its
  initial state.
* `NativeDecidingGraph.Block.lastCode`, `NativeDecidingGraph.Block.linkedCode`: the programs of
  the last and of an earlier visit.
* `NativeDecidingGraph.Block.LinkRoom`: the address and word bounds of a graph link.
* `NativeDecidingGraph.Block.nextSuffix`, `NativeDecidingGraph.Block.iterationClock`: the link
  target of each row, and the step budget of the iteration.
* `NativeDecidingGraph.Block.RowLimits`, `NativeDecidingGraph.Block.RowReady`: the public bounds
  of a row, and those bounds together with the row stored in memory.
* `NativeDecidingGraph.Block.Schedule`, `NativeDecidingGraph.Block.Starts`: the stored rows of
  the whole iteration, and the incoming graph of its first visit.

## Main results

* `NativeDecidingGraph.Block.loaded_run`: a stored row runs from any memory that agrees with
  the row's memory below the boundary and holds the incoming graph. It returns the decoder's
  verdict and, on acceptance, leaves the visit's `Output` and, for an earlier visit, the
  incoming graph of the next visit.
* `NativeDecidingGraph.Block.LinkRoom.of_limits`: the next visit's `FrameLimits` give the room
  for the graph link into it.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock PortRefresh RefreshNumbering ForbiddenRows
open ForbiddenRows.NativeNextLabels (linkTime routeRegs)

section Rows

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The registers of a row: the registers of a visit followed by the two banks of the
graph link. -/
abbrev rowSize (i t : Params) := registers T i t + (14 + 50)

/-- The verdict register of a row, the verdict register of its visit. -/
abbrev rowFlag (i t : Params) : Fin (rowSize T i t) := (resultReg T i t).castAdd (14 + 50)

/-- The initial state of a row with memory `mem`: the initial state of the visit of frame `f`,
then the link banks. For `next = some suffix` these hold the arguments of the graph link into
a next block with `suffix` lanes after it, whose graph starts at the frontier of `f`. For
`next = none` they are zero. -/
@[expose] def rowState (i t : Params) (f : FrameLayout) (next : Option ℕ) (mem : ℕ → ℕ) :
    Data (rowSize T i t) :=
  (initialState T i t f mem).banks <| match next with
    | none => fun _ => 0
    | some suffix =>
      let n := T.nextBases f.n
      let j := T.degrees.headD T.port
      routeRegs (NativeChildGraph.rawGraph (f.frontier T) (n * 2 ^ j)) n j
        (laneBits T.port suffix T.degrees.tail) (f.work T).arrays.routes.route

/-- In an iteration with `r` final lanes, the lanes after the block of the next visit, for a
visit followed by `k` further visits. The last visit, with `k = 0`, has no next visit. -/
@[expose] def nextSuffix (r : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => some (T.inputLanes r k)

/-- The step budget of an iteration of `k` visits with `r` final lanes whose first visit has
`n` bases, cursor `c` and raw refresh indices at `raw`: each visit's `fullClock`, and
`linkTime + 1` for the graph link of every visit but the last. That bounds the link: it costs
`linkTime + 1` steps after an accepting visit and 2 after a rejecting one, and `2 ≤ linkTime`. -/
@[expose] def iterationClock (i t : Params) (r shapes : ℕ) : (k n : ℕ) → Cursor → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, n, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    fullClock T i t f + (if k = 0 then 0 else linkTime (T.nextBases n)
      (T.degrees.headD T.port) + 1) + iterationClock i t r shapes k (T.nextBases n)
        (f.nextCursor T) (raw + f.indexWords T)

/-- The public bounds of a row stored at `base`, below the boundary `low`: the visit's
`FrameLimits`; the row, the guess words and the raw refresh indices end at or below `low`;
and `low` is at most the cursor's base. The guess and index bounds are stated in the
`T.degrees` form that `tapeAt` reads. -/
structure RowLimits (i t : Params) (w low base : ℕ) (f : FrameLayout) : Prop where
  /-- The public bounds of the visit. -/
  limits : FrameLimits T w f
  /-- The boundary lies at or below the visit's base. -/
  below : low ≤ f.cursor.base
  /-- The row ends below the boundary. -/
  rowEnd : base + rowSize T i t ≤ low
  /-- The guess words of the visit end below the boundary. -/
  guesses : f.cursor.guesses + guessRows T.port f.suffix T.degrees f.n * 8 ≤ low
  /-- The raw refresh indices of the visit end below the boundary. -/
  indices : f.raw + beforeRefresh T.degrees f.n * 2 ^ f.suffix * (2 ^ T.port * Fintype.card D) ≤
    low

/-- The public bounds of a row, and the row's registers stored in memory from `base`. -/
structure RowReady (i t : Params) (w low base : ℕ) (f : FrameLayout) (next : Option ℕ)
    (mem : ℕ → ℕ) : Prop extends RowLimits T i t w low base f where
  /-- The memory holds the registers of the row. -/
  row : ∀ a, mem (base + a.val) = (rowState T i t f next (fun _ => 0)).regs a

/-- The address and word bounds of the graph link after a visit of frame `f`, into a next block
with `suffix` lanes after it: the guess words of the next block's first level end below the
next cursor's base, and that base fits a word. -/
structure LinkRoom (w : ℕ) (f : FrameLayout) (suffix : ℕ) : Prop where
  /-- The guess words of the next block's first level end below the next cursor's base. -/
  guesses : (f.nextCursor T).guesses + bundleCount (T.nextBases f.n) (T.degrees.headD T.port)
    (laneBits T.port suffix T.degrees.tail) * (3 * quarter (2 ^ T.degrees.headD T.port)) * 8 ≤
      (f.nextCursor T).base
  /-- The end of the next block's graph and labels, the next cursor's base, fits a word. -/
  frontier : Fits w (f.nextCursor T).base

/-- The `FrameLimits` of the next visit, into a block with `suffix` lanes after it, give the
room for the graph link into it. -/
theorem LinkRoom.of_limits {w : ℕ} (f : FrameLayout) {suffix raw : ℕ}
    (limits : FrameLimits T w ⟨T.nextBases f.n, suffix, f.nextCursor T, raw, f.shapes⟩) :
    LinkRoom T w f suffix := by
  refine ⟨?_, limits.writer.of_le (FrameLayout.base_le_frontier
    (⟨T.nextBases f.n, suffix, f.nextCursor T, raw, f.shapes⟩ : FrameLayout) T)⟩
  have guesses := limits.guessesEnd
  simp only [FrameLayout.guessWords, guessRows] at guesses
  rw [Nat.add_mul] at guesses
  omega

/-- The rows of an iteration of `k` visits stored from `base`, one after another, along the
frames of the iteration. Each row satisfies `RowReady`. -/
@[expose] def Schedule (i t : Params) (w low r shapes : ℕ) (mem : ℕ → ℕ) :
    (k n base : ℕ) → Cursor → ℕ → Prop
  | 0, _, _, _, _ => True
  | k + 1, n, rowBase, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    RowReady T i t w low rowBase f (nextSuffix T r k) mem ∧
      Schedule i t w low r shapes mem k (T.nextBases n) (rowBase + rowSize T i t)
        (f.nextCursor T) (raw + f.indexWords T)

/-- The incoming graph of the first visit of an iteration of `k` visits. An empty iteration
needs none. The later visits receive their graphs from the links. -/
@[expose] def Starts (r shapes : ℕ) (mem : ℕ → ℕ) (c : Cursor) {n : ℕ} :
    (k : ℕ) → (L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)) → L.Network K → Prop
  | 0, _, _ => True
  | k + 1, L, N => Root T.grid c shapes T.port (T.inputLanes r k) n mem T.degrees L N

private theorem row_state (i t : Params) (f : FrameLayout) (next : Option ℕ) (mem : ℕ → ℕ) :
    rowState T i t f next mem = ⟨(rowState T i t f next (fun _ => 0)).regs, mem⟩ := by
  cases next <;> rfl

namespace RowReady

variable {T} {i t : Params} {w low base : ℕ} {f : FrameLayout} {next : Option ℕ}
  {initial mem : ℕ → ℕ} (row : RowReady T i t w low base f next initial)
  (frame : ∀ a < low, mem a = initial a)

include row frame in
/-- After any change to memory at or above the boundary, the stored row and the memory form
the initial state of the row. -/
private theorem loaded : (⟨fun a => mem (base + a.val), mem⟩ : Data (rowSize T i t)) =
    rowState T i t f next mem := by
  rw [row_state]
  refine Data.ext ?_ rfl
  funext a
  exact (frame _ ((Nat.add_lt_add_left a.isLt base).trans_le row.rowEnd)).trans (row.row a)

include row frame in
/-- After any change to memory at or above the boundary, the visit reads the same tapes. -/
private theorem tape (e : D ≃ Fin (Fintype.card D)) : tapeAt T e f mem = tapeAt T e f initial := by
  refine Prod.ext (funext fun j => funext fun col => ?_) (funext fun x => funext fun edge => ?_)
  · apply frame
    have endAt := row.guesses
    omega
  · apply frame
    let v : Fin (beforeRefresh T.degrees f.n * 2 ^ f.suffix) :=
      NativeIndexedPayload.regionNumber x.1 x.2
    let a := BundlePlan.NativeRegionAdmission.arcOrder e edge
    have endAt := row.indices
    have bound := (Nat.succ_mul ..) ▸ Nat.mul_le_mul_right (2 ^ T.port * Fintype.card D) v.isLt
    change f.raw + v.val * (2 ^ T.port * Fintype.card D) + a.val < low
    omega

include row frame in
/-- If every memory word fits, so does the initial state of the row. -/
private theorem bounded (fit : ∀ addr, Fits w (mem addr)) : (rowState T i t f next mem).Bounded w :=
  row.loaded frame ▸ ⟨fun a => fit (base + a.val), fit⟩

include row frame in
/-- If every memory word fits and the memory holds the incoming graph, the visit meets its
`Entry` bounds. -/
private theorem entry
    {A : Level f.n (2 ^ T.degrees.headD T.port) (laneBits T.port f.suffix T.degrees)}
    (N : A.Network K)
    (root : Root T.grid f.cursor f.shapes T.port f.suffix f.n mem T.degrees A N)
    (fit : ∀ addr, Fits w (mem addr)) : Entry T i t w f A N mem := by
  have small := (row.bounded frame fit).1
  refine ⟨row.limits, root, fun a => ?_, fit⟩
  exact ((Data.banks_fits_iff _ _).1 ((Data.banks_fits_iff _ _).1
    ((Data.banks_fits_iff _ _).1 small).1).1).1 a

end RowReady

/-- The program of the last visit: the visit in the low registers of a row. -/
def lastCode (e : D ≃ Fin (Fintype.card D)) {i t : Params}
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :
    Code .exact (rowSize T i t) :=
  (fullCode T e shrink).rename (Fin.castAdd (14 + 50))

/-- The program of an earlier visit: the visit, followed on acceptance by the graph link
`NativeRoutedBase.code.followedBy (ForbiddenRows.NativeNextLabels.code _)` into a next block of
first degree `2 ^ T.degrees.headD T.port`. Its correctness is
`ForbiddenRows.NativeNextLabels.checked_link`. -/
def linkedCode (e : D ≃ Fin (Fintype.card D)) {i t : Params}
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :
    Code .exact (rowSize T i t) :=
  CheckedChoice.writer (fullCode T e shrink) (resultReg T i t)
    (NativeRoutedBase.code.followedBy (NativeNextLabels.code (T.degrees.headD T.port)))
    (Fin.castAdd 50 (0 : Fin 14))

end Rows

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
  (e : D ≃ Fin (Fintype.card D))

/-- The last visit returns the verdict of the block's decoder on its tapes and keeps memory
below the base. On acceptance it leaves its `Output`. -/
private theorem last_run (v : T.Valid) {i t : Params}
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : Decides i t shrink T.degrees.tail) (f : FrameLayout) (w : ℕ)
    {A : Level f.n (2 ^ T.degrees.headD T.port) (laneBits T.port f.suffix T.degrees)}
    (N : A.Network K)
    {I : Type} {F : I → Level (T.nextBases f.n) (2 ^ T.degrees.headD T.port) f.suffix}
    {M : (k : I) → (F k).Network K} {paths : (k : I) →
      BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees A (F k)}
    {decoder : SelectionDecoder (T.SelectionTape f.n f.suffix) I}
    (decision : T.BlockDecision v N I F M paths decoder) (mem : ℕ → ℕ)
    (entry : Entry T i t w f A N mem) :
    let choice := decoder.read (tapeAt T e f mem)
    ∃ z, ExecWithin w (lastCode T e shrink) (rowState T i t f none mem) z (fullClock T i t f) ∧
      z.regs (rowFlag T i t) = choice.isSome.toNat ∧ (∀ b < f.cursor.base, z.mem b = mem b) ∧
      ∀ k, choice = some k → Output T e v f (paths k) N (M k) mem z.mem := by
  intro choice
  obtain ⟨y, run, bit, old, image⟩ := run_decision T v e machine f w N decision mem entry
  refine ⟨y.banks fun _ => 0, run.banks_left _, ?_, old, image⟩
  simp only [rowFlag, Data.banks, Fin.addCases_left]
  exact bit

/-- An earlier visit returns the verdict of the block's decoder on its tapes and keeps memory
below the base. On acceptance it installs the incoming graph of the next visit at the next
cursor, and the memory below the frontier is that of the visit's `Output`. The link costs at
most `linkTime + 1` steps beyond the visit's `fullClock`: `linkTime + 1` on acceptance and 2,
with `2 ≤ linkTime`, on rejection. -/
private theorem linked_run (v : T.Valid) {i t : Params}
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : Decides i t shrink T.degrees.tail) (n suffix : ℕ) (c : Cursor) (raw shapes w : ℕ)
    {A : Level n (2 ^ T.degrees.headD T.port)
      (laneBits T.port (laneBits T.port suffix T.degrees) T.degrees)}
    (N : A.Network K) {I : Type}
    {F : I → Level (T.nextBases n) (2 ^ T.degrees.headD T.port)
      (laneBits T.port suffix T.degrees)}
    {M : (k : I) → (F k).Network K} {paths : (k : I) →
      BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees A (F k)}
    {decoder : SelectionDecoder (T.SelectionTape n (laneBits T.port suffix T.degrees)) I}
    (decision : T.BlockDecision v N I F M paths decoder) (mem : ℕ → ℕ) :
    let f : FrameLayout := ⟨n, laneBits T.port suffix T.degrees, c, raw, shapes⟩
    let choice := decoder.read (tapeAt T e f mem)
    Entry T i t w f A N mem → LinkRoom T w f suffix →
    ∃ z, ExecWithin w (linkedCode T e shrink) (rowState T i t f (some suffix) mem) z
        (fullClock T i t f + (linkTime (T.nextBases n) (T.degrees.headD T.port) + 1)) ∧
      z.regs (rowFlag T i t) = choice.isSome.toNat ∧ (∀ b < c.base, z.mem b = mem b) ∧
      ∀ k, choice = some k →
        Root T.grid (f.nextCursor T) shapes T.port suffix (T.nextBases n) z.mem T.degrees
          (F k) (M k) ∧
        ∃ prior, Output T e v f (paths k) N (M k) mem prior ∧
          ∀ addr < f.frontier T, z.mem addr = prior addr := by
  cases T with
  | mk ds port graph slot₀ slots grid resolution power table rate charge portRate portCharge =>
  cases ds with
  | nil => exact (v.degrees_ne_nil rfl).elim
  | cons j js =>
  let T : BlockTables K D := ⟨j :: js, port, graph, slot₀, slots, grid, resolution, power,
    table, rate, charge, portRate, portCharge⟩
  intro f choice entry space
  obtain ⟨y, run, bit, frame, image⟩ := run_decision T v e machine f w N decision mem entry
  choose next possible using fun k => source_exists (out := 2 ^ js.headD port) (F k)
  let src := fun k => (possible k).some
  have prior : c.base ≤ f.frontier T := f.base_le_frontier T
  obtain ⟨_, _, _, input⟩ := entry.root
  obtain ⟨z, built, verdict, -, kept, ready⟩ := NativeNextLabels.checked_link
    (r := laneBits port suffix js) (wb := (f.work T).arrays.widths.width)
    (rb := (f.work T).arrays.routes.route) (base := f.frontier T) src (fun k => (M k).width)
    run (resultReg T i t) choice bit (Nat.le_add_right ..) le_rfl space.frontier
    (fun k hk => ⟨(image k hk).2.1, (image k hk).2.2.1⟩)
  have budget : (if choice.isSome then linkTime (T.nextBases n) j + 1 else 2) ≤
      linkTime (T.nextBases n) j + 1 := by
    unfold linkTime
    split <;> omega
  have old (b : ℕ) (hb : b < c.base) : z.mem b = mem b := (kept b (hb.trans_le prior)).trans
    (frame b hb)
  refine ⟨z, built.mono (Nat.add_le_add_left budget _), verdict, old, fun k hk => ?_⟩
  obtain ⟨allocated, held, -, widths, -⟩ := ready k hk
  obtain ⟨_, _, _, sel, _⟩ := image k hk
  have up := f.frontier_le_nextCursor T
  exact ⟨⟨_, next k, src k, allocated, held, (Nat.le_add_right ..).trans up, widths,
    fun b => (Nat.le_succ _).trans (sel.growth c.widthBound input.bounded b), space.guesses,
    (input.shapesEnd.trans prior).trans up, input.shapesAt.of_frame input.shapesEnd old⟩, y.mem,
    image k hk, kept⟩

/-- A row stored at `base`, for a visit followed by `k` further visits, runs from any memory
`mem` that agrees below the boundary `low` with the memory `initial` holding the row, holds the
incoming graph and has every word fitting. The last visit, with `k = 0`, runs `lastCode` in the
visit's `fullClock`. An earlier one runs `linkedCode` in at most `linkTime + 1` further steps.
The run returns the decoder's verdict on the tapes of `initial`, keeps memory below the cursor's
base and below `low`, and keeps every word fitting. On acceptance it leaves the incoming graph
of the next visit at the next cursor, and below the frontier the memory of the visit's
`Output`. The run is the `head` of a step of `WordRAM.RegisterLoop.Decision.Chain`. -/
theorem loaded_run (v : T.Valid) {i t : Params}
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : Decides i t shrink T.degrees.tail) (k n r shapes raw base low w : ℕ) (c : Cursor)
    {A : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r (k + 1))} (N : A.Network K)
    {I : Type} {F : I → Level (T.nextBases n) (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {M : (j : I) → (F j).Network K}
    {paths : (j : I) → BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees A (F j)}
    {decoder : SelectionDecoder (T.SelectionTape n (T.inputLanes r k)) I}
    (decision : T.BlockDecision v N I F M paths decoder) (initial mem : ℕ → ℕ) :
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    let choice := decoder.read (tapeAt T e f initial)
    RowReady T i t w low base f (nextSuffix T r k) initial →
    (∀ next, nextSuffix T r k = some next → LinkRoom T w f next) →
    Starts T r shapes mem c (k + 1) A N → (∀ addr, Fits w (mem addr)) →
    (∀ addr < low, mem addr = initial addr) →
    ∃ y, ExecWithin w (if k = 0 then lastCode T e shrink else linkedCode T e shrink)
        (⟨fun a => mem (base + a.val), mem⟩ : Data (rowSize T i t)) y
        (fullClock T i t f + (if k = 0 then 0 else linkTime (T.nextBases n)
          (T.degrees.headD T.port) + 1)) ∧ y.regs (rowFlag T i t) = choice.isSome.toNat ∧
      (∀ addr < c.base, y.mem addr = mem addr) ∧
      (∀ addr < low, y.mem addr = initial addr) ∧ (∀ addr, Fits w (y.mem addr)) ∧
      ∀ j, choice = some j →
        Starts T r shapes y.mem (f.nextCursor T) k (F j) (M j) ∧
        ∃ prior, Output T e v f (paths j) N (M j) mem prior ∧
          ∀ addr < f.frontier T, y.mem addr = prior addr := by
  intro f choice row space start fit frame
  have entry := row.entry frame N start fit
  have tape := row.tape frame e
  have small := row.bounded frame fit
  have load := row.loaded frame
  have kept {y : ℕ → ℕ} (old : ∀ addr < c.base, y addr = mem addr) :
      ∀ addr < low, y addr = initial addr := fun addr ha =>
    (old addr (ha.trans_le row.below)).trans (frame addr ha)
  cases k with
  | zero =>
    obtain ⟨y, run, bit, old, output⟩ := last_run T e v machine f w N decision mem entry
    rw [tape] at bit
    exact ⟨y, by simpa only [ite_true, Nat.add_zero] using load.symm ▸ run,
      bit, old, kept old, (run.bounded small).2, fun j hit =>
        ⟨trivial, y.mem, output j ((congrArg decoder.read tape).trans hit), fun _ _ => rfl⟩⟩
  | succ k =>
    obtain ⟨y, run, bit, old, ready⟩ := linked_run T e v machine n (T.inputLanes r k) c raw
      shapes w N decision mem entry (space _ rfl)
    change y.regs (rowFlag T i t) = (decoder.read (tapeAt T e f mem)).isSome.toNat at bit
    rw [tape] at bit
    refine ⟨y, ?_, bit, old, kept old, (run.bounded small).2,
      fun j hit => ready j ((congrArg decoder.read tape).trans hit)⟩
    simpa only [Nat.succ_ne_zero, ↓reduceIte] using load.symm ▸ run

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
