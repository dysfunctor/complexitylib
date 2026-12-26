/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionVisit
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionReadback
public import CslibFrontier.Computability.WordRAM.RegisterDecision

/-!
# Deciding a whole weighted iteration with one register program

A weighted iteration visits a sequence of blocks of fixed tables `BlockTables`. Its rows are
stored in memory one after another (`NativeDecidingGraph.Block.Schedule`), and the table driver
`WordRAM.RegisterLoop.Decision.code` runs them until a visit rejects or the rows run out. Each
row runs the visit of `NativeDecidingGraph.Block.loaded_run`; an accepted earlier visit installs
the graph that the next visit reads.

The driver's verdict is the iteration decoder's verdict on the two private tapes read by
`NativeBlock.readTape` from the guess array at the cursor and the refresh index array at `raw`.
Visit by visit, these flat arrays are exactly the tapes the visits read at the cursors of their
frames. On acceptance the final memory still holds the shrinking rows of every visited block.

With at least one base vertex and a position divisor of at least two, which valid tables
supply, the step budget of the iteration is linear in the number of input positions.

## Main definitions

* `NativeDecidingGraph.Block.IterationRetained`: the final memory holds the shrinking rows of
  every block of an iteration history, each block's output feeding the next block.
* `NativeDecidingGraph.Block.RootTables`: a predicate holds at every address of the six public
  arrays read when the first visit starts.
* `NativeDecidingGraph.Block.visitUnit`: the steps charged per input position for one visit.

## Main results

* `NativeDecidingGraph.Block.iteration_exec_retained`: the table driver returns the iteration
  decoder's verdict, keeps memory below the boundary, and on acceptance leaves
  `IterationRetained`.
* `NativeDecidingGraph.Block.iterationClock_le`: with at least one base vertex and a position
  divisor of at least two, the iteration's step budget plus the driver's overhead per row is at
  most the number of input positions times `visitUnit`.
* `NativeDecidingGraph.Block.Starts.of_frame`, `NativeDecidingGraph.Block.Schedule.of_frame`: the
  incoming graph and the stored rows survive writes that avoid their addresses.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock
open ForbiddenRows.NativeNextLabels (linkTime linkTime_le)

section Layout

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The predicate `P` holds at every address of the six public arrays read when a visit starts
on `n` bases of degree `degree` with `bits` lanes: the four graph arrays and the width table at
the cursor `c`, and the shape table at `shapes`. -/
structure RootTables (P : ℕ → Prop) (c : Cursor) (shapes n degree bits resolution : ℕ) : Prop where
  /-- The colors of the bases. -/
  colors : ∀ a : Fin n, P (c.graph.colors + a.val)
  /-- The offsets of the bases. -/
  offsets : ∀ a : Fin n, P (c.graph.offsets + a.val)
  /-- The targets of the darts. -/
  targets : ∀ a : Fin n, ∀ b : Fin degree, P (c.graph.targets + (a.val * degree + b.val))
  /-- The lane shifts of the darts. -/
  shifts : ∀ a : Fin n, ∀ b : Fin degree, P (c.graph.shifts + (a.val * degree + b.val))
  /-- The incoming widths, by arc number. -/
  widths : ∀ a : Fin (n * degree * 2 ^ bits), P (c.widths + a.val)
  /-- The shape table. -/
  grid : ∀ a b : Fin (resolution + 1), P (shapes + (a.val * (resolution + 1) + b.val))

private theorem root_frame {K : Type} (S : ShrinkGrid K) (c : Cursor) (shapes p suffix n : ℕ)
    (ds : List ℕ) {A : Level n (2 ^ ds.headD p) (laneBits p suffix ds)} (N : A.Network K)
    {mem mem' : ℕ → ℕ} {P : ℕ → Prop} (eq : ∀ a, P a → mem' a = mem a)
    (tables : RootTables P c shapes n (2 ^ ds.headD p) (laneBits p suffix ds) S.resolution)
    (root : Root S c shapes p suffix n mem ds A N) : Root S c shapes p suffix n mem' ds A N := by
  cases ds with
  | nil => exact root
  | cons j js =>
    obtain ⟨out, F, step, old⟩ := root
    refine ⟨out, F, step, old.allocated, ⟨?_, ?_, ?_, ?_⟩, old.widthEnd, ?_, old.bounded,
      old.guessesEnd, old.shapesEnd, ?_⟩
    · exact fun a => (eq _ (tables.colors a)).trans (old.holds.color a)
    · exact fun a => (eq _ (tables.offsets a)).trans (old.holds.offset a)
    · exact fun a b => (eq _ (tables.targets a b)).trans (old.holds.target a b)
    · exact fun a b => (eq _ (tables.shifts a b)).trans (old.holds.shift a b)
    · exact fun e => (eq _ (tables.widths (arcNumber _ _ _ e))).trans (old.widthAt e)
    · exact fun z => (eq _ (tables.grid (z .ab) (z .cd))).trans (old.shapesAt z)

/-- The incoming graph of the first visit survives any change of memory that keeps every
address of its six public arrays. -/
theorem Starts.of_frame {T : BlockTables K D} {mem mem' : ℕ → ℕ} {P : ℕ → Prop}
    {r shapes n depth : ℕ} {c : Cursor}
    {A : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : A.Network K}
    (start : Starts T r shapes mem c depth A N) (eq : ∀ a, P a → mem' a = mem a)
    (tables : RootTables P c shapes n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)
      T.grid.resolution) :
    Starts T r shapes mem' c depth A N := by
  cases depth with
  | zero => trivial
  | succ k =>
    exact root_frame T.grid c shapes T.port (T.inputLanes r k) n T.degrees N eq tables start

/-- The stored rows of an iteration survive any change of memory that keeps the rows. -/
theorem Schedule.of_frame {T : BlockTables K D} {i t : Params} {mem mem' : ℕ → ℕ}
    {r shapes w low depth n base raw : ℕ} {c : Cursor}
    (schedule : Schedule T i t w low r shapes mem depth n base c raw)
    (eq : ∀ a, base ≤ a → a < base + rowSize T i t * depth → mem' a = mem a) :
    Schedule T i t w low r shapes mem' depth n base c raw := by
  induction depth generalizing base n raw c with
  | zero => trivial
  | succ k ih =>
    obtain ⟨row, tail⟩ := schedule
    rw [Nat.mul_succ] at eq
    refine ⟨{ row with row := fun a => (eq _ (Nat.le_add_right ..) ?_).trans (row.row a) },
      ih tail ?_⟩
    · omega
    · intro a lo hi
      apply eq <;> omega

/-- The steps charged per input position for one visit: the visit's `unitClock`, the graph link
of one base, and the table driver's overhead for the visit's row. -/
def visitUnit (i t : Params) :=
  unitClock T i t + (linkTime 1 (T.degrees.headD T.port) + 1) + (2 * rowSize T i t + 7)

/-- With at least one base vertex (`0 < n`) and a position divisor of at least two, the step
budget of an iteration, plus the table driver's overhead of `2 * rowSize + 7` per row, is at most
the number of input positions times `visitUnit`. It holds for every cursor and refresh index.
Without a base vertex the bound fails for one row or more: the right side is zero, while each
row costs at least the overhead. Valid tables supply the divisor bound (`BlockTables.Valid`). -/
theorem iterationClock_le (i t : Params) (r shapes depth n : ℕ) (hn : 0 < n)
    (divide : 2 ≤ divisor T.degrees) (c : Cursor) (raw : ℕ) :
    iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 7) * depth ≤
      n * 2 ^ T.inputLanes r depth * visitUnit T i t := by
  induction depth generalizing n c raw with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    let nodes := T.nextBases n
    let count := nodes * 2 ^ f.suffix
    let j := T.degrees.headD T.port
    have pos := hn.trans_le (T.le_nextBases n)
    have small : nodes ≤ count := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos f.suffix)
    have fixed (a : ℕ) : a ≤ count * a := Nat.le_mul_of_pos_left a (pos.trans_le small)
    have block : fullClock T i t f ≤ count * unitClock T i t :=
      (fullClock_le T i t f hn).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (T.le_nextBases n)))
    have labels : (if k = 0 then 0 else linkTime nodes j + 1) ≤ count * (linkTime 1 j + 1) := by
      rw [Nat.mul_add]
      split
      · exact Nat.zero_le _
      · exact Nat.add_le_add ((linkTime_le nodes j pos).trans (Nat.mul_le_mul_right _ small))
          (fixed 1)
    have head := Nat.add_le_add (Nat.add_le_add block labels) (fixed (2 * rowSize T i t + 7))
    rw [← Nat.mul_add, ← Nat.mul_add] at head
    change _ ≤ count * visitUnit T i t at head
    have rest := ih nodes pos (f.nextCursor T) (raw + f.indexWords T)
    change _ ≤ count * visitUnit T i t at rest
    rw [show n * 2 ^ T.inputLanes r (k + 1) = count * divisor T.degrees from
      T.positions_eq n f.suffix, Nat.mul_succ]
    change fullClock T i t f + (if k = 0 then 0 else linkTime nodes j + 1) +
      iterationClock T i t r shapes k nodes (f.nextCursor T) (raw + f.indexWords T) +
      ((2 * rowSize T i t + 7) * k + (2 * rowSize T i t + 7)) ≤ _
    have double := Nat.add_le_add head rest
    rw [← Nat.add_mul, ← Nat.mul_two] at double
    exact Eq.trans_le (by ac_rfl)
      (double.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left count divide)))

end Layout

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {i t : Params}
  {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}

/-- The memory `mem` holds the shrinking rows of every block of an iteration history with `r`
final lanes whose first visit has cursor `c`: each block has a selection whose middle network is
`Retained` at the block's cursor, and its output network is the input of the next block, at the
next cursor. The history ends at its final network. The next cursor does not depend on the
frame's refresh index or shape table, so the frame takes zero for both. -/
@[expose] def IterationRetained (r : ℕ) (mem : ℕ → ℕ) :
    {depth n : ℕ} → {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} →
      {F : Level (T.outputBases depth n) (2 ^ T.degrees.headD T.port) r} →
      BlockTables.VertexIteration T r depth L F → L.Network K → F.Network K → Cursor → Prop
  | 0, _, _, _, .nil _, N, M, _ => N = M
  | k + 1, n, _, _, .cons (A := A) block rest, N, M, c =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, 0, 0⟩
    ∃ (H : A.Network K) (selected : T.BlockSelection v block N H),
      Retained T.grid block.shrinking N selected.middle c mem ∧
      IterationRetained r mem rest H M (f.nextCursor T)
termination_by structural path => path

/-- The shrinking rows of a block survive writes above its terminal arena. -/
private theorem retained_below_frontier {S : ShrinkGrid K} {port suffix n : ℕ} {js : List ℕ}
    {L : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {path : ShrinkVertexHistory port suffix js L Z} {N : L.Network K} {M : Z.Network K}
    {c : Cursor} {old mem : ℕ → ℕ} (kept : Retained S path N M c old)
    (frame : ∀ a < (TerminalArena.finalArena port suffix js.tail n (js.headD port) c.base).routes +
      (TerminalArena.finalArena port suffix js.tail n (js.headD port) c.base).count,
      mem a = old a) :
    Retained S path N M c mem := by
  cases path with
  | nil => exact kept
  | @cons _ j js _ _ _ step after =>
    simp only [List.tail_cons, List.headD_cons] at frame
    obtain ⟨-, sep, -⟩ := TerminalArena.final_layout port suffix js n j c.base
    have rank : (TerminalArena.finalArena port suffix js n j c.base).rankBase ≤
        (TerminalArena.finalArena port suffix js n j c.base).widths := by
      rw [TerminalArena.finalArena_eq]; exact rankBase_before_widths ..
    exact kept.of_frame
      fun k (hk : k < (TerminalArena.finalArena port suffix js n j c.base).rankBase) =>
        frame k (by omega)

omit [CommSemiring K] [DecidableEq D] in
/-- The next row of a schedule gives the room for the graph link into it. -/
private theorem links {w low r k base raw : ℕ} {mem : ℕ → ℕ} (f : FrameLayout)
    (tail : Schedule T i t w low r f.shapes mem k (T.nextBases f.n) base (f.nextCursor T) raw) :
    ∀ next, nextSuffix T r k = some next → LinkRoom T w f next := by
  cases k with
  | zero => intro _ h; cases h
  | succ k =>
    intro _ h
    cases h
    exact LinkRoom.of_limits T f tail.1.limits

omit [CommSemiring K] [DecidableEq D] in
/-- On tables with a shrinking degree, the flat tapes at the cursor's guesses and at `raw` are
the tapes of the visit of the frame, followed by the flat tapes at the next frame. -/
private theorem readTape_frame (ne : T.degrees ≠ []) (r k n shapes raw : ℕ) (c : Cursor)
    (mem : ℕ → ℕ) :
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    readTape T e r (k + 1) n c.guesses raw mem = (tapeAt T e f mem,
      readTape T e r k (T.nextBases n) (f.nextCursor T).guesses (raw + f.indexWords T) mem) := by
  intro f
  obtain ⟨guesses, indices⟩ := f.words_eq ne
  rw [readTape_succ]
  change _ = (_, readTape T e r k _ (c.guesses + f.guessWords T) _ mem)
  rw [guesses, indices]
  rfl

private theorem chain (machine : Decides i t shrink T.degrees.tail) {n r depth : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K}
    {I : Type} {F : I → Level (T.outputBases depth n) (2 ^ T.degrees.headD T.port) r}
    {M : (k : I) → (F k).Network K}
    {paths : (k : I) → BlockTables.VertexIteration T r depth L (F k)}
    {decoder : SelectionDecoder (T.IterationTape r depth n) I}
    (decision : T.IterationDecision v r depth L N I F M paths decoder) (shapes w low : ℕ)
    (initial : ℕ → ℕ) : ∀ (c : Cursor) (raw base : ℕ) (mem : ℕ → ℕ),
    Schedule T i t w low r shapes initial depth n base c raw →
    Starts T r shapes mem c depth L N → (∀ addr, Fits w (mem addr)) →
    (∀ addr < low, mem addr = initial addr) →
    let choice := decoder.read (readTape T e r depth n c.guesses raw initial)
    ∃ cost used final, RegisterLoop.Decision.Chain w (linkedCode T e shrink)
        (lastCode T e shrink) (rowFlag T i t) base depth cost used mem final choice.isSome ∧
      cost ≤ iterationClock T i t r shapes depth n c raw ∧
      (∀ addr < c.base, final addr = mem addr) ∧ (∀ addr < low, final addr = initial addr) ∧
      ∀ idx, choice = some idx →
        IterationRetained T v r final (paths idx) N (M idx) c := by
  induction decision with
  | nil L N =>
    intro c raw base mem _ _ _ frame choice
    exact ⟨0, 0, mem, .nil base mem, le_rfl, fun _ _ => rfl, frame, fun _ _ => rfl⟩
  | @cons k n L N I A H block first head J F M rest remaining branches ih =>
    intro c raw base mem schedule start fit frame choice
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    let d := f.nextCursor T
    let nextRaw := raw + f.indexWords T
    let firstChoice := first.read (tapeAt T e f initial)
    let later := readTape T e r k (T.nextBases n) d.guesses nextRaw initial
    have decode : choice = firstChoice.bind fun j => ((remaining j).read later).map (Sigma.mk j) :=
      congrArg (first.pair remaining).read (readTape_frame T e v.degrees_ne_nil r k n shapes raw c
        initial)
    obtain ⟨row, tail⟩ := schedule
    obtain ⟨y, run, bit, saved, old, bounded, next⟩ :=
      loaded_run T e v machine k n r shapes raw base low w c N head initial mem
        row (links T f tail) start fit frame
    let ticks := fullClock T i t f + (if k = 0 then 0 else linkTime (T.nextBases n)
      (T.degrees.headD T.port) + 1)
    change ExecWithin w _ _ y ticks at run
    change y.regs _ = firstChoice.isSome.toNat at bit
    cases h : firstChoice with
    | none =>
      rw [h] at bit
      rw [decode, h]
      exact ⟨ticks, 1, y.mem, .reject run bit, Nat.le_add_right .., saved, old,
        fun _ hnone => by cases hnone⟩
    | some j =>
      obtain ⟨startNext, prior, output, kept⟩ := next j h
      obtain ⟨cost, used, final, trace, clock, earlier, preserved, retained⟩ :=
        ih j d nextRaw (base + rowSize T i t) y.mem tail startNext bounded old
      rw [h] at bit
      rw [decode, h, Option.bind_some, Option.isSome_map]
      have room : f.frontier T ≤ d.base := f.frontier_le_nextCursor T
      have before : c.base ≤ d.base := (f.base_le_frontier T).trans room
      refine ⟨ticks + cost, used + 1, final, .accept run bit trace,
        Nat.add_le_add_left clock ticks,
        fun a ha => (earlier a (ha.trans_le before)).trans (saved a ha), preserved,
        fun idx hidx => ?_⟩
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hidx
      obtain ⟨_, _, _, chosen, _, _, _, _, rows⟩ := output
      exact ⟨H j, chosen, retained_below_frontier rows fun a ha =>
        have bound := ha.trans_le (FrameLayout.arenaEnd_le_frontier f T)
        (earlier a (bound.trans_le room)).trans (kept a bound), retained l hl⟩

omit [CommSemiring K] [DecidableEq D] in
/-- The rows of a nonempty schedule end at or below its boundary. -/
private theorem rows_end {w low r shapes : ℕ} {mem : ℕ → ℕ} (k : ℕ) :
    ∀ {n base raw : ℕ} {c : Cursor}, Schedule T i t w low r shapes mem (k + 1) n base c raw →
      base + rowSize T i t * (k + 1) ≤ low := by
  induction k with
  | zero =>
    intro _ _ _ _ schedule
    obtain ⟨row, -⟩ := schedule
    rw [Nat.mul_one]
    exact row.rowEnd
  | succ k ih =>
    intro _ _ _ _ schedule
    obtain ⟨-, tail⟩ := schedule
    rw [Nat.mul_succ, Nat.add_comm _ (rowSize T i t), ← Nat.add_assoc]
    exact ih tail

/-- The table driver over the rows of an iteration of `depth` visits stored from `base` returns
the iteration decoder's verdict on the flat tapes at the cursor's guesses and at `raw`. The
schedule, the incoming graph of the first visit and fitting words are its only conditions on
memory. The run takes at most the iteration's step budget, plus
`2 * rowSize + 7` steps per row and two more. It keeps memory below the boundary `low`, and on
acceptance the final memory holds the shrinking rows of every visited block. -/
theorem iteration_exec_retained (machine : Decides i t shrink T.degrees.tail) {n r depth : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K}
    {I : Type} {F : I → Level (T.outputBases depth n) (2 ^ T.degrees.headD T.port) r}
    {M : (k : I) → (F k).Network K}
    {paths : (k : I) → BlockTables.VertexIteration T r depth L (F k)}
    {decoder : SelectionDecoder (T.IterationTape r depth n) I}
    (decision : T.IterationDecision v r depth L N I F M paths decoder)
    (c : Cursor) (shapes w low raw base : ℕ) (mem : ℕ → ℕ)
    (schedule : Schedule T i t w low r shapes mem depth n base c raw)
    (start : Starts T r shapes mem c depth L N) (fit : ∀ addr, Fits w (mem addr)) :
    let choice := decoder.read (readTape T e r depth n c.guesses raw mem)
    ∃ z, ExecWithin w (RegisterLoop.Decision.code (linkedCode T e shrink) (lastCode T e shrink)
        (rowFlag T i t)) (RegisterLoop.Decision.initial base depth mem) z
        (iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 7) * depth + 2) ∧
      z.regs (RegisterLoop.bank (rowFlag T i t)) = choice.isSome.toNat ∧
      (∀ addr < low, z.mem addr = mem addr) ∧
      ∀ idx, choice = some idx →
        IterationRetained T v r z.mem (paths idx) N (M idx) c := by
  intro choice
  obtain ⟨cost, used, final, trace, ticks, _, preserved, retained⟩ :=
    chain T v e machine decision shapes w low mem c raw base mem schedule start fit fun _ _ => rfl
  have table : 0 < depth → Fits w (base + rowSize T i t * depth) := by
    cases depth with
    | zero => exact fun pos => absurd pos (Nat.lt_irrefl 0)
    | succ k =>
      exact fun _ => schedule.1.limits.writer.of_le ((rows_end T k schedule).trans
        (schedule.1.below.trans (FrameLayout.base_le_frontier _ T)))
  obtain ⟨z, run, image, bit⟩ := RegisterLoop.Decision.exec_of_budget trace ticks table
  exact ⟨z, run, bit, fun addr ha => (congrFun image addr).trans (preserved addr ha),
    image.symm ▸ retained⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
