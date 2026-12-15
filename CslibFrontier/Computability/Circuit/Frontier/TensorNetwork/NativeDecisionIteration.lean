/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLoadedDecision

/-!
# Fixed-register decision of an entire weighted compressor iteration

The machine physically loads public rows until it either reaches the end or reads its first
zero verdict. Each dependent child is entered on the graph emitted by its actual predecessor.
On acceptance the final memory still records the shrinking history of every visited block.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D) (v : T.Valid)
  (e : D ≃ Fin (Fintype.card D)) {i t : Params}
  {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}

/-- The final memory contains all shrinking rows of the selected history, with the
output network of each block supplying the next block's input. -/
@[expose] def IterationRetained (r shapes : ℕ) (mem : ℕ → ℕ) :
    {depth n : ℕ} → {L : Level n T.degree (T.inputLanes r depth)} →
      {F : Level (T.outputBases depth n) T.degree r} →
      BlockTables.VertexIteration T r depth L F → L.Network K → F.Network K → Cursor → ℕ → Prop
  | 0, _, _, _, .nil _, _, _, _, _ => True
  | k + 1, n, _, _, .cons (A := A) block rest, N, M, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    ∃ (H : A.Network K) (selected : T.BlockSelection v block N H),
      Retained T.grid block.shrinking N selected.middle c mem ∧
      IterationRetained r shapes mem rest H M (f.nextCursor T (T.nextBases n))
        (raw + f.indexWords T)
termination_by structural path => path

private theorem retained_below_frontier {S : ShrinkGrid K} {port suffix n : ℕ} {js : List ℕ}
    {L : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {path : ShrinkVertexHistory port suffix js L Z} {N : L.Network K} {M : Z.Network K}
    {c : Cursor} {old mem : ℕ → ℕ} (kept : Retained S path N M c old)
    (frame : ∀ a < (finalArena S port suffix js.tail n (js.headD port) c).routes +
      (finalArena S port suffix js.tail n (js.headD port) c).count, mem a = old a) :
    Retained S path N M c mem := by
  cases path with
  | nil => exact kept
  | cons step after => exact retained_of_frame S port suffix _ step after N M c frame kept

private theorem chain (machine : ∀ js, Decides i t shrink js) {n r depth : ℕ}
    {L : Level n T.degree (T.inputLanes r depth)} {N : L.Network K} {I : Type}
    {F : I → Level (T.outputBases depth n) T.degree r} {M : (k : I) → (F k).Network K}
    {paths : (k : I) → BlockTables.VertexIteration T r depth L (F k)}
    {decoder : SelectionDecoder (T.IterationTape r depth n) I}
    (decision : T.IterationDecision v r depth L N I F M paths decoder) (shapes w low : ℕ)
    (initial : ℕ → ℕ) : ∀ (c : Cursor) (raw base : ℕ) (mem : ℕ → ℕ),
    Schedule T i t w low r shapes initial depth n base c raw →
    Starts T r shapes mem c depth L N → (∀ addr, Fits w (mem addr)) →
    (∀ addr < low, mem addr = initial addr) →
    let choice := decoder.read (readTape T e r shapes initial depth n c raw)
    ∃ cost used final, DecisionLoop.Chain w (linkedCode T e shrink) (lastCode T e shrink)
        (rowFlag T i t) base depth cost used mem final choice.isSome ∧
      cost ≤ iterationClock T i t r shapes depth n c raw ∧ used ≤ depth ∧
      (∀ addr < c.base, final addr = mem addr) ∧ (∀ addr < low, final addr = initial addr) ∧
      ∀ idx, choice = some idx →
        IterationRetained T v r shapes final (paths idx) N (M idx) c raw := by
  induction decision with
  | nil L N =>
    intro c raw base mem _ _ _ frame choice
    exact ⟨0, 0, mem, .nil base mem, le_rfl, le_rfl, fun _ _ => rfl, frame, fun _ _ => trivial⟩
  | @cons k n L N I A H block first head J F M rest remaining branches ih =>
    intro c raw base mem schedule start fit frame choice
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    let d := f.nextCursor T (T.nextBases n)
    let nextRaw := raw + f.indexWords T
    let firstChoice := first.read (tapeAt T e f initial)
    let later := readTape T e r shapes initial k (T.nextBases n) d nextRaw
    have decode : choice = firstChoice.bind fun j => ((remaining j).read later).map (Sigma.mk j) :=
      rfl
    obtain ⟨row, links, tail⟩ := schedule
    obtain ⟨y, run, bit, saved, old, bounded, next⟩ :=
      loaded_visit_with_output T v e machine k n r shapes raw base low w c N head initial mem
        row links start fit frame
    let ticks := fullClock T i t f + (if k = 0 then 0 else nextGraphTime (T.nextBases n)
      (T.degrees.headD T.port) + 3)
    change ExecWithin w _ _ y ticks at run
    change y.regs _ = firstChoice.isSome.toNat at bit
    cases h : firstChoice with
    | none =>
      have stop : choice = none := by rw [decode, h]; rfl
      rw [h] at bit
      rw [stop]
      exact ⟨ticks, 1, y.mem, .reject run bit, Nat.le_add_right .., by omega, saved, old,
        fun _ hnone => by cases hnone⟩
    | some j =>
      have same : choice.isSome = ((remaining j).read later).isSome := by
        rw [decode, h, Option.bind_some, Option.isSome_map]
      obtain ⟨startNext, prior, output, kept⟩ := next j h
      obtain ⟨cost, used, final, trace, clock, visited, earlier, preserved, retained⟩ :=
        ih j d nextRaw (base + rowSize T i t) y.mem tail startNext bounded old
      rw [h] at bit
      rw [same]
      have room : f.frontier T ≤ d.base := Capacity.frontier_le_next T f
      have before : c.base ≤ d.base := (f.base_le_frontier T).trans room
      refine ⟨ticks + cost, used + 1, final, .accept run bit trace, Nat.add_le_add_left clock ticks,
        Nat.succ_le_succ visited, fun a ha => (earlier a (ha.trans_le before)).trans (saved a ha),
        preserved, ?_⟩
      intro idx hidx
      rw [decode, h, Option.bind_some] at hidx
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hidx
      obtain ⟨_, _, _, chosen, _, _, _, _, rows⟩ := output
      refine ⟨H j, chosen, retained_below_frontier rows ?_, retained l hl⟩
      intro a ha
      have bound : a < f.frontier T := ha.trans_le (Capacity.arenaEnd_le_frontier T f)
      exact (earlier a (bound.trans_le room)).trans (kept a bound)

variable (machine : ∀ js, Decides i t shrink js) {n r depth : ℕ}
    {L : Level n T.degree (T.inputLanes r depth)} {N : L.Network K} {I : Type}
    {F : I → Level (T.outputBases depth n) T.degree r} {M : (k : I) → (F k).Network K}
    {paths : (k : I) → BlockTables.VertexIteration T r depth L (F k)}
    {decoder : SelectionDecoder (T.IterationTape r depth n) I}
    (decision : T.IterationDecision v r depth L N I F M paths decoder)
    (c : Cursor) (shapes w low raw base : ℕ) (mem : ℕ → ℕ)
    (schedule : Schedule T i t w low r shapes mem depth n base c raw)
    (start : Starts T r shapes mem c depth L N) (fit : ∀ addr, Fits w (mem addr))
    (space : Fits w (base + rowSize T i t * depth))

include machine decision schedule start fit space

/-- One program, independent of depth and memory, returns exactly the weighted iteration
decoder bit. Its conditional runs start from the literal row words stored in the supplied memory. -/
theorem iteration_exec_retained :
    let choice := decoder.read (readTape T e r shapes mem depth n c raw)
    ∃ z, ExecWithin w (DecisionLoop.code (linkedCode T e shrink) (lastCode T e shrink)
        (rowFlag T i t)) (DecisionLoop.initial base depth mem) z
        (iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 8) * depth + 2) ∧
      z.regs (Loop.bank (rowFlag T i t)) = choice.isSome.toNat ∧
      (∀ addr < low, z.mem addr = mem addr) ∧
      ∀ idx, choice = some idx →
        IterationRetained T v r shapes z.mem (paths idx) N (M idx) c raw := by
  intro choice
  obtain ⟨cost, used, final, trace, ticks, visits, _, preserved, retained⟩ :=
    chain T v e machine decision shapes w low mem c raw base mem schedule start fit (fun _ _ => rfl)
  obtain ⟨z, run, image, bit⟩ := DecisionLoop.exec _ _ _ trace space
  exact ⟨z, run.mono (Nat.add_le_add_right (Nat.add_le_add ticks (Nat.mul_le_mul_left _ visits)) 2),
    bit, fun addr ha => (congrFun image addr).trans (preserved addr ha), image.symm ▸ retained⟩

/-- Project the decision bit and the protected input prefix of the complete iteration. -/
theorem iteration_exec :
    let choice := decoder.read (readTape T e r shapes mem depth n c raw)
    ∃ z, ExecWithin w (DecisionLoop.code (linkedCode T e shrink) (lastCode T e shrink)
        (rowFlag T i t)) (DecisionLoop.initial base depth mem) z
        (iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 8) * depth + 2) ∧
      z.regs (Loop.bank (rowFlag T i t)) = choice.isSome.toNat ∧
      ∀ addr < low, z.mem addr = mem addr := by
  obtain ⟨z, run, bit, kept, _⟩ :=
    iteration_exec_retained T v e machine decision c shapes w low raw base mem schedule start fit
      space
  exact ⟨z, run, bit, kept⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
