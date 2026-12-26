/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingBlock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedHandoff
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeFrameLayout

/-!
# Deciding and restoring one weighted block

A visit to a block of fixed tables `BlockTables` runs three programs in three register banks.
The block program of `NativeDecidingGraph.Block.Decides` decides the guessed shrinking history.
The refresh admission `RefreshNumbering.NativeGraphAdmission.guarded` then checks the refresh
indices of the decoded history. On acceptance the writer of
`RefreshNumbering.NativePortTables.checked_handoff` writes the refreshed network into the
workspace `FrameLayout.work`.

This file fixes the code, the initial registers, the tapes and the step budget of such a visit
from the public frame `FrameLayout`. It proves that the visit returns the verdict of the block's
decoder on every tape. On acceptance the visit leaves in memory the refreshed network, the
terminal network of the shrinking history and the records of that history. The step budget is
linear in the base vertices and the free lane volume.

## Main definitions

* `NativeDecidingGraph.Block.fullCode`, `NativeDecidingGraph.Block.initialState`,
  `NativeDecidingGraph.Block.resultReg`: the program of a visit, its initial state and its
  verdict register.
* `NativeDecidingGraph.Block.tapeAt`: the two private tapes of a visit.
* `NativeDecidingGraph.Block.fullClock`, `NativeDecidingGraph.Block.unitClock`: the step budget
  of a visit, and the budget with one base vertex and no free lanes.
* `NativeDecidingGraph.Block.FrameLimits`, `NativeDecidingGraph.Block.Entry`: the public bounds
  of a visit, and those bounds together with the incoming graph.
* `NativeDecidingGraph.Block.Output`: what an accepted visit leaves in memory.

## Main results

* `NativeDecidingGraph.Block.run_decision`: a visit returns the decoder's verdict, keeps memory
  below the base, and on acceptance leaves its `Output`.
* `NativeDecidingGraph.Block.fullClock_le`: with at least one base vertex, the step budget is at
  most `n * 2 ^ suffix` times `unitClock`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM ShrinkVertexStep NativeBlock PortRefresh RefreshNumbering

/-- The first level of the degree list `ds` starts at `A` with the network `N`: some source step
leaves `A`, and its graph, widths and shapes are in memory. An empty degree list has no first
level. -/
@[expose] def Root {K : Type} (S : ShrinkGrid K) (c : Cursor) (shapes p r n : ℕ)
    (mem : ℕ → ℕ) :
    (ds : List ℕ) → (A : Level n (2 ^ ds.headD p) (laneBits p r ds)) → A.Network K → Prop
  | [], _, _ => False
  | j :: js, A, N => ∃ (out : ℕ) (F : Level (n * 2 ^ tagBits (2 ^ j)) out (laneBits p r js))
      (source : ShrinkVertexStep A F), Inputs S c source N shapes mem

section Frame

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The registers of a visit: the block banks, the refresh admission bank and the writer bank. -/
abbrev registers (i t : Params) := size i t T.degrees.tail + 114 + 93

/-- The verdict register of a visit, the verdict register of its block program. -/
abbrev resultReg (i t : Params) : Fin (registers T i t) :=
  ((flag i t T.degrees.tail).castAdd 114).castAdd 93

/-- The program of a visit: the block program guarded by refresh admission, followed on
acceptance by the writer of the refreshed network. -/
def fullCode (e : D ≃ Fin (Fintype.card D)) {i t : Params}
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :
    Code .exact (registers T i t) :=
  CheckedChoice.writer (RefreshNumbering.NativeGraphAdmission.guarded
      (shrink T.port (T.degrees.headD T.port) T.degrees.tail) (flag i t T.degrees.tail)
      T.port T.resolution (fun z => (T.table z).bound))
    ((flag i t T.degrees.tail).castAdd 114) (NativePortTables.handoffCode T.graph T.slots e)
    NativePortTables.writerZero

/-- The width bound of the terminal network of the shrinking history. -/
@[expose] def middleBound (f : FrameLayout) : ℕ :=
  (T.grid.fieldFactor + 1) ^ T.degrees.length * (f.cursor.widthBound + 1)

/-- The initial state of a visit with memory `mem`: the registers of the block program, of the
refresh admission and of the writer. -/
@[expose] def initialState (i t : Params) (f : FrameLayout) (mem : ℕ → ℕ) :
    Data (registers T i t) :=
  let x : Data (size i t T.degrees.tail) := ⟨args T.grid i t T.port f.suffix f.shapes
    T.degrees.tail f.n (T.degrees.headD T.port) f.cursor, mem⟩
  let n := f.nodes T
  let arrays := (f.arena T).refreshArrays
  let copies := arrays.maxima + n * 2 ^ f.suffix
  let work := f.work T
  let scan := RefreshNumbering.NativeGraphAdmission.initial arrays n T.port f.suffix T.resolution
    T.power (2 ^ T.degrees.headD T.port) T.portCharge (Fintype.card D) (middleBound T f) f.raw
    copies (copies + n * 2 ^ f.suffix) T.portRate mem
  (x.banks scan.regs).banks (NativePortTables.handoffInitial work.arrays work.maxima work.inputs
    n T.port f.suffix (2 ^ T.degrees.headD T.port) (Fintype.card D) T.resolution T.power
    (T.slots (.inl ())).val (fun _ => 0)).regs

/-- The two private tapes of a visit in memory: the guessed shrinking words and the raw refresh
indices. -/
@[expose] def tapeAt (e : D ≃ Fin (Fintype.card D)) (f : FrameLayout) (mem : ℕ → ℕ) :
    T.SelectionTape f.n f.suffix :=
  (NativeCheckedTape.words (guessRows T.port f.suffix T.degrees f.n) f.cursor.guesses mem,
    RefreshNumbering.NativeGraphAdmission.rawWords (beforeRefresh T.degrees f.n) T.port f.suffix e
      f.raw mem)

/-- The step budget of a visit: the block budget, the refresh admission and the writer, with two
steps for the admission guard and one for the writer's. -/
def fullClock (i t : Params) (f : FrameLayout) : ℕ :=
  ticks i t T.port f.suffix T.degrees.tail f.n (T.degrees.headD T.port) +
    (RefreshNumbering.NativeGraphAdmission.time (f.nodes T) T.port f.suffix T.resolution
      (Fintype.card D) + 2) +
    (NativePortTables.handoffTime (f.nodes T) T.port f.suffix (2 ^ T.degrees.headD T.port)
      (Fintype.card D) + 1)

/-- The step budget of a visit with one base vertex and no free lanes. -/
def unitClock (i t : Params) : ℕ :=
  fullClock T i t ⟨1, 0, ⟨⟨0, 0, 0, 0⟩, 0, 0, 0, 0⟩, 0, 0⟩

/-- The public bounds of a visit, fixed before its tapes are read. -/
structure FrameLimits (w : ℕ) (f : FrameLayout) : Prop where
  /-- The shrinking selector width is positive. -/
  gridPower : 0 < T.grid.power
  /-- The word bounds of every level of the block. -/
  room : Room T.grid w T.port f.suffix T.degrees.tail f.n (T.degrees.headD T.port) f.cursor
  /-- The guessed shrinking words end below the base. -/
  guessesEnd : f.cursor.guesses + f.guessWords T ≤ f.cursor.base
  /-- The raw refresh indices end below the base. -/
  rawEnd : f.raw + f.indexWords T ≤ f.cursor.base
  /-- The word bounds of the refresh admission. -/
  scan :
    let n := f.nodes T
    let old := (f.arena T).refreshArrays.maxima + n * 2 ^ f.suffix + n * 2 ^ f.suffix
    BundlePlan.NativeTableAdmission.Capacity w (2 ^ T.port) (Fintype.card D)
      (2 ^ T.degrees.headD T.port) T.resolution T.power T.portCharge
      (WireEnergyGrid.copies (middleBound T f) T.resolution T.power)
      (old + n * 2 ^ f.suffix * (2 * (2 ^ T.port * 2 ^ T.port)))
      (f.raw + n * 2 ^ f.suffix * (2 ^ T.port * Fintype.card D)) (middleBound T f)
      (Finset.univ.sup fun z => (T.table z).bound) T.portRate
  /-- The refreshed routes end below the word size. -/
  writer : Fits w (f.frontier T)
  /-- The refreshed widths are below the word size. -/
  fields : Fits w (T.fieldGrowth * (f.cursor.widthBound + 1))

/-- The public bounds of a visit, its incoming graph, and the word bounds of its block
registers. -/
structure Entry (i t : Params) (w : ℕ) (f : FrameLayout)
    (A : Level f.n (2 ^ T.degrees.headD T.port) (laneBits T.port f.suffix T.degrees))
    (N : A.Network K) (mem : ℕ → ℕ) : Prop extends FrameLimits T w f where
  /-- The incoming graph of the first level. -/
  root : Root T.grid f.cursor f.shapes T.port f.suffix f.n mem T.degrees A N
  /-- The block registers and memory are below the word size. -/
  bounded : (⟨args T.grid i t T.port f.suffix f.shapes T.degrees.tail f.n
    (T.degrees.headD T.port) f.cursor, mem⟩ : Data _).Bounded w

variable [CommSemiring K] [DecidableEq D] (e : D ≃ Fin (Fintype.card D))

/-- What an accepted visit leaves in memory: the refreshed network in the workspace, and a
selection whose tapes are the visit's tapes, with its refresh term, the terminal network of its
shrinking history and the records of that history. -/
@[expose] def Output (v : T.Valid) (f : FrameLayout)
    {A : Level f.n (2 ^ T.degrees.headD T.port) (laneBits T.port f.suffix T.degrees)}
    {F : Level (T.nextBases f.n) (2 ^ T.degrees.headD T.port) f.suffix}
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

end Frame

/-- With at least one base vertex, the step budget of a visit is at most `n * 2 ^ suffix` times the
budget with one base vertex and no free lanes. -/
theorem fullClock_le {K D : Type} [Fintype D] (T : BlockTables K D) (i t : Params)
    (f : FrameLayout) (hn : 0 < f.n) :
    fullClock T i t f ≤ f.n * 2 ^ f.suffix * unitClock T i t := by
  let js := T.degrees.tail
  let one := beforeRefresh js (2 ^ tagBits (2 ^ T.degrees.headD T.port))
  let m := f.n * 2 ^ f.suffix
  have pos : 0 < m := Nat.mul_pos hn (Nat.two_pow_pos _)
  have nodes : f.nodes T = f.n * one := beforeRefresh_scale js f.n _
  have block := ticks_le i t T.port f.suffix js f.n (T.degrees.headD T.port) hn
  have scan := RefreshNumbering.NativeGraphAdmission.time_le_mul (n := f.n * one)
    (r := f.suffix) (n' := one) (r' := 0) T.port T.resolution (Fintype.card D) pos
    (by rw [pow_zero, Nat.mul_one, Nat.mul_right_comm])
  have write := NativePortTables.handoffTime_le one T.port f.suffix
    (2 ^ T.degrees.headD T.port) (Fintype.card D) f.n hn
  have fixed : 2 ≤ m * 2 := Nat.le_mul_of_pos_left 2 pos
  rw [unitClock, fullClock, fullClock, nodes]
  let unit := beforeRefresh js (1 * 2 ^ tagBits (2 ^ T.degrees.headD T.port))
  change _ ≤ m * (ticks i t T.port 0 js 1 (T.degrees.headD T.port) +
    (RefreshNumbering.NativeGraphAdmission.time unit T.port 0 T.resolution (Fintype.card D) + 2) +
    (NativePortTables.handoffTime unit T.port 0 (2 ^ T.degrees.headD T.port) (Fintype.card D) + 1))
  simp only [unit, Nat.one_mul, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add block (Nat.add_le_add scan fixed))
    (Nat.add_le_add write (Nat.le_mul_of_pos_left 1 pos))

/-- The terminal tapes of a block start at or above the base and the records of its history, and
the width tape ends where the route tape starts. -/
private theorem terminal_layout (port suffix : ℕ) (js : List ℕ) (n j base : ℕ) :
    let a := TerminalArena.finalArena port suffix js n j base
    a.count = beforeRefresh (j :: js) n * 2 ^ port * 2 ^ (port + suffix) ∧
      a.widths + a.count = a.routes ∧ base ≤ a.widths ∧ a.rankBase ≤ a.widths := by
  obtain ⟨count, sep, low⟩ := TerminalArena.final_layout port suffix js n j base
  refine ⟨count, sep, low, ?_⟩
  rw [TerminalArena.finalArena_eq]
  exact rankBase_before_widths ..

/-- The admission guard costs at most two steps more than its accepting branch. -/
private theorem guard_le (b : Bool) (c : ℕ) : (if b then c + 2 else 2) ≤ c + 2 := by
  split <;> omega

/-- The checked writer costs at most its accepting branch: the handoff takes at least one step. -/
private theorem writer_le (b : Bool) (n p r d e : ℕ) :
    (if b then NativePortTables.handoffTime n p r d e + 1 else 2) ≤
      NativePortTables.handoffTime n p r d e + 1 := by
  split <;> simp only [NativePortTables.handoffTime] <;> omega

/-- The refresh tables of valid block tables have a positive denominator. -/
private theorem denominator {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} (v : T.Valid) : T.power * T.resolution ≠ 0 := by
  intro h
  have hn : 0 < 2 ^ T.port := Nat.two_pow_pos _
  obtain ⟨z, -, cover, -⟩ := v.refresh Unit
    ⟨Equiv.refl _, fun _ => Equiv.refl _, fun _ _ => 1⟩
  have c := cover () (0, ⟨0, hn⟩, ⟨0, hn⟩)
  have zero : ∀ k : Fin (T.resolution + 1), T.power * k.val = 0 := fun k => by
    rcases Nat.mul_eq_zero.mp h with hp | hr
    · rw [hp, Nat.zero_mul]
    · rw [show k.val = 0 by have := k.isLt; omega, Nat.mul_zero]
  simp only [zero, Finset.sum_const_zero] at c
  exact absurd c (by simp [BundlePlan.blockWidth])

/-- A visit decides its block on every tape. It returns the verdict of the block's decoder on
the visit's tapes and keeps memory below the base. On acceptance it leaves its `Output`, built
from the tapes it read. -/
theorem run_decision {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {i t : Params}
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : Decides i t shrink T.degrees.tail) (f : FrameLayout) (w : ℕ)
    {A : Level f.n (2 ^ T.degrees.headD T.port) (laneBits T.port f.suffix T.degrees)}
    (N : A.Network K) {I : Type}
    {F : I → Level (T.nextBases f.n) (2 ^ T.degrees.headD T.port) f.suffix}
    {M : (k : I) → (F k).Network K} {paths : (k : I) →
      BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees A (F k)}
    {decoder : SelectionDecoder (T.SelectionTape f.n f.suffix) I}
    (decision : T.BlockDecision v N I F M paths decoder) (mem : ℕ → ℕ)
    (entry : Entry T i t w f A N mem) :
    let choice := decoder.read (tapeAt T e f mem)
    ∃ z, ExecWithin w (fullCode T e shrink) (initialState T i t f mem) z
        (fullClock T i t f) ∧
      z.regs (resultReg T i t) = choice.isSome.toNat ∧
      (∀ b < f.cursor.base, z.mem b = mem b) ∧
      ∀ k, choice = some k → Output T e v f (paths k) N (M k) mem z.mem := by
  cases T with
  | mk ds port graph slot₀ slots grid resolution power table rate charge portRate portCharge =>
  cases ds with
  | nil => exact (v.degrees_ne_nil rfl).elim
  | cons j js =>
  cases decision with
  | @pair I J F M paths codec tree raw out term agrees indexed rows growth =>
  have den := denominator v
  intro choice
  obtain ⟨_, _, source, input⟩ := entry.root
  obtain ⟨y, run, bit, frame, image⟩ := machine grid w port f.suffix f.shapes f.cursor source N
    tree mem input entry.gridPower entry.room entry.guessesEnd entry.bounded
  obtain ⟨z₁, checked, verdict₁, below₁, keep₁, image₁⟩ :=
    RefreshNumbering.NativeGraphAdmission.after_shrink tree input.bounded raw e _ _ run bit frame
      (Nat.two_pow_pos _) den entry.rawEnd
      (fun k hk => ⟨(image k hk).1, (image k hk).2.1⟩) entry.scan
  obtain ⟨count, sep, low, rank⟩ := terminal_layout port f.suffix js f.n j f.cursor.base
  set a := TerminalArena.finalArena port f.suffix js f.n j f.cursor.base
  have before : a.widths ≤ a.routes := by omega
  have wr : a.widths + a.count ≤ a.routes + a.count := by omega
  have deep : a.rankBase ≤ a.routes + a.count := by omega
  obtain ⟨z, built, verdict, -, kept, output⟩ := NativePortTables.checked_handoff
    (fun k : Sigma J => F k.1) (fun k => M k.1) graph v.portOrder v.loopless slots
    (fun k => term k.1 k.2) (fun k => indexed k.1 k.2) e checked _ _ verdict₁
    (widths := a.widths) (routes := a.routes) before
    (entry.rawEnd.trans ((low.trans before).trans (Nat.le_add_right ..))) (by
      rintro ⟨k, u⟩ hit
      obtain ⟨payload, ws, rs⟩ := image₁ k u hit
      refine ⟨fun g h port edge => (payload g h port edge).trans (rows k u _ _).symm, ws, rs,
        den, entry.writer, fun b => ?_⟩
      rw [← agrees k u]
      exact entry.fields.of_le ((Nat.le_succ _).trans (growth _ input.bounded ⟨k, u⟩ b)))
  have late (addr) (h : addr < a.routes + a.count) : z.mem addr = z₁.mem addr :=
    kept addr (by rw [count] at h; exact h)
  refine ⟨z, built.mono (Nat.add_le_add (Nat.add_le_add_left (guard_le ..) _)
      (writer_le ..)), verdict, fun b hb => (late b (by omega)).trans (below₁ b hb),
    ?_⟩
  rintro ⟨k, u⟩ hit
  obtain ⟨stored, selected, ws, rs⟩ := output ⟨k, u⟩ hit
  obtain ⟨-, mws, mrs⟩ := image₁ k u hit
  have arc (b : Arc (beforeRefresh (j :: js) f.n) (2 ^ port) (port + f.suffix)) :
      (arcNumber _ _ _ b).val < a.count := by rw [count]; exact (arcNumber _ _ _ b).isLt
  let sel : BlockTables.BlockSelection _ v ⟨F k, paths k, rfl⟩ N (out k u) :=
    ⟨M k, codec.write k, tree.matches_write k, term k u, indexed k u, heq_of_eq (agrees k u),
      fun W hw => growth W hw ⟨k, u⟩⟩
  refine ⟨stored, fun b => (ws b).trans (congrArg (fun net => net.width b) (agrees k u).symm),
    rs, sel, ?_, selected,
    fun b => (late _ ((Nat.add_lt_add_left (arc b) _).trans_le wr)).trans (mws b),
    fun b => (late _ (Nat.add_lt_add_left (arc b) _)).trans (mrs b),
    (image k ((codec.pair_read_some _ _ _ ⟨k, u⟩).mp hit).1).2.2.of_frame fun addr h =>
      (late addr (h.trans_le deep)).trans (keep₁ addr (.inl (h.trans_le deep)))⟩
  let decode := codec.pair fun k => SelectionDecoder.refresh (raw k)
  have encoded : sel.words _ = decode.write ⟨k, u⟩ :=
    Prod.ext rfl (funext fun x => funext fun edge => rows k u x edge)
  exact encoded.trans ((decode.correct _ _).mp hit)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
