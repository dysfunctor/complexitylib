/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionLink
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Linked and terminal visits of the deciding block driver

Every admitted interior row initializes the next block's graph from the widths and routes it
actually produced. Both visits have the same physical register bank and verdict coordinate.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock PortRefresh RotationMap
open RefreshNumbering ForbiddenRows

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]
variable (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D))

abbrev rowSize (i t : Params) := registers T i t + 65
abbrev rowFlag (i t : Params) : Fin (rowSize T i t) := (resultReg T i t).castAdd 65

def lastCode {i t : Params} (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :
    Code .exact (rowSize T i t) := (fullCode T e shrink).rename (Fin.castAdd 65)

def linkedCode {i t : Params} (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :
    Code .exact (rowSize T i t) :=
  linkCode (fullCode T e shrink) (resultReg T i t) (T.degrees.headD T.port)

def rowState (i t : Params) (f : FrameLayout) (next : Option ℕ) (mem : ℕ → ℕ) :
    Data (rowSize T i t) :=
  let words := match next with
    | none => fun _ => 0
    | some suffix => labelRegs (T.nextBases f.n) (T.degrees.headD T.port)
        (laneBits T.port suffix T.degrees.tail) (f.work T).arrays.routes.route (f.frontier T)
  NativeOrdered.banks (initialState T i t f mem) words

def successor (f : FrameLayout) (suffix : ℕ) : FrameLayout :=
  ⟨T.nextBases f.n, suffix, f.nextCursor T (T.nextBases f.n), f.raw + f.indexWords T, f.shapes⟩

-- Eliminate the extra register bank at the terminal row.
/-- A terminal visit uses the common register bank and retains the decoded weighted output. -/
theorem last_run (v : T.Valid) {i t : Params}
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : ∀ js, Decides i t shrink js) (f : FrameLayout) (w : ℕ)
    {A : Level f.n T.degree (laneBits T.port f.suffix T.degrees)} (N : A.Network K)
    {I : Type} {F : I → Level (T.nextBases f.n) T.degree f.suffix}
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
  let blank := fun _ : Fin 65 => 0
  refine ⟨NativeOrdered.banks y blank, NativeOrdered.banks_exec run blank, ?_, old, image⟩
  have read {l r : ℕ} (state : Data l) (tail : Fin r → ℕ) (j : Fin l) {b : ℕ}
      (h : state.regs j = b) : (NativeOrdered.banks state tail).regs (j.castAdd r) = b :=
    (Fin.append_left state.regs tail j).trans h
  exact read y blank (resultReg T i t) bit

private theorem source_exists {n j r out : ℕ} (A : Level n (2 ^ j) (shrinkBits j r)) :
    ∃ F : Level (n * 2 ^ tagBits (2 ^ j)) out r, Nonempty (ShrinkVertexStep A F) := by
  obtain ⟨commute, old, layouts⟩ := A.canonical_shrink supplyNumbers
  obtain ⟨F, route⟩ := layouts false out
  exact ⟨F, ⟨⟨A.shrinkGeometry, rfl, commute, old, false, route⟩⟩⟩

/-- The hypotheses for an interior label pass are public address and word bounds. -/
structure LinkRoom (w : ℕ) (f : FrameLayout) (suffix : ℕ) : Prop where
  guesses : (successor T f suffix).cursor.guesses +
    guessRows T.port suffix T.degrees (T.nextBases f.n) * 8 ≤ f.frontier T
  frontier : Fits w (successor T f suffix).cursor.base
  lanes : Fits w (2 ^ f.suffix)
  tag : Fits w (2 ^ tagBits T.degree)

/-- Initialize the actual successor graph on admission and preserve all earlier rows.
The final network and its retained records are certified through the end of this workspace. -/
theorem linked_run (v : T.Valid) {i t : Params}
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : ∀ js, Decides i t shrink js) (n suffix : ℕ) (c : Cursor) (raw shapes w : ℕ)
    {A : Level n T.degree (laneBits T.port (laneBits T.port suffix T.degrees) T.degrees)}
    (N : A.Network K) {I : Type}
    {F : I → Level (T.nextBases n) T.degree (laneBits T.port suffix T.degrees)}
    {M : (k : I) → (F k).Network K} {paths : (k : I) →
      BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees A (F k)}
    {decoder : SelectionDecoder (T.SelectionTape n (laneBits T.port suffix T.degrees)) I}
    (decision : T.BlockDecision v N I F M paths decoder) (mem : ℕ → ℕ) :
    let f : FrameLayout := ⟨n, laneBits T.port suffix T.degrees, c, raw, shapes⟩
    let g := successor T f suffix
    let choice := decoder.read (tapeAt T e f mem)
    Entry T i t w f A N mem → LinkRoom T w f suffix →
    ∃ z, ExecWithin w (linkedCode T e shrink) (rowState T i t f (some suffix) mem) z
        (fullClock T i t f + (nextGraphTime g.n (T.degrees.headD T.port) + 3)) ∧
      z.regs (rowFlag T i t) = choice.isSome.toNat ∧ (∀ b < c.base, z.mem b = mem b) ∧
      ∀ k, choice = some k →
        Root T.grid g.cursor shapes T.port suffix g.n z.mem T.degrees (F k) (M k) ∧
        ∃ prior, Output T e v f (paths k) N (M k) mem prior ∧
          ∀ addr < f.frontier T, z.mem addr = prior addr := by
  classical
  cases T with
  | mk ds port graph slot₀ slots grid resolution power table rate charge portRate portCharge =>
    cases ds with
    | nil => have bad := v.positions; change 2 < 1 at bad; omega
    | cons j js =>
      let T : BlockTables K D := ⟨j :: js, port, graph, slot₀, slots, grid, resolution, power,
        table, rate, charge, portRate, portCharge⟩
      intro f g choice entry space
      obtain ⟨y, run, bit, frame, image⟩ := run_decision T v e machine f w N decision mem entry
      choose next possible using fun k => source_exists (out := 2 ^ js.headD port) (F k)
      let src := fun k => (possible k).some
      let a := f.arena T
      have prior : c.base ≤ f.frontier T := f.base_le_frontier T
      obtain ⟨_, _, input⟩ := entry.root
      have count : arcCount g.n j (laneBits port suffix js) =
          f.nodes T * 2 ^ port * T.degree * 2 ^ f.suffix := rfl
      have guessEnd := space.guesses
      change g.cursor.guesses + (NativeDecidingSlots.count g.n j (laneBits port suffix js) +
        guessRows port suffix js (g.n * 2 ^ tagBits (2 ^ j))) * 8 ≤ f.frontier T at guessEnd
      obtain ⟨z, built, verdict, kept, ready⟩ := link (n := g.n) (j := j)
        (r := laneBits port suffix js)
        grid src M (resultReg T i t) run choice bit
        (f.frontier T) (f.work T).arrays.widths.width (f.work T).arrays.routes.route
        g.cursor.guesses shapes g.cursor.widthBound
        (fun k hk => by obtain ⟨_, _, rs, _⟩ := image k hk; exact rs)
        (fun k hk => by obtain ⟨_, ws, _⟩ := image k hk; exact ws) (by
          intro k hk b
          obtain ⟨_, _, _, sel, _⟩ := image k hk
          exact (Nat.le_succ _).trans (sel.growth c.widthBound input.bounded b)) (by
          intro dir
          have top : shapes + (grid.resolution + 1) * (grid.resolution + 1) ≤ c.base :=
            input.shapesEnd
          have lim := Nat.mul_le_mul_right (grid.resolution + 1) (dir .ab).isLt
          rw [Nat.succ_mul] at lim
          have off := (dir .cd).isLt
          exact (frame _ (by change _ < c.base; omega)).trans (input.shapesAt dir))
        (by rw [count]; exact le_rfl) (by rw [count]; exact Nat.le_add_right ..)
        (by omega) (input.shapesEnd.trans prior) space.frontier space.lanes space.tag
      have budget : (if choice.isSome then nextGraphTime g.n j + 2 else 3) ≤
          nextGraphTime g.n j + 3 := by split <;> omega
      refine ⟨z, built.mono (Nat.add_le_add_left budget _), verdict,
        fun b hb => (kept b (hb.trans_le prior)).trans (frame b hb), ?_⟩
      intro k hk
      exact ⟨⟨next k, src k, ready k hk⟩, y.mem, image k hk, kept⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
