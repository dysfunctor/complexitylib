/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionFrame
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# The native decider of an actual weighted compressor block

The table and the program are fixed before the input graph and candidate words. The same
decoded index names the refreshed network, the selected map, and the retained shrinking rows.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock PortRefresh RotationMap
open RefreshNumbering

-- Unfold the public degree at the head of the table's nonempty schedule.
/-- Execute a weighted block's own shrinking and refresh choices, returning zero on any
rejected tape and materializing the refreshed graph on every decoded tape. -/
theorem run_decision {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {i t : Params}
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : ∀ js, Decides i t shrink js)
    (f : FrameLayout) (w : ℕ) {A : Level f.n T.degree (laneBits T.port f.suffix T.degrees)}
    (N : A.Network K) {I : Type} {F : I → Level (T.nextBases f.n) T.degree f.suffix}
    {M : (k : I) → (F k).Network K} {paths : (k : I) →
      BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees A (F k)}
    {decoder : SelectionDecoder (T.SelectionTape f.n f.suffix) I}
    (decision : T.BlockDecision v N I F M paths decoder) (mem : ℕ → ℕ)
    (entry : Entry T i t w f A N mem) :
    let choice := decoder.read (tapeAt T e f mem)
    ∃ z, ExecWithin w (fullCode T e shrink) (initialState T i t f mem) z (fullClock T i t f) ∧
      z.regs (resultReg T i t) = choice.isSome.toNat ∧ (∀ b < f.cursor.base, z.mem b = mem b) ∧
      ∀ k, choice = some k → Output T e v f (paths k) N (M k) mem z.mem := by
  cases T with
  | mk ds port graph slot₀ slots grid resolution power table rate charge portRate portCharge =>
    cases ds with
    | nil => have bad := v.positions; change 2 < 1 at bad; omega
    | cons j js =>
      let T : BlockTables K D := ⟨j :: js, port, graph, slot₀, slots, grid, resolution, power,
        table, rate, charge, portRate, portCharge⟩
      cases decision with
      | @pair I J F M paths codec tree matched widths raw out term agrees indexed rows growth =>
        intro choice
        obtain ⟨_, source, input⟩ := entry.root
        let tape := NativeCheckedTape.words (guessRows port f.suffix (j :: js) f.n)
          f.cursor.guesses mem
        let W := middleBound T f
        let ecount := Fintype.card D
        let words := RefreshNumbering.NativeGraphAdmission.rawWords (f.nodes T) port f.suffix
          e f.raw mem
        let decode := (SelectionDecoder.shrinking codec).pair fun k =>
          SelectionDecoder.refresh (raw k)
        have mid (k b) : (M k).width b ≤ W :=
          (Nat.le_succ _).trans (widths f.cursor.widthBound input.bounded k b)
        have degreePos : 0 < 2 ^ j := Nat.two_pow_pos _
        obtain ⟨y, checked, bit, frame, images⟩ := decide_refresh (machine js) grid f.cursor
          source N tree raw e mem input entry.grid entry.room entry.guessesEnd entry.bounded
          entry.rawEnd mid degreePos entry.denominator entry.scan
        have fields k z b : Fits w ((termNetwork (F k) (M k) v.portOrder v.loopless slots
            (term k z)).width b) := by
          rw [← agrees k z]
          exact entry.fields.of_le ((Nat.le_succ _).trans (growth _ input.bounded ⟨k, z⟩ b))
        obtain ⟨z, built, verdict, keep, done⟩ := restore (W := W) grid paths N M graph v.portOrder
          v.loopless slots e raw term indexed rows f.cursor codec ((flag i t js).castAdd 114)
          checked bit frame images entry.rawEnd entry.denominator mid entry.writer fields
        let a := f.arena T
        let x : Data (size i t js) := ⟨args grid i t port f.suffix f.shapes js f.n j f.cursor, mem⟩
        let scan := RefreshNumbering.NativeGraphAdmission.initial (refreshArrays a) (f.nodes T)
          port f.suffix resolution power (2 ^ j) portCharge ecount W f.raw
          (refreshCopies a (f.nodes T) f.suffix) (refreshDemands a (f.nodes T) f.suffix)
          portRate mem
        let work := f.work T
        let regs := (NativePortTables.handoffInitial work.arrays work.maxima work.inputs (f.nodes T)
          port f.suffix (2 ^ j) ecount resolution power (slots (.inl ())).val mem).regs
        have state : NativeOrdered.banks (NativeOrdered.banks x scan.regs) regs =
            initialState T i t f mem := by
          dsimp only [regs]
          rw [writer_regs]
          rfl
        have small (b : Bool) (cost extra : ℕ) (he : extra ≤ 3) :
            (if b then cost + extra else 3) ≤ cost + 3 := by split <;> omega
        refine ⟨z, state ▸ built.mono (Nat.add_le_add (Nat.add_le_add_left
          (small _ _ 2 (by decide)) _) (small _ _ 1 (by decide))), verdict, keep, ?_⟩
        rintro ⟨k, u⟩ hit
        have data := done ⟨k, u⟩ hit
        let sel : T.BlockSelection v ⟨F k, paths k, rfl⟩ N (out k u) :=
          ⟨M k, codec.write k, matched k, term k u, indexed k u, heq_of_eq (agrees k u),
            fun W hw => growth W hw ⟨k, u⟩⟩
        have encoded : sel.words T = decode.write ⟨k, u⟩ :=
          Prod.ext rfl (funext fun x => funext fun edge => rows k u x edge)
        refine ⟨data.templates, fun b => ?_, data.routes, sel,
          encoded.trans (decode.write_read _ _ hit), data.selected, data.terminal.widths,
          data.terminal.routes, data.terminal.retained⟩
        exact (data.widths b).trans (congrArg (fun net => net.width b) (agrees k u).symm)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
