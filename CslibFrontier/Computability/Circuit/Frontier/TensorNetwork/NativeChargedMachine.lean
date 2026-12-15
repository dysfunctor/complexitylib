/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChargedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionIterationClock

/-!
# A uniform WordRAM decider for the literal contraction sum

The public shrinking program is chosen once. For every network it decides exactly which
literal bit strings contribute terms to that network's contraction.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D))

/-- Physical decision on all charged tapes of a fixed network and initial width. -/
def DecidesBits {i t : Params}
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) {r depth n W : ℕ}
    {L : Level n T.degree (T.inputLanes r depth)} (N : L.Network K) {I : Type}
    (decoder : SelectionDecoder (BitString (guessBitCharge T r depth n W)) I) : Prop :=
    ∀ (c : Cursor) (shapes w low raw base cfg src : ℕ)
    (tape : BitString (guessBitCharge T r depth n W))
    (mem : ℕ → ℕ) (_fit : ∀ a, Fits w (mem a))
    (_packing : (BitInput.rows T r depth n W src c.guesses raw).At cfg mem)
    (_bits : ∀ i, mem (src + i.val) = (tape i).toNat) (_two : Fits w 2)
    (_width : stageBits T W + depth * growthBits T ≤ w)
    (_cfgEnd : cfg + 28 * depth ≤ src) (_srcEnd : src + guessBitCharge T r depth n W ≤ c.guesses)
    (_gEnd : c.guesses + guessSize T r depth n ≤ raw) (_room : Fits w (raw + indexSize T r depth n))
    (_schedule : Schedule T i t w low r shapes mem depth n base c raw)
    (_rowsEnd : base + rowSize T i t * depth ≤ c.guesses)
    (_start : Starts T r shapes mem c depth L N)
    (_tables : RootTables (Outside c.guesses (guessSize T r depth n) raw (indexSize T r depth n))
      c shapes n T.degree (T.inputLanes r depth) T.grid.resolution),
    let regs := (DecisionLoop.initial (r := rowSize T i t) base depth mem).regs
    ∃ z, ExecWithin w (chargedCode T e shrink)
        (NativeOrdered.banks (Loop.initial cfg depth mem) regs) z
        ((BitInput.cost T r depth n W + 61 * depth + 2) +
          (iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 8) * depth + 2)) ∧
      z.regs (Fin.natAdd 31 (Loop.bank (rowFlag T i t))) = (decoder.read tape).isSome.toNat ∧
      ∀ addr < low, Outside c.guesses (guessSize T r depth n) raw (indexSize T r depth n) addr →
        z.mem addr = mem addr

/-- Any binary decoder with the same reads as the certified family is decided by the native code. -/
theorem decidesBits_of_agree {i t : Params}
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : ∀ js, Decides i t shrink js) {r depth n W : ℕ}
    {L : Level n T.degree (T.inputLanes r depth)} {N : L.Network K} {I : Type}
    {F : I → Level (T.outputBases depth n) T.degree r} {M : (a : I) → (F a).Network K}
    {paths : (a : I) → VertexIteration T r depth L (F a)}
    {decoder : SelectionDecoder (T.IterationTape r depth n) I}
    (decision : T.IterationDecision v r depth L N I F M paths decoder)
    {binary : SelectionDecoder (BitString (guessBitCharge T r depth n W)) I}
    (agree : ∀ tape, binary.read tape =
      decoder.read (((iterationBits v e r depth n W).symm tape).val)) :
    DecidesBits T e shrink N binary := by
  intro c shapes w low raw base cfg src tape mem fit packing bits two width cfgEnd srcEnd gEnd
    room schedule rowsEnd start tables
  rw [agree tape]
  exact charged_exec T v e machine decision c shapes w low raw base cfg src tape mem fit packing
    bits two width cfgEnd srcEnd gEnd room schedule rowsEnd start tables

/-- Choose the fixed-register machine before any input dimensions, network or literal tape.
On its public layout, the machine returns the bit of the very decoder indexing the full sum. -/
theorem exists_weighted_machine : ∃ (i t : Params)
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)),
    ∀ (r depth n : ℕ) (_ : 0 < n) (L : Level n T.degree (T.inputLanes r depth)) (N : L.Network K),
      ∃ (I : Type) (_ : Fintype I) (F : I → Level (T.outputBases depth n) T.degree r)
        (M : (a : I) → (F a).Network K)
        (paths : (a : I) → VertexIteration T r depth L (F a))
        (decoder : SelectionDecoder (T.IterationTape r depth n) I),
        (∀ a, (paths a).MatchesWords T v N (M a) (decoder.write a)) ∧
        ∀ W, (∀ a, N.width a ≤ W) →
          ∃ binary : SelectionDecoder (BitString (guessBitCharge T r depth n W)) I,
            (∀ tape, binary.read tape =
              decoder.read (((iterationBits v e r depth n W).symm tape).val)) ∧
            N.value = ∑ tape, (binary.read tape).elim 0 (fun a => (M a).value) ∧
            DecidesBits T e shrink N binary := by
  obtain ⟨i, t, shrink, machine⟩ := exists_program
  refine ⟨i, t, shrink, ?_⟩
  intro r depth n hn L N
  obtain ⟨I, fi, F, M, paths, decoder, decision, selected, choice⟩ :=
    weighted_binary_sum T v e hn L N
  refine ⟨I, fi, F, M, paths, decoder, selected, ?_⟩
  intro W width
  obtain ⟨binary, agree, total⟩ := choice W width
  refine ⟨binary, agree, total, ?_⟩
  exact decidesBits_of_agree T v e machine decision agree

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
