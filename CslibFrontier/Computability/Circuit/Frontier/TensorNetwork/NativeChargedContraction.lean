/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChargedDecision

/-!
# The exact weighted contraction over all binary candidates

A word-width bound on the initial network suffices to encode every term of the weighted family.
The sum includes every charged bit string, with zero contribution at every rejecting verdict.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D))

theorem matches_fits {r depth n W : ℕ} {L : Level n T.degree (T.inputLanes r depth)}
    {F : Level (T.outputBases depth n) T.degree r} (path : VertexIteration T r depth L F)
    (N : L.Network K) (M : F.Network K) {tape : T.IterationTape r depth n}
    (matchW : path.MatchesWords T v N M tape) (width : ∀ a, N.width a ≤ W) :
    TapeFits v e r depth n W tape := by
  let c : Cursor := ⟨⟨0, 0, 0, 0⟩, 0, 0, 0, W⟩
  obtain ⟨xs, enc, _, packed, trace, origin⟩ := encode_iteration_words path N M matchW c 0 0
  have start (s : Stage T v) (ss) (eq : xs = s :: ss) : s.cursor.widthBound = W :=
    congrArg Cursor.widthBound (origin s ss eq).1
  have caps := enc.widths W width packed start
  exact trace.tapeFits v e packed start fun s hs =>
    stageWords_fit T e s (caps s hs).1 (caps s hs).2

/-- The actual all-depth decision certificate and the binary sum describe the same contraction.
The decoder is chosen before the initial width and before any candidate is supplied. -/
theorem weighted_binary_sum {r depth n : ℕ} (hn : 0 < n)
    (L : Level n T.degree (T.inputLanes r depth)) (N : L.Network K) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (T.outputBases depth n) T.degree r)
      (M : (i : I) → (F i).Network K) (paths : (i : I) → VertexIteration T r depth L (F i))
      (decoder : SelectionDecoder (T.IterationTape r depth n) I),
      T.IterationDecision v r depth L N I F M paths decoder ∧
      (∀ i, (paths i).MatchesWords T v N (M i) (decoder.write i)) ∧
      ∀ W, (∀ a, N.width a ≤ W) →
        ∃ binary : SelectionDecoder (BitString (guessBitCharge T r depth n W)) I,
          (∀ tape, binary.read tape =
            decoder.read (((iterationBits v e r depth n W).symm tape).val)) ∧
          N.value = ∑ tape, (binary.read tape).elim 0 (fun i => (M i).value) := by
  obtain ⟨I, fi, F, M, paths, dec, decision, selected, total, _⟩ :=
    T.weighted_iteration_decision v r depth hn L N
  refine ⟨I, fi, F, M, paths, dec, decision, selected, ?_⟩
  intro W width
  let binary := chargedDecoder v e dec fun i => matches_fits T v e (paths i) N (M i)
    (selected i) width
  exact ⟨binary, fun _ => rfl, total.trans (binary.sum_read _)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
