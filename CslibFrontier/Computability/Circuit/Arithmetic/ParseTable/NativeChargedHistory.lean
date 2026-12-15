/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyGeneratedIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationGuessBits

/-!
# The charged bit representation of an actual native butterfly history

The proof uses the width and layout invariants of the same stage list as the generated program.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

theorem GeneratedExecutes.tapeFits {T : BlockTables K D} {v : T.Valid}
    (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra unit : ℕ} {bound : FrameSeed.Fields → ℕ}
    {p : Code .exact ((23 + (9 + extra)) + (53 + (81 + (rowSize i t T + 3))))}
    {r k h : ℕ} {L : Level h T.degree (T.inputLanes r (k + 1))}
    {F : Level (T.outputBases (k + 1) h) T.degree r} {hist : VertexIteration T r (k + 1) L F}
    {N : L.Network K} {M : F.Network K} {port base : ℕ} {mem : ℕ → ℕ}
    {tape : T.IterationTape r (k + 1) h}
    (run : GeneratedExecutes v e i t extra unit bound p hist N M port base mem (some tape))
    (old : ∀ a, N.width a ≤ port) : TapeFits v e r (k + 1) h port tape := by
  obtain ⟨xs, enc, ⟨packed, trace⟩, layouts, _⟩ := run
  have start (s : Stage T v) (ss) (eq : xs = s :: ss) : s.cursor.widthBound = port := by
    rw [eq] at layouts
    have hd := congrArg (fun ls : List FrameLayout => ls.head?.map (fun x => x.cursor.widthBound))
      layouts
    exact Option.some.inj hd
  have caps := enc.widths port old packed start
  exact trace.tapeFits v e packed start fun s hs =>
    stageWords_fit T e s (caps s hs).1 (caps s hs).2

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
