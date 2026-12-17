/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionDecoder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionDecoder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Native stage inputs for a specific decoded pair of private tapes

Only public frame words need installation. The shrinking and refresh inputs are read directly
from the caller's existing memory at the offsets of the accepted word tape.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open ShrinkVertexStep BlockTables Geometry

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

private theorem guessImage {a b c : ℕ} (ab : a = b) (bc : b = c)
    {f : PayloadTape a} {g : PayloadTape c} (eq : HEq f g) :
    (⟨a * 8, matrixWords (Equiv.refl _) (Equiv.refl _) f⟩ : InputWords) =
      ⟨b * 8, matrixWords (finCongr bc.symm) (Equiv.refl (Fin 8)) g⟩ := by
  subst b c
  cases eq_of_heq eq
  rfl

omit [DecidableEq D] in
private theorem rawImage (e : D ≃ Fin (Fintype.card D)) {a b r t p : ℕ}
    (ab : a = b) (rt : r = t) {f : (Fin a × BitString r) → (Fin (2 ^ p) × D) → ℕ}
    {g : (Fin b × BitString t) → (Fin (2 ^ p) × D) → ℕ} (eq : HEq f g) :
    (⟨_, rawIndexWords e a r p f⟩ : InputWords) = ⟨_, rawIndexWords e b t p g⟩ := by
  subst b t
  cases eq_of_heq eq
  rfl

/-- The first encoded stage has the two physical input images of the head block. -/
theorem WordTrace.head (e : D ≃ Fin (Fintype.card D)) {r k n : ℕ}
    {tape : T.IterationTape r (k + 1) n} {s : Stage T v} {xs : List (Stage T v)}
    (h : WordTrace v r (k + 1) n tape (s :: xs)) :
    let head := blockTapeEquiv T v e (T.inputLanes r k) n tape.1
    s.guesses = ⟨_, head.1⟩ ∧ s.indices e = ⟨_, head.2⟩ ∧
      WordTrace v r k (T.nextBases n) tape.2 xs := by
  obtain ⟨hn, hr, hg, hw, rest⟩ := h
  have ns : s.nodes = beforeRefresh T.degrees n := by
    rw [← hn, degrees_cons v]
    rfl
  let suffix := T.inputLanes r k
  have count := congrArg (fun js => guessRows T.port suffix js n) (degrees_cons v)
  have eqCount : guessRows T.port s.suffix (T.degrees.headD T.port :: T.degrees.tail) s.n =
      guessRows T.port suffix (T.degrees.headD T.port :: T.degrees.tail) n := by rw [hr, hn]
  exact ⟨guessImage eqCount count.symm hg, rawImage e ns hr hw, rest⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
