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

/-- Stage lists use contiguous inputs and, when specified, the supplied word tape. -/
@[expose] def PackedFor (v : T.Valid) (r depth n : ℕ) (xs : List (Stage T v)) :
    Option (T.IterationTape r depth n) → Prop
  | none => PackedInputs xs
  | some tape => PackedInputs xs ∧ WordTrace v r depth n tape xs

private theorem guessImage {a b c : ℕ} (ab : a = b) (bc : b = c)
    {f : PayloadTape a} {g : PayloadTape c} (eq : HEq f g) :
    (⟨a * 8, fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2⟩ : InputWords) =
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

/-- Concatenating the inputs of the encoded stages recovers exactly the specified flat tapes. -/
theorem WordTrace.flat (e : D ≃ Fin (Fintype.card D)) {r depth n : ℕ}
    {tape : T.IterationTape r depth n} {xs : List (Stage T v)} (h : WordTrace v r depth n tape xs) :
    let flat := selectionTapeEquiv T v e r depth n tape
    stageWords Stage.guesses xs = ⟨_, flat.1⟩ ∧
      stageWords (fun s => s.indices e) xs = ⟨_, flat.2⟩ := by
  induction depth generalizing n xs with
  | zero =>
    change xs = [] at h
    subst xs
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases xs with
    | nil => exact False.elim h
    | cons s xs =>
      obtain ⟨hn, hr, hg, hw, rest⟩ := h
      obtain ⟨tail₁, tail₂⟩ := ih rest
      let suffix := T.inputLanes r k
      have ns : s.nodes = beforeRefresh T.degrees n := by
        rw [degrees_cons v]
        change beforeRefresh T.degrees.tail (s.n * 2 ^ tagBits T.degree) = _
        rw [hn]
        rfl
      have count := congrArg (fun js => guessRows T.port suffix js n) (degrees_cons v)
      have eqCount : guessRows T.port s.suffix ((T.degrees.headD T.port) :: T.degrees.tail) s.n =
          guessRows T.port suffix ((T.degrees.headD T.port) :: T.degrees.tail) n := by rw [hr, hn]
      have head₁ := guessImage eqCount count.symm hg
      have head₂ := rawImage e ns hr hw
      change s.guesses = _ at head₁
      change s.indices e = _ at head₂
      exact ⟨congrArg₂ InputWords.append head₁ tail₁, congrArg₂ InputWords.append head₂ tail₂⟩

/-- The two slices of the caller's memory in the flat decoder's physical order. -/
@[expose] def readPrivate (T : BlockTables K D) (r depth n start : ℕ) (mem : ℕ → ℕ) :
    PrivateTapes T r depth n :=
  (fun j => mem (start + j.val), fun j => mem (start + guessSize T r depth n + j.val))

/-- When the decoder accepts the caller's words, installing that summand's private image
leaves the entire memory equal to its input. -/
theorem WordTrace.install_read {r depth n start : ℕ} (e : D ≃ Fin (Fintype.card D))
    {I : Type} (a : SelectionDecoder (PrivateTapes T r depth n) I) {j : I}
    (mem : ℕ → ℕ) {xs : List (Stage T v)}
    (yes : a.read (readPrivate T r depth n start mem) = some j)
    (trace : WordTrace v r depth n ((selectionTapeEquiv T v e r depth n).symm (a.write j)) xs) :
    ((stageWords Stage.guesses xs).append (stageWords (fun s => s.indices e) xs)).install
      start mem = mem := by
  obtain ⟨left, right⟩ := trace.flat e
  rw [Equiv.apply_symm_apply, a.write_read _ _ yes] at left right
  let tape := (stageWords Stage.guesses xs).append (stageWords (fun s => s.indices e) xs)
  have present : tape.At start mem := by
    dsimp only [tape]
    rw [left, right]
    exact InputWords.append_of_at (fun _ => rfl) (fun _ => rfl)
  funext k
  change tape.install start mem k = mem k
  by_cases inside : start ≤ k ∧ k - start < tape.size
  · let i : Fin tape.size := ⟨k - start, inside.2⟩
    have pos : start + i.val = k := Nat.add_sub_of_le inside.1
    exact pos ▸ ((tape.installed start mem i).trans (present i).symm)
  · exact tape.outside start mem (by omega)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
