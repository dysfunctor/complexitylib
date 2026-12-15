/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput
public import CslibFrontier.Computability.WordRAM.ScratchInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import Mathlib.Data.List.GetD

/-!
# Compute the shrinking register image from public dimensions

A recurrence follows the shrinking dimensions and allocation cursor. Every selected summand
at the same input dimensions reads exactly the same register image.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

private theorem ofFn_getD {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

/-- Installing a serialized suffix completes a row whose leading registers are already stored. -/
theorem InputWords.complete_at {a b : ℕ} (core : Fin a → ℕ) (row : Fin b → ℕ)
    (tail : List ℕ) (start : ℕ) (mem : ℕ → ℕ) (init : (InputWords.mk a core).At start mem)
    (all : List.ofFn row = List.ofFn core ++ tail) :
    (InputWords.mk b row).At start
      (ScratchInput.installPrefix mem (tail.getD · 0) (start + a) tail.length) := by
  intro i
  have val := congrArg (fun ls : List ℕ => ls.getD i.val 0) all
  change (List.ofFn row).getD i.val 0 = (List.ofFn core ++ tail).getD i.val 0 at val
  rw [ofFn_getD] at val
  change _ = row i
  rw [val]
  by_cases small : i.val < a
  · have ht : i.val < (List.ofFn core).length := by simpa using small
    rw [ScratchInput.installPrefix_outside (.inl (Nat.add_lt_add_left small start)),
      List.getD_append _ _ _ _ ht]
    exact (init ⟨_, small⟩).trans (ofFn_getD core ⟨_, small⟩).symm
  · have ht : (List.ofFn core).length ≤ i.val := by simpa using Nat.le_of_not_gt small
    rw [List.getD_append_right _ _ _ _ ht, List.length_ofFn]
    have len := congrArg List.length all
    simp only [List.length_ofFn, List.length_append] at len
    have lt : i.val < b := i.isLt
    have ok : i.val - a < tail.length := by omega
    conv_lhs => rw [show start + i.val = (start + a) + (i.val - a) by omega]
    exact ScratchInput.installPrefix_read ok

/-- The cursor, numeric dimensions and protected pointers at every public visit. -/
def publicLayouts (T : BlockTables K D) (suffix shapes : ℕ) :
    ℕ → ℕ → Cursor → ℕ → List FrameLayout
  | 0, _, _, _ => []
  | k + 1, n, c, raw =>
    let x : FrameLayout := ⟨n, T.inputLanes suffix k, c, raw, shapes⟩
    let next := T.nextBases n
    x :: publicLayouts T suffix shapes k next (x.nextCursor T next) (raw + x.indexWords T)

/-- Make the driver's last or linked row according to the next public visit. -/
def layoutFrames (T : BlockTables K D) (i t : Params) : List FrameLayout → InputWords
  | [] => .empty
  | x :: xs =>
    let row := match xs with
      | [] => x.lastWords T i t
      | y :: _ => x.linkWords T i t y.n y.suffix
    (InputWords.mk (rowSize i t T) row).append (layoutFrames T i t xs)

def publicFrames (T : BlockTables K D) (i t : Params) (suffix shapes depth n : ℕ)
    (c : Cursor) (raw : ℕ) := layoutFrames T i t (publicLayouts T suffix shapes depth n c raw)

omit [Field K] [DecidableEq D] in
theorem publicLayouts_length (T : BlockTables K D) (suffix shapes depth n : ℕ)
    (c : Cursor) (raw : ℕ) : (publicLayouts T suffix shapes depth n c raw).length = depth := by
  induction depth generalizing n c raw with
  | zero => rfl
  | succ k ih => simp only [publicLayouts, List.length_cons, ih]

omit [Field K] [DecidableEq D] in
theorem publicFrames_size (T : BlockTables K D) (i t : Params) (suffix shapes depth n : ℕ)
    (c : Cursor) (raw : ℕ) :
    (publicFrames T i t suffix shapes depth n c raw).size = rowSize i t T * depth := by
  have size (xs : List FrameLayout) : (layoutFrames T i t xs).size = rowSize i t T * xs.length := by
    induction xs with
    | nil => simp [layoutFrames, InputWords.empty]
    | cons x xs ih =>
      change rowSize i t T + (layoutFrames T i t xs).size = _
      rw [ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
  exact (size _).trans (congrArg (rowSize i t T * ·) (publicLayouts_length ..))

/-- Every selected history visits precisely the public sequence of numeric layouts. -/
theorem Encodes.layouts_eq {n depth r : ℕ} {L : Level n T.degree (T.inputLanes r depth)}
    {F : Level (T.outputBases depth n) T.degree r} {N : L.Network K} {P : F.Network K}
    {h : VertexIteration T r depth L F} {xs : List (Stage T v)} (enc : Encodes v r h N P xs)
    (c : Cursor) (raw shapes : ℕ) (packed : PackedInputs xs)
    (head : ∀ s ss, xs = s :: ss → s.cursor = c ∧ s.raw = raw ∧ s.shapes = shapes) :
    xs.map Stage.layoutArgs = publicLayouts T r shapes depth n c raw := by
  induction enc generalizing c raw with
  | nil => rfl
  | @cons k n L A F block rest N M P s ss choice first later ih =>
    obtain ⟨sc, sr, sh⟩ := head s ss rfl
    let x : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    have current : s.layoutArgs = x := by
      simp only [Stage.layoutArgs, x, first.nodes, first.suffix, sc, sr, sh]
    change s.layoutArgs :: ss.map Stage.layoutArgs = x :: _
    refine congrArg₂ List.cons current ?_
    cases ss with
    | nil =>
      have zero : k = 0 := later.length.symm
      subst k
      rfl
    | cons u us =>
      obtain ⟨uc, uu, ush, more⟩ := packed
      apply ih _ _ more
      intro b bs eq
      cases eq
      have un := later.first.1
      change u.cursor = x.nextCursor T (T.nextBases n) ∧
        u.raw = raw + x.indexWords T ∧ u.shapes = shapes
      rw [← current, ← un, ← sr, ← sh]
      exact ⟨uc, uu, ush⟩

/-- The actual register rows are the serialization of this public sequence. -/
theorem frameWords_layouts (i t : Params) (xs : List (Stage T v)) :
    frameWords i t xs = layoutFrames T i t (xs.map Stage.layoutArgs) := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    cases ss <;> exact congrArg (InputWords.append _) ih

theorem Encodes.frameWords_eq {n depth r : ℕ} {L : Level n T.degree (T.inputLanes r depth)}
    {F : Level (T.outputBases depth n) T.degree r} {N : L.Network K} {P : F.Network K}
    {h : VertexIteration T r depth L F} {xs : List (Stage T v)} (enc : Encodes v r h N P xs)
    (i t : Params) (c : Cursor) (raw shapes : ℕ) (packed : PackedInputs xs)
    (head : ∀ s ss, xs = s :: ss → s.cursor = c ∧ s.raw = raw ∧ s.shapes = shapes) :
    frameWords i t xs = publicFrames T i t r shapes depth n c raw := by
  rw [frameWords_layouts, enc.layouts_eq c raw shapes packed head]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
