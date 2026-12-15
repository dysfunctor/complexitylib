/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionInputs

/-!
# Memory used by the deciding loop before its first visit

The only public words needed across bit unpacking are the initial graph tables and the
register rows. These lemmas transport the entry conditions across exactly those reads.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

/-- The six public arrays read when entering a nonempty shrinking block. -/
structure RootTables (P : ℕ → Prop) (c : Cursor) (shapes n degree bits resolution : ℕ) : Prop where
  colors : ∀ a : Fin n, P (c.graph.colors + a.val)
  offsets : ∀ a : Fin n, P (c.graph.offsets + a.val)
  targets : ∀ a : Fin n, ∀ b : Fin degree, P (c.graph.targets + (a.val * degree + b.val))
  shifts : ∀ a : Fin n, ∀ b : Fin degree, P (c.graph.shifts + (a.val * degree + b.val))
  widths : ∀ a : Fin (n * degree * 2 ^ bits), P (c.widths + a.val)
  grid : ∀ a b : Fin (resolution + 1), P (shapes + (a.val * (resolution + 1) + b.val))

private theorem root_frame {K : Type} (S : ShrinkGrid K) (c : Cursor) (shapes p suffix n : ℕ)
    (ds : List ℕ) {A : Level n (2 ^ ds.headD p) (laneBits p suffix ds)} (N : A.Network K)
    {mem mem' : ℕ → ℕ} {P : ℕ → Prop} (eq : ∀ a, P a → mem' a = mem a)
    (tables : RootTables P c shapes n (2 ^ ds.headD p) (laneBits p suffix ds) S.resolution)
    (root : Root S c shapes p suffix n mem ds A N) : Root S c shapes p suffix n mem' ds A N := by
  cases ds with
  | nil => exact root
  | cons j js =>
    obtain ⟨F, step, old⟩ := root
    refine ⟨F, step, old.allocated, ⟨?_, ?_, ?_, ?_⟩, old.widthEnd, ?_, old.bounded,
      old.guessesEnd, old.shapesEnd, ?_⟩
    · exact fun a => (eq _ (tables.colors a)).trans (old.holds.color a)
    · exact fun a => (eq _ (tables.offsets a)).trans (old.holds.offset a)
    · exact fun a b => (eq _ (tables.targets a b)).trans (old.holds.target a b)
    · exact fun a b => (eq _ (tables.shifts a b)).trans (old.holds.shift a b)
    · exact fun e => (eq _ (tables.widths (arcNumber _ _ _ e))).trans (old.widthAt e)
    · exact fun z => (eq _ (tables.grid (z .ab) (z .cd))).trans (old.shapesAt z)

variable {K D : Type} [Fintype D] (T : BlockTables K D)

theorem starts_of_frame {mem mem' : ℕ → ℕ} {P : ℕ → Prop} {r shapes n depth : ℕ} {c : Cursor}
    {A : Level n T.degree (T.inputLanes r depth)} {N : A.Network K}
    (start : Starts T r shapes mem c depth A N) (eq : ∀ a, P a → mem' a = mem a)
    (tables : RootTables P c shapes n T.degree (T.inputLanes r depth) T.grid.resolution) :
    Starts T r shapes mem' c depth A N := by
  cases depth with
  | zero => trivial
  | succ k =>
    exact root_frame T.grid c shapes T.port (T.inputLanes r k) n T.degrees N eq tables start

theorem schedule_of_frame {i t : Params} {mem mem' : ℕ → ℕ} {r shapes w low depth n base raw : ℕ}
    {c : Cursor} (schedule : Schedule T i t w low r shapes mem depth n base c raw)
    (eq : ∀ a, base ≤ a → a < base + rowSize T i t * depth → mem' a = mem a) :
    Schedule T i t w low r shapes mem' depth n base c raw := by
  induction depth generalizing base n raw c with
  | zero => trivial
  | succ k ih =>
    obtain ⟨row, next, tail⟩ := schedule
    rw [Nat.mul_succ] at eq
    refine ⟨{ row with row := fun a => (eq _ (Nat.le_add_right ..) ?_).trans (row.row a) },
      next, ih tail ?_⟩
    · have h := a.isLt
      omega
    · intro a lo hi
      apply eq <;> omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
