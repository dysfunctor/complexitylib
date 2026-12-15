/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionVisit
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Public rows and tape reads of the deciding iteration

A row is determined before the input memory is chosen. All row and guess reads are protected
by the same lower memory boundary throughout the loop.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock PortRefresh RotationMap
open RefreshNumbering

variable {K D : Type} [Fintype D] (T : BlockTables K D)

def nextSuffix (r : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => some (T.inputLanes r k)

def readTape (e : D ≃ Fin (Fintype.card D)) (r shapes : ℕ) (mem : ℕ → ℕ) :
    (k n : ℕ) → Cursor → ℕ → T.IterationTape r k n
  | 0, _, _, _ => ()
  | k + 1, n, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    (tapeAt T e f mem, readTape e r shapes mem k (T.nextBases n)
      (f.nextCursor T (T.nextBases n)) (raw + f.indexWords T))

/-- The public runtime budget includes the graph link for every interior visit. -/
def iterationClock (i t : Params) (r shapes : ℕ) :
    (k n : ℕ) → Cursor → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, n, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    fullClock T i t f + (if k = 0 then 0 else nextGraphTime (T.nextBases n)
      (T.degrees.headD T.port) + 3) + iterationClock i t r shapes k (T.nextBases n)
        (f.nextCursor T (T.nextBases n)) (raw + f.indexWords T)

theorem row_state (i t : Params) (f : FrameLayout) (next : Option ℕ) (mem : ℕ → ℕ) :
    rowState T i t f next mem = ⟨(rowState T i t f next (fun _ => 0)).regs, mem⟩ := by
  unfold rowState initialState
  simp only [NativeOrdered.banks]
  rw [RefreshNumbering.NativeGraphAdmission.initial_regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem]

/-- Public address and arithmetic bounds, independent of the row's contents. -/
structure RowLimits (i t : Params) (w low base : ℕ) (f : FrameLayout) : Prop where
  limits : FrameLimits T w f
  below : low ≤ f.cursor.base
  rowEnd : base + rowSize T i t ≤ low
  guesses : f.cursor.guesses + guessRows T.port f.suffix T.degrees f.n * 8 ≤ low
  indices : f.raw + beforeRefresh T.degrees f.n * 2 ^ f.suffix * (2 ^ T.port * Fintype.card D) ≤ low

/-- The stored row contains the actual register image and satisfies its public bounds. -/
structure RowReady (i t : Params) (w low base : ℕ) (f : FrameLayout) (next : Option ℕ)
    (mem : ℕ → ℕ) : Prop extends RowLimits T i t w low base f where
  row : ∀ a, mem (base + a.val) = (rowState T i t f next (fun _ => 0)).regs a

/-- Numeric and row conditions along the same frame sequence as the existing packed inputs. -/
def Schedule (i t : Params) (w low r shapes : ℕ) (mem : ℕ → ℕ) :
    (k n base : ℕ) → Cursor → ℕ → Prop
  | 0, _, _, _, _ => True
  | k + 1, n, rowBase, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    RowReady T i t w low rowBase f (nextSuffix T r k) mem ∧
      (∀ next, nextSuffix T r k = some next → LinkRoom T w f next) ∧
      Schedule i t w low r shapes mem k (T.nextBases n) (rowBase + rowSize T i t)
        (f.nextCursor T (T.nextBases n)) (raw + f.indexWords T)

/-- At positive depth only the first block needs a supplied input graph. The linked
visits produce all subsequent graphs from the preceding refreshed routes. -/
def Starts (r shapes : ℕ) (mem : ℕ → ℕ) (c : Cursor) {n : ℕ} :
    (k : ℕ) → (L : Level n T.degree (T.inputLanes r k)) → L.Network K → Prop
  | 0, _, _ => True
  | k + 1, L, N => Root T.grid c shapes T.port (T.inputLanes r k) n mem T.degrees L N

namespace RowReady

variable {T} {i t : Params} {w low base : ℕ} {f : FrameLayout} {next : Option ℕ}
  {initial mem : ℕ → ℕ} (row : RowReady T i t w low base f next initial)
  (frame : ∀ a < low, mem a = initial a)

include row frame in
theorem loaded : (⟨fun a => mem (base + a.val), mem⟩ : Data (rowSize T i t)) =
    rowState T i t f next mem := by
  rw [row_state]
  refine Data.ext ?_ rfl
  funext a
  exact (frame _ ((Nat.add_lt_add_left a.isLt base).trans_le row.rowEnd)).trans (row.row a)

include row frame in
theorem tape (e : D ≃ Fin (Fintype.card D)) : tapeAt T e f mem = tapeAt T e f initial := by
  refine Prod.ext (funext fun j => funext fun col => ?_) (funext fun x => funext fun edge => ?_)
  · apply frame
    have h := j.isLt
    have hc := col.isLt
    have endAt := row.guesses
    omega
  · apply frame
    let v := regionIndex (beforeRefresh T.degrees f.n) f.suffix x
    let a := BundlePlan.NativeRegionAdmission.arcOrder e edge
    have endAt := row.indices
    have bound := Nat.mul_le_mul_right (2 ^ T.port * Fintype.card D) v.isLt
    rw [Nat.succ_mul] at bound
    have col := a.isLt
    change f.raw + v.val * (2 ^ T.port * Fintype.card D) + a.val < low
    omega

include row frame in
theorem bounded (fit : ∀ addr, Fits w (mem addr)) : (rowState T i t f next mem).Bounded w :=
  row.loaded frame ▸ ⟨fun a => fit (base + a.val), fit⟩

include row frame in
theorem entry {A : Level f.n T.degree (laneBits T.port f.suffix T.degrees)} (N : A.Network K)
    (root : Root T.grid f.cursor f.shapes T.port f.suffix f.n mem T.degrees A N)
    (fit : ∀ addr, Fits w (mem addr)) : Entry T i t w f A N mem :=
  ⟨row.limits, root, bounded_left (bounded_left (bounded_left (row.bounded frame fit)))⟩

end RowReady

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
