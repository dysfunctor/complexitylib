/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyRoot
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeInstalledIteration

/-!
# Bootstrap the first shrinking stage on the actual butterfly

The incoming network is the padded physical butterfly. Its width and route arrays are
written before graph extraction, coloring and labeling. The resulting memory meets every
input requirement of the selected first shrinking stage and keeps the input prefix intact.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM Geometry ShrinkVertexStep ForbiddenRows PlacementTable NativeBlock

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

/-- A stage reads exactly the original physical graph and network after numbering its arcs. -/
structure Root (s : Stage T v) {h : ℕ} (hh : 2 ≤ h)
    (N : (paddedButterflyLevel hh T.degree).Network K) : Prop where
  nodes : s.n = h
  lanes : shrinkBits (T.degrees.headD T.port) (laneBits T.port s.suffix T.degrees.tail) = h
  graph : HEq s.A (paddedButterflyLevel hh T.degree)
  network : HEq s.N N

/-- Widths, routes and graph workspace occupy three consecutive public intervals. -/
def rootBase (h d wb : ℕ) := wb + h * d * 2 ^ h + h * d * 2 ^ h

/-- The public register image also initializes route extraction and the two label passes. -/
def rootInitial (h j r port wb : ℕ) (mem : ℕ → ℕ) :=
  let rb := wb + h * 2 ^ j * 2 ^ h
  NativeNextLabels.routeInitial (initial h (2 ^ j) port wb rb mem) h j r rb (rootBase h (2 ^ j) wb)

/-- Width and routing initialization followed by graph preparation at the fixed starting degree. -/
def rootCode (j : ℕ) := NativeNextLabels.afterRoute code j

/-- The initial butterfly needs one dense arc scan and a graph initialization pass. -/
def rootTime (h j : ℕ) := (26 * (h * 2 ^ j * 2 ^ h) + 2) + nextGraphTime h j

theorem root_exec {s : Stage T v} {h : ℕ} (hh : 2 ≤ h)
    (N : (paddedButterflyLevel hh T.degree).Network K) (root : Root s hh N)
    (port wb : ℕ) (widths : ∀ a, N.width a = paddedButterflyWidth port a)
    {w low : ℕ} {i t : Params} {e : D ≃ Fin (Fintype.card D)} (mem : ℕ → ℕ)
    (input : s.Prepared i t e w low mem) (below : low ≤ wb)
    (cursor : s.cursor = entryCursor h (T.degrees.headD T.port) (rootBase h T.degree wb)
      wb s.cursor.guesses s.cursor.widthBound) :
    ∃ z, ExecWithin w (rootCode (T.degrees.headD T.port))
        (rootInitial h (T.degrees.headD T.port)
          (laneBits T.port s.suffix T.degrees.tail) port wb mem)
        z (rootTime h (T.degrees.headD T.port)) ∧
      Ready T.grid s.cursor s.shapes s.step s.after s.N s.M z.mem ∧
      ∀ a < wb, z.mem a = mem a := by
  let j := T.degrees.headD T.port
  let r := laneBits T.port s.suffix T.degrees.tail
  let m := h * T.degree * 2 ^ h
  let rb := wb + m
  let base := rootBase h T.degree wb
  have cfit : Fits w (entryCursor s.n j base wb s.cursor.guesses s.cursor.widthBound).base := by
    rw [root.nodes]
    exact cursor ▸ input.entryFit
  have ge : base ≤ (entryCursor s.n j base wb s.cursor.guesses s.cursor.widthBound).base := by
    change base ≤ (base + _ + _ + _) + _ + _ + _ + _
    omega
  obtain ⟨y, run, ws, rs, framed⟩ := exec hh (Nat.two_pow_pos j) port wb rb mem (le_refl _)
    (cfit.of_le ge)
  obtain ⟨wa, ra⟩ := Stage.transport_tapes root.nodes root.lanes root.graph root.network y.mem
    wb rb (fun a => (ws a).trans (widths a).symm) rs
  have wbLe : wb ≤ base := by dsimp only [base, rootBase]; omega
  have size : arcCount s.n j r = m := by
    change s.n * T.degree * 2 ^ shrinkBits j r = _
    rw [root.nodes, root.lanes]
  obtain ⟨matched, shape⟩ := input.read (fun a ha => framed a (.inl (ha.trans_le below)))
  obtain ⟨z, labels, ready, saved, _⟩ := after_routes_ready T.grid s.step s.after s.N s.M run
    base wb rb s.cursor.guesses s.shapes s.cursor.widthBound ra wa input.bounded matched shape
    (by rw [size]) (by rw [size]; rfl) (by rw [size]; exact Nat.le_add_right ..)
    (input.guessEnd.trans (below.trans wbLe)) (input.shapeEnd.trans (below.trans wbLe))
    cfit input.laneFit input.tagFit
  rw [root.nodes] at labels
  have cursorEq : s.cursor = entryCursor s.n j base wb s.cursor.guesses s.cursor.widthBound := by
    rw [root.nodes]; exact cursor
  exact ⟨z, labels, cursorEq.symm ▸ ready,
    fun a ha => (saved a (ha.trans_le wbLe)).trans (framed a (.inl ha))⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
