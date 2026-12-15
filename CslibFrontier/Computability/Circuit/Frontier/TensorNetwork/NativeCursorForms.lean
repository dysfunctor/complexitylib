/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLayoutGrowth
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels

/-!
# Fixed expressions for shrinking cursors and arenas
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
namespace RegisterForms

open WordRAM Geometry ShrinkVertexStep ForbiddenRows LayoutExpression

variable {α K : Type} {A : Subsemiring (α → ℕ)}

structure Graph (T : α → Tables) : Prop where
  colors : Word A (fun x => (T x).colors)
  offsets : Word A (fun x => (T x).offsets)
  targets : Word A (fun x => (T x).targets)
  shifts : Word A (fun x => (T x).shifts)

structure CursorData (c : α → Cursor) : Prop where
  graph : Graph (A := A) (fun x => (c x).graph)
  base : Word A (fun x => (c x).base)
  widths : Word A (fun x => (c x).widths)
  guesses : Word A (fun x => (c x).guesses)
  widthBound : Word A (fun x => (c x).widthBound)

structure ArenaData (a : α → Arena) : Prop where
  motifs : Word A (fun x => (a x).motifs)
  desc : Word A (fun x => (a x).desc)
  slots : Word A (fun x => (a x).slots)
  count : Word A (fun x => (a x).count)
  ranks : Word A (fun x => (a x).rankBase)
  widths : Word A (fun x => (a x).widths)
  routes : Word A (fun x => (a x).routes)

theorem arenaData (j out : ℕ) {n r base : α → ℕ}
    (hn : Word A n) (hr : Dimension A r) (hb : Word A base) :
    ArenaData (A := A) (fun x => arena (n x) j (r x) out (base x)) := by
  have eq : (fun x => arena (n x) j (r x) out (base x)) =
      (fun x => ArenaSetup.layout (ArenaSetup.scales j out) (n x * 2 ^ r x) (base x)) :=
    funext fun _ => (ArenaSetup.layout_eq ..).symm
  rw [eq]
  constructor <;> dsimp only [ArenaSetup.layout] <;> layout_arithmetic

theorem lanes (port : ℕ) (js : List ℕ) {r : α → ℕ} (hr : Dimension A r) :
    Dimension A (fun x => laneBits port (r x) js) := by
  have eq : (fun x => laneBits port (r x) js) = (fun x => laneBits port 0 js + r x) :=
    funext fun _ => laneBits_eq ..
  rw [eq]
  exact (Dimension.literal _).add hr

/-- Enlarging a lane dimension by the fixed fields of one shrink also preserves its span. -/
theorem shrinkDimension (next : ℕ) {tail : α → ℕ} (ht : Dimension A tail) :
    Dimension A (fun x => shrinkBits next (tail x)) :=
  (Dimension.literal (2 * 2 ^ next + 1)).add
    ((Dimension.literal next).add ((Dimension.literal (tagBits (2 ^ next))).add ht))

theorem advanceData (S : ShrinkGrid K) (j next : ℕ) {c : α → Cursor} {n tail : α → ℕ}
    (hc : CursorData (A := A) c) (hn : Word A n) (ht : Dimension A tail) :
    CursorData (A := A) (fun x => advance S (c x) (n x) j next (tail x)) := by
  have hr := shrinkDimension next ht
  obtain ⟨_, base, width, guesses, bound⟩ := hc
  obtain ⟨motifs, _, _, count, _, widths, routes⟩ :=
    arenaData j (2 ^ next) hn hr base
  constructor
  · constructor <;>
      dsimp only [advance, NativeChildGraph.rawGraph, NativeNextLabels.output,
        NativeNextLabels.labelBase, Arrays.toTables] <;> layout_arithmetic
  all_goals
    dsimp only [advance, NativeChildGraph.rawGraph, NativeNextLabels.frontier,
      NativeNextLabels.scratchBase, NativeNextLabels.labelBase]
    layout_arithmetic

end RegisterForms
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
namespace LayoutForms

open WordRAM Geometry ShrinkVertexStep ForbiddenRows LayoutExpression

variable {α K : Type} {v : ℕ} {env : α → Fin v → ℕ}

abbrev Graph (T : α → Tables) := RegisterForms.Graph (A := scalars env) T

abbrev CursorData (c : α → Cursor) := RegisterForms.CursorData (A := scalars env) c

abbrev ArenaData (a : α → Arena) := RegisterForms.ArenaData (A := scalars env) a

theorem arenaData (j out : ℕ) {n r base : α → ℕ}
    (hn : Scalar env n) (hr : Scalar env r) (hb : Scalar env base) :
    ArenaData (env := env) (fun x => arena (n x) j (r x) out (base x)) :=
  RegisterForms.arenaData (A := scalars env) j out hn (Scalar.dimension hr) hb

theorem lanes (port : ℕ) (js : List ℕ) {r : α → ℕ} (hr : Scalar env r) :
    Scalar env (fun x => laneBits port (r x) js) :=
  (RegisterForms.lanes (A := scalars env) port js (Scalar.dimension hr)).value

theorem advanceData (S : ShrinkGrid K) (j next : ℕ) {c : α → Cursor} {n tail : α → ℕ}
    (hc : CursorData (env := env) c) (hn : Scalar env n) (ht : Scalar env tail) :
    CursorData (env := env) (fun x => advance S (c x) (n x) j next (tail x)) :=
  RegisterForms.advanceData (A := scalars env) S j next hc hn (Scalar.dimension ht)

end LayoutForms
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
