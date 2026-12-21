/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Entering a shrinking block from a numbered route array

A preceding program, such as the port refresh, supplies the numbered route.
The base extractor and both labeling passes initialize the next shrinking admission
while preserving earlier widths, history cells and the preceding register bank.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels

open WordRAM PlacementTable ShrinkVertexStep

/-- Append base extraction and both label computations to a producer of numbered routes. -/
def afterRoute {R : ℕ} (p : Code .exact R) (j : ℕ) : Code .exact ((R + 14) + 50) :=
  NativeOrdered.followedBy (NativeOrdered.followedBy p NativeRoutedBase.code) (code j)

/-- Public arguments of the graph extractor and the label initializer. -/
@[expose] def routeInitial {R : ℕ} (x : Data R) (n j r rb base : ℕ) : Data ((R + 14) + 50) :=
  let bd := n * 2 ^ j
  let G := NativeChildGraph.rawGraph base bd
  let args := NativeRoutedBase.initial G rb bd (2 ^ shrinkBits j r) (2 ^ j) x.mem
  let next := initial G n j (G.inverse + bd) x.mem
  NativeOrdered.banks (NativeOrdered.banks x args.regs) next.regs

/-- The same run that computes a numbered route can initialize the first shrinking graph
of the following block. All existing words below the new workspace survive. -/
theorem afterRoute_exec {R n j r out w t rb base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    {p : Code .exact R} {x y : Data R} (run : ExecWithin w p x y t)
    (routes : ∀ a, y.mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (A.route a)).val) :
    let bd := n * 2 ^ j
    let G := NativeChildGraph.rawGraph base bd
    let labels := G.inverse + bd
    let tables := output G n j labels
    let endAddr := frontier n j labels
    rb + bd * 2 ^ shrinkBits j r ≤ base → Fits w endAddr →
    Fits w (2 ^ shrinkBits j r) → Fits w (2 ^ tagBits (2 ^ j)) →
    ∃ z, ExecWithin w (afterRoute p j) (routeInitial x n j r rb base) z
        (t + (15 * bd + 2) + time n j) ∧
      tables.toTables.Allocated n (2 ^ j) endAddr ∧ tables.toTables.Holds step z.mem ∧
      Graph A tables z.mem ∧ (∀ a < base, z.mem a = y.mem a) ∧
      ∀ i, z.regs (Fin.castAdd 50 (Fin.castAdd 14 i)) = y.regs i := by
  intro bd G labels tables endAddr routeEnd room lanes _tags
  have lim : labels ≤ endAddr := by
    change labels ≤ labels + 2 * (n * 2 ^ j) + n + n + length (2 ^ j)
    omega
  obtain ⟨a, raw, graph, frame⟩ := NativeRoutedBase.exec A G y.mem
    (fun i => by rw [← Level.arcNumber_zero]; exact routes _) routeEnd
    (le_refl _) (le_refl _) (room.of_le lim)
  let args := NativeRoutedBase.initial G rb bd (2 ^ shrinkBits j r) (2 ^ j) x.mem
  obtain ⟨b, both, right, left⟩ := NativeOrdered.followedBy_exec_banks (regs := args.regs) run raw
  have same : b.mem = a.mem := congrArg Data.mem right
  obtain ⟨c, make, ready, held, routed, keep⟩ :=
    exec step G b.mem (same.symm ▸ graph) (base := labels)
      (by dsimp [labels, G, NativeChildGraph.rawGraph, bd]; omega) le_rfl
      (by dsimp [labels, G, NativeChildGraph.rawGraph, bd]; omega) room lanes
  obtain ⟨z, finish, last, saved⟩ := NativeOrdered.followedBy_exec_banks
    (regs := (initial G n j labels x.mem).regs) both make
  have zc := congrArg Data.mem last
  refine ⟨z, finish, ready, zc.symm ▸ held, zc.symm ▸ routed, ?_,
    fun i => (congrFun saved _).trans (congrFun left i)⟩
  intro i hi
  have low : i < labels := by change i < (base + bd + bd) + bd; omega
  exact (congrFun zc _).trans ((keep i low).trans ((congrFun same i).trans (frame i (.inl hi))))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels
