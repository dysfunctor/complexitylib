/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshRoute
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWidthTable
import CslibFrontier.Computability.WordRAM.Call

/-!
# Dense handoff to the actual restored network

The width and route passes use the same preceding numbered graph and preserve
all their inputs. The same selected port term supplies every internal width.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeHandoff

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep

/-- Both refresh phase layouts, with separate output arrays. -/
structure Arrays where
  widths : NativeWidths.Arrays
  routes : NativeRoute.Arrays

/-- Widths come first. Both old input arrays and the fixed port tables precede them. -/
structure Layout (T : Arrays) (n p r restored edges : ℕ) : Prop where
  widths : NativeWidths.Below T.widths n p r restored edges
  oldRoute : T.routes.oldRoute + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.width
  template : T.routes.template + 2 ^ p * restored ≤ T.widths.width
  widthEnd : T.widths.width + n * 2 ^ p * restored * 2 ^ r ≤ T.routes.route

private abbrev widthBank : Fin 28 → Fin 45 := Fin.castAdd 17
private abbrev routeBank : Fin 17 → Fin 45 := Fin.natAdd 28

/-- Emit the width and route arrays at their public addresses. -/
def code : Code .exact 45 :=
  .seq (NativeWidths.code.rename widthBank) (NativeRoute.code.rename routeBank)

/-- The two passes have disjoint register banks and share the same input memory. -/
@[expose] def initial (T : Arrays) (n p r restored edges externalSlot : ℕ) (mem : ℕ → ℕ) :
    Data 45 :=
  let widths := NativeWidths.initial T.widths n p r restored edges externalSlot mem
  let routes := NativeRoute.initial T.routes n p r restored externalSlot mem
  ⟨Fin.append widths.regs routes.regs, mem⟩

variable {n p r restored pad edges : ℕ} {D K : Type} [Field K]
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
  (term : (plan L N).PortTerm (G := ports) (K := K))

/-- Run the complete dense refresh handoff on the prior numbered widths and routes. -/
theorem exec {w : ℕ} (edgeNumbers : D ≃ Fin edges) (T : Arrays) (mem : ℕ → ℕ)
    (oldWidth : ∀ a, mem (T.widths.oldWidth + (arcNumber _ _ _ a).val) = N.width a)
    (oldRoute : ∀ a, mem (T.routes.oldRoute + (arcNumber _ _ _ a).val) =
      (arcNumber _ _ _ (L.route a)).val)
    (widthTable : ∀ (port : Fin (2 ^ p)) (slot : Fin restored),
      mem (T.widths.template + (port.val * restored + slot.val)) =
        NativeWidths.payloadTag slots edgeNumbers port slot)
    (routeTable : ∀ (port : Fin (2 ^ p)) (slot : Fin restored),
      mem (T.routes.template + (port.val * restored + slot.val)) =
        localDestination ports slots port slot)
    (selected : NativeWidths.Selected term edgeNumbers T.widths mem)
    (layout : Layout T n p r restored edges)
    (room : Fits w (T.routes.route + n * 2 ^ p * restored * 2 ^ r))
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    let arcs := n * 2 ^ p * restored * 2 ^ r
    ∃ y, ExecWithin w code (initial T n p r restored edges (slots (.inl ())).val mem) y
      ((5 * 2 ^ p + 56) * arcs + 4) ∧
      (∀ a, y.mem (T.widths.width + (arcNumber _ _ _ a).val) =
        (termNetwork L N hn nl slots term).width a) ∧
      (∀ a, y.mem (T.routes.route + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((L.refresh ports hn nl slots).route a)).val) ∧
      ∀ a, (a < T.widths.width ∨ T.widths.width + arcs ≤ a) →
        (a < T.routes.route ∨ T.routes.route + arcs ≤ a) → y.mem a = mem a := by
  intro arcs
  let ext := (slots (.inl ())).val
  let x := initial T n p r restored edges ext mem
  let inputW := NativeWidths.initial T.widths n p r restored edges ext mem
  have widthStart : x.comap widthBank = inputW :=
    Data.ext (funext fun i => Fin.append_left ..) rfl
  have widthRoom := room.of_le (layout.widthEnd.trans (Nat.le_add_right ..))
  have putWidths := NativeWidths.exec L N ports hn nl slots term edgeNumbers T.widths mem
    oldWidth widthTable selected layout.widths widthRoom wordFit
  change ∃ y, ExecWithin w NativeWidths.code inputW y _ ∧ _ at putWidths
  rw [← widthStart] at putWidths
  obtain ⟨a, widthsRun, ⟨widths, wFrame⟩, regs⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 28 17) putWidths
  let inputR := NativeRoute.initial T.routes n p r restored ext a.mem
  have routeStart : a.comap routeBank = inputR := by
    refine Data.ext (funext fun i => ?_) rfl
    change a.regs (routeBank i) = _
    rw [regs (routeBank i) (fun k eq => (k.isLt.trans_le (Nat.le_add_right 28 i.val)).ne
      (congrArg Fin.val eq))]
    exact Fin.append_right ..
  have inputRoute (e) : a.mem (T.routes.oldRoute + (arcNumber _ _ _ e).val) =
      (arcNumber _ _ _ (L.route e)).val := by
    have below := (Nat.add_lt_add_left (arcNumber _ _ _ e).isLt _).trans_le layout.oldRoute
    exact (wFrame _ (.inl below)).trans (oldRoute e)
  have inputLocal (port : Fin (2 ^ p)) (slot : Fin restored) :
      a.mem (T.routes.template + (port.val * restored + slot.val)) =
        localDestination ports slots port slot := by
    have below := (Nat.add_lt_add_left (NativeWidths.rowIndex port slot) _).trans_le layout.template
    exact (wFrame _ (.inl below)).trans (routeTable port slot)
  have split : T.widths.width ≤ T.routes.route :=
    (Nat.le_add_right ..).trans layout.widthEnd
  have putRoutes := NativeRoute.exec L ports hn nl slots T.routes a.mem
    (fun a g => inputRoute (oldDart a g 0))
    (fun v i => inputLocal v (slots (.inr i)))
    (layout.oldRoute.trans split) (layout.template.trans split) room
  change ∃ y, ExecWithin w NativeRoute.code inputR y _ ∧ _ at putRoutes
  rw [← routeStart] at putRoutes
  obtain ⟨y, routesRun, ⟨routes, rFrame⟩, _⟩ :=
    ExecWithin.rename_post (Fin.natAdd_injective 17 28) putRoutes
  refine ⟨y, (widthsRun.seq routesRun).mono ?_, ?_, routes, fun k aw ar => ?_⟩
  · change (5 * 2 ^ p + 33) * arcs + 2 + (23 * arcs + 2) ≤
      (5 * 2 ^ p + 56) * arcs + 4
    simp only [Nat.add_mul]
    omega
  · intro e
    have below := (Nat.add_lt_add_left (arcNumber _ _ _ e).isLt _).trans_le layout.widthEnd
    exact (rFrame _ (.inl below)).trans (widths e)
  · exact (rFrame k ar).trans (wFrame k aw)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeHandoff
