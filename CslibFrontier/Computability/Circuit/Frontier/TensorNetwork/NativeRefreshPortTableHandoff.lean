/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables

/-!
# Refresh graph handoff with an installed public port template

This program writes the fixed port template, computes the region maxima and
copy counts, and restores the numbered graph of the same admitted refresh.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep PlacementTable
open NativeIndexedPayload (index_lt)
open NativeWidths (rowIndex)

/-- Public port tables follow both prior numbered tapes and the admitted index tape. -/
structure HandoffLayout (T : NativeHandoff.Arrays) (maxima : ℕ)
    (src : NativeIndexedPayload.Sources) (n p r restored edges : ℕ) : Prop where
  oldWidth : T.widths.oldWidth + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.template
  oldRoute : T.routes.oldRoute + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.template
  indices : src.indices + (n * 2 ^ r) * (2 ^ p * edges) ≤ T.widths.template
  widthEnd : T.widths.template + 2 ^ p * restored ≤ T.routes.template
  routeEnd : T.routes.template + 2 ^ p * restored ≤ maxima
  maximaEnd : maxima + n * 2 ^ r ≤ src.copies

/-- The installed templates and the earlier input tapes fit the shape handoff layout. -/
theorem HandoffLayout.toShape {n p r restored edges maxima : ℕ}
    {T : NativeHandoff.Arrays} {src : NativeIndexedPayload.Sources}
    (layout : HandoffLayout T maxima src n p r restored edges) :
    NativeShape.HandoffInputs T maxima src n p r restored edges := by
  have route_le : T.routes.template ≤ maxima := (Nat.le_add_right ..).trans layout.routeEnd
  have width_le := ((Nat.le_add_right ..).trans layout.widthEnd).trans route_le
  exact ⟨⟨layout.oldWidth.trans width_le, layout.oldRoute.trans width_le⟩,
    layout.widthEnd.trans route_le, layout.routeEnd, layout.indices.trans width_le,
    layout.maximaEnd⟩

variable {n p r restored pad edges B s C : ℕ} {D K : Type}

/-- The only literals specific to the port graph are in the fixed template installer. -/
def handoffCode (ports : RotationMap (Fin (2 ^ p)) D) (slots : Slot D pad ≃ Fin restored)
    (edgeNumbers : D ≃ Fin edges) : Code .exact 93 :=
  NativeOrdered.followedBy (code ports slots edgeNumbers) NativeShape.handoffCode

/-- Public initialization needs only the physical addresses and numeric parameters. -/
def handoffInitial (T : NativeHandoff.Arrays) (maxima : ℕ)
    (src : NativeIndexedPayload.Sources) (n p r restored edges B s external : ℕ)
    (mem : ℕ → ℕ) : Data 93 :=
  NativeOrdered.banks (initial T mem)
    (NativeShape.handoffInitial T maxima src n p r restored edges B s external mem).regs

open NativeOrdered (fits_append)

private theorem HandoffLayout.maxima_le_route {maxima : ℕ}
    {T : NativeHandoff.Arrays} {src : NativeIndexedPayload.Sources}
    (inputs : HandoffLayout T maxima src n p r restored edges)
    (shape : NativeIndexedPayload.Layout src T.widths n p r edges)
    (layout : NativeHandoff.Layout T n p r restored edges) :
    maxima ≤ T.routes.route :=
    ((Nat.le_add_right ..).trans inputs.maximaEnd).trans
      (((Nat.le_add_right ..).trans shape.copies).trans
        (((Nat.le_add_right ..).trans shape.headers).trans
          (((Nat.le_add_right ..).trans layout.widths.payload).trans
            ((Nat.le_add_right ..).trans layout.widthEnd))))

/-- Adding the template installer preserves the existing public word envelope. -/
theorem handoffInitial_bounded {w external maxima W : ℕ}
    (T : NativeHandoff.Arrays) (src : NativeIndexedPayload.Sources) (mem : ℕ → ℕ)
    (inputs : HandoffLayout T maxima src n p r restored edges)
    (shape : NativeIndexedPayload.Layout src T.widths n p r edges)
    (layout : NativeHandoff.Layout T n p r restored edges)
    (ext : external < restored)
    (hm : ∀ a, Fits w (mem a))
    (fit : Fits w (NativeShape.wordEnvelope T n p r restored edges B s W)) :
    (handoffInitial T maxima src n p r restored edges B s external mem).Bounded w := by
  obtain ⟨arena, valueRoom⟩ := NativeShape.wordEnvelope_fits T fit
  have oneFit : Fits w 1 := valueRoom.of_le (by omega)
  have max_le_route := inputs.maxima_le_route shape layout
  have atRoute : Fits w T.routes.template := arena.of_le
    (((Nat.le_add_right ..).trans inputs.routeEnd).trans
      (max_le_route.trans (Nat.le_add_right ..)))
  have atWidth : Fits w T.widths.template :=
    atRoute.of_le ((Nat.le_add_right ..).trans inputs.widthEnd)
  have bank {a : ℕ} (ha : Fits w a) (i : Fin 3) :
      Fits w ((writerInput a mem).regs i) := by
    fin_cases i <;> first | assumption | exact fits_zero _
  have ⟨shapeRegs, _⟩ := NativeShape.handoffInitial_bounded T src mem
    inputs.toShape shape layout ext hm fit
  refine ⟨?_, hm⟩
  exact fits_append (fits_append (bank atWidth) (bank atRoute)) shapeRegs

variable [Field K] [Fintype D] {rate : ℚ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
  (term : (plan L N).PortTerm (G := ports) (K := K))

/-- The selected refreshed graph now consumes only the actual old graph and admitted indices. -/
theorem handoff_exec {w : ℕ} (indexed : term.IndexedPayload restored B s rate C)
    (edgeNumbers : D ≃ Fin edges) (T : NativeHandoff.Arrays) (maxima W : ℕ)
    (src : NativeIndexedPayload.Sources) (mem : ℕ → ℕ)
    (inputs : HandoffLayout T maxima src n p r restored edges)
    (shape : NativeIndexedPayload.Layout src T.widths n p r edges)
    (layout : NativeHandoff.Layout T n p r restored edges)
    (indices : ∀ v g (port : Fin (2 ^ p)) (edge : D),
      mem (src.indices + (NativeIndexedPayload.regionNumber v g * (2 ^ p * edges) +
        (port.val * edges + (edgeNumbers edge).val))) =
          ((indexed.indices (v, g)).val (port, edge)).val)
    (oldWidth : ∀ a, mem (T.widths.oldWidth + (arcNumber _ _ _ a).val) = N.width a)
    (oldRoute : ∀ a, mem (T.routes.oldRoute + (arcNumber _ _ _ a).val) =
      (arcNumber _ _ _ (L.route a)).val)
    (den : s * B ≠ 0) (bound : ∀ e, N.width e ≤ W)
    (fit : Fits w (NativeShape.wordEnvelope T n p r restored edges B s W))
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    let arcs := n * 2 ^ p * restored * 2 ^ r
    ∃ y, ExecWithin w (handoffCode ports slots edgeNumbers)
      (handoffInitial T maxima src n p r restored edges B s (slots (.inl ())).val mem) y
      (time p restored + (NativeShape.time n p r +
        (NativeIndexedPayload.time n p r edges + ((5 * 2 ^ p + 56) * arcs + 4)))) ∧
      Stored ports slots edgeNumbers T y.mem ∧
      NativeWidths.Selected term edgeNumbers T.widths y.mem ∧
      (∀ a, y.mem (T.widths.width + (arcNumber _ _ _ a).val) =
        (termNetwork L N hn nl slots term).width a) ∧
      (∀ a, y.mem (T.routes.route + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((L.refresh ports hn nl slots).route a)).val) ∧
      ∀ a < T.widths.template, y.mem a = mem a := by
  intro arcs
  obtain ⟨room, valueRoom⟩ := NativeShape.wordEnvelope_fits T fit
  have width_le_route : T.widths.template ≤ T.routes.template :=
    (Nat.le_add_right ..).trans inputs.widthEnd
  have route_le_max : T.routes.template ≤ maxima := (Nat.le_add_right ..).trans inputs.routeEnd
  have width_le_max := width_le_route.trans route_le_max
  have max_le_route := inputs.maxima_le_route shape layout
  have instRoom := room.of_le (inputs.routeEnd.trans (max_le_route.trans (Nat.le_add_right ..)))
  obtain ⟨a, inst, table, frame⟩ := exec ports slots edgeNumbers T mem inputs.widthEnd instRoom
  have kept (k : ℕ) (hk : k < T.widths.template) : a.mem k = mem k :=
    frame k (.inl hk) (.inl (hk.trans_le width_le_route))
  have idx v g (port : Fin (2 ^ p)) (edge : D) :
      a.mem (src.indices + (NativeIndexedPayload.regionNumber v g * (2 ^ p * edges) +
        (port.val * edges + (edgeNumbers edge).val))) =
          ((indexed.indices (v, g)).val (port, edge)).val := by
    have below := (Nat.add_lt_add_left (index_lt v g port (edgeNumbers edge))
      src.indices).trans_le inputs.indices
    exact (kept _ below).trans (indices v g port edge)
  have oldW (e : Arc n (2 ^ p) (p + r)) :
      a.mem (T.widths.oldWidth + (arcNumber _ _ _ e).val) = N.width e :=
    (kept _ ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le inputs.oldWidth)).trans (oldWidth e)
  have oldR (e : Arc n (2 ^ p) (p + r)) :
      a.mem (T.routes.oldRoute + (arcNumber _ _ _ e).val) =
        (arcNumber _ _ _ (L.route e)).val :=
    (kept _ ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le inputs.oldRoute)).trans (oldRoute e)
  obtain ⟨b, refreshRun, selected, outWidths, outRoutes, preserved⟩ :=
    NativeShape.handoff_exec L N ports hn nl slots term indexed edgeNumbers T maxima W src a.mem
      inputs.toShape shape layout idx oldW oldR table.width table.route den bound valueRoom room
      wordFit
  let ext := (slots (.inl ())).val
  let regs := (NativeShape.handoffInitial T maxima src n p r restored edges B s ext mem).regs
  obtain ⟨y, run, same⟩ := NativeOrdered.followedBy_exec (regs := regs) inst refreshRun
  have installed : Stored ports slots edgeNumbers T y.mem := by
    constructor
    · intro port slot
      have below := ((Nat.add_lt_add_left (rowIndex port slot) _).trans_le inputs.widthEnd).trans_le
        route_le_max
      rw [same, preserved _ below, table.width]
    · intro port slot
      have below := (Nat.add_lt_add_left (rowIndex port slot) _).trans_le inputs.routeEnd
      rw [same, preserved _ below, table.route]
  refine ⟨y, run, installed, same.symm ▸ selected, ?_, ?_, ?_⟩
  · rw [same]
    exact outWidths
  · rw [same]
    exact outRoutes
  · intro k hk
    rw [same, preserved _ (hk.trans_le width_le_max), kept _ hk]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables
