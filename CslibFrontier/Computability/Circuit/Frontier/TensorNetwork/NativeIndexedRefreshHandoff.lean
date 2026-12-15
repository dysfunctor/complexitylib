/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload

/-!
# Restore the numbered graph directly from the admitted refresh index tape

First produce the selected headers and width payload. The dense refresh
handoff then consumes those physical cells, keeping the exact same port
term available to the private evaluator.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeIndexedPayload

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep PlacementTable
open NativeWidths (rowIndex)

/-- The original graph and fixed public port templates precede the new selected metadata. -/
structure InputsBefore (T : NativeHandoff.Arrays) (n p r restored : ℕ) : Prop where
  oldWidth : T.widths.oldWidth + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.header
  oldRoute : T.routes.oldRoute + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.header
  widthTemplate : T.widths.template + 2 ^ p * restored ≤ T.widths.header
  routeTemplate : T.routes.template + 2 ^ p * restored ≤ T.widths.header

/-- The fixed program materializes both the admitted metadata and the refreshed graph. -/
def handoffCode : Code .exact 60 :=
  NativeOrdered.followedBy code NativeHandoff.code

/-- Separate banks allow the second phase to read the actual first phase's tape. -/
def handoffInitial (src : Sources) (T : NativeHandoff.Arrays)
    (n p r restored edges s external : ℕ) (mem : ℕ → ℕ) : Data 60 :=
  NativeOrdered.banks (initial src T.widths n p r edges s mem)
    (NativeHandoff.initial T n p r restored edges external mem).regs

variable {n p r restored pad edges B s C : ℕ} {D K : Type} [Field K] [Fintype D]
  {rate : ℚ} (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
  (term : (plan L N).PortTerm (G := ports) (K := K))

/-- Read raw admitted indices and copy counts, then emit the widths and routes of their
exact selected port term. All original graph and source-index cells are preserved. -/
theorem handoff_exec {w : ℕ} (indexed : term.IndexedPayload restored B s rate C)
    (edgeNumbers : D ≃ Fin edges) (src : Sources) (T : NativeHandoff.Arrays) (mem : ℕ → ℕ)
    (stored : Stored indexed edgeNumbers src mem) (shape : Layout src T.widths n p r edges)
    (layout : NativeHandoff.Layout T n p r restored edges) (before : InputsBefore T n p r restored)
    (oldWidth : ∀ a, mem (T.widths.oldWidth + (arcNumber _ _ _ a).val) = N.width a)
    (oldRoute : ∀ a, mem (T.routes.oldRoute + (arcNumber _ _ _ a).val) =
      (arcNumber _ _ _ (L.route a)).val)
    (widthTable : ∀ (port : Fin (2 ^ p)) (slot : Fin restored),
      mem (T.widths.template + (port.val * restored + slot.val)) =
        NativeWidths.payloadTag slots edgeNumbers port slot)
    (routeTable : ∀ (port : Fin (2 ^ p)) (slot : Fin restored),
      mem (T.routes.template + (port.val * restored + slot.val)) =
        localDestination ports slots port slot)
    (one : Fits w 1) (room : Fits w (T.routes.route + n * 2 ^ p * restored * 2 ^ r))
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    let arcs := n * 2 ^ p * restored * 2 ^ r
    ∃ y, ExecWithin w handoffCode
      (handoffInitial src T n p r restored edges s (slots (.inl ())).val mem) y
      (time n p r edges + ((5 * 2 ^ p + 56) * arcs + 4)) ∧
      NativeWidths.Selected term edgeNumbers T.widths y.mem ∧
      (∀ a, y.mem (T.widths.width + (arcNumber _ _ _ a).val) =
        (termNetwork L N hn nl slots term).width a) ∧
      (∀ a, y.mem (T.routes.route + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((L.refresh ports hn nl slots).route a)).val) ∧
      ∀ a < T.widths.header, y.mem a = mem a := by
  intro arcs
  have width_le_route : T.widths.width ≤ T.routes.route :=
    (Nat.le_add_right ..).trans layout.widthEnd
  have metaRoom := room.of_le (layout.widths.payload.trans
    (width_le_route.trans (Nat.le_add_right ..)))
  obtain ⟨b, metadataRun, selected, previous⟩ :=
    exec indexed edgeNumbers src T.widths mem stored shape one metaRoom
  have preserved (a : ℕ) (h : a < T.widths.header) : b.mem a = mem a :=
    previous a (.inl h) (.inl (h.trans_le ((Nat.le_add_right ..).trans shape.headers)))
  have oldWidth' (a) : b.mem (T.widths.oldWidth + (arcNumber _ _ _ a).val) = N.width a :=
    (preserved _ (lt_of_lt_of_le (Nat.add_lt_add_left (Fin.isLt _) _) before.oldWidth)).trans
      (oldWidth a)
  have oldRoute' (a) : b.mem (T.routes.oldRoute + (arcNumber _ _ _ a).val) =
      (arcNumber _ _ _ (L.route a)).val :=
    (preserved _ (lt_of_lt_of_le (Nat.add_lt_add_left (Fin.isLt _) _) before.oldRoute)).trans
      (oldRoute a)
  have widthTable' (port : Fin (2 ^ p)) (slot : Fin restored) :
      b.mem (T.widths.template + (port.val * restored + slot.val)) =
        NativeWidths.payloadTag slots edgeNumbers port slot :=
    (preserved _ ((Nat.add_lt_add_left (rowIndex port slot) _).trans_le before.widthTemplate)).trans
      (widthTable port slot)
  have routeTable' (port : Fin (2 ^ p)) (slot : Fin restored) :
      b.mem (T.routes.template + (port.val * restored + slot.val)) =
        localDestination ports slots port slot :=
    (preserved _ ((Nat.add_lt_add_left (rowIndex port slot) _).trans_le before.routeTemplate)).trans
      (routeTable port slot)
  obtain ⟨z, handoffRun, widths, routes, frame⟩ :=
    NativeHandoff.exec L N ports hn nl slots term edgeNumbers T b.mem oldWidth' oldRoute'
      widthTable' routeTable' selected layout room wordFit
  let regs := (NativeHandoff.initial T n p r restored edges (slots (.inl ())).val mem).regs
  obtain ⟨y, run, yz⟩ :=
    NativeOrdered.followedBy_exec (regs := regs) metadataRun handoffRun
  have early (a : ℕ) (ha : a < T.widths.width) : y.mem a = b.mem a :=
    (congrFun yz a).trans (frame a (.inl ha) (.inl (ha.trans_le width_le_route)))
  have indexedKept : NativeWidths.Selected term edgeNumbers T.widths y.mem := by
    constructor
    · intro v g
      have small := rowIndex v (equivFin r g)
      exact (early _ (by have := layout.widths.header; omega)).trans (selected.copies v g)
    · intro v g
      have small := rowIndex v (equivFin r g)
      exact (early _ (by have := layout.widths.header; omega)).trans (selected.headerWidth v g)
    · intro v g port edge
      have below := (Nat.add_lt_add_left (index_lt v g port (edgeNumbers edge))
        T.widths.payload).trans_le layout.widths.payload
      exact (early _ below).trans (selected.payload v g port edge)
  refine ⟨y, run, indexedKept, fun e => (congrFun yz _).trans (widths e),
    fun e => (congrFun yz _).trans (routes e), fun a ha => ?_⟩
  have beforeOut : T.widths.header ≤ T.widths.width := by
    have := layout.widths.header
    omega
  exact (early a (ha.trans_le beforeOut)).trans (preserved a ha)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeIndexedPayload
