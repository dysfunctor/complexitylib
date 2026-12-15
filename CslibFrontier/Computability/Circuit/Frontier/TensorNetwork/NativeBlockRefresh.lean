/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockOutput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWidthTable

/-!
# Refresh after a complete nonempty shrinking schedule

The composed program installs the port tables and refreshes the network described by the
terminal width and route tapes. Every level's shrinking records survive in the output memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep BitString PortRefresh RotationMap
open RefreshNumbering

/-- Execute every shrinking level and the selected refresh with a single program. -/
theorem exists_refresh_program : ∃ (i t : Params)
    (program : {port restored pad edges : ℕ} → {D : Type} →
      RotationMap (Fin (2 ^ port)) D → (Slot D pad ≃ Fin restored) → (D ≃ Fin edges) →
      (j : ℕ) → (js : List ℕ) → Code .exact (registers i t js + 93)),
    ∀ {K D : Type} [Field K] [Fintype D] (S : ShrinkGrid K)
      (w port tail shapes : ℕ) (js : List ℕ)
      {n j restored pad edges raw gridSize selector slack : ℕ}
      {rate : ℚ} {A : Level n (2 ^ j) (shrinkBits j (laneBits port tail js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port tail js)}
      {Z : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + tail)}
      (c : Cursor) (step : ShrinkVertexStep A B) (after : ShrinkVertexHistory port tail js B Z)
      (N : A.Network K) (M : Z.Network K) (mem : ℕ → ℕ),
      let x : Data (registers i t js) := ⟨arguments S i t port tail shapes js n j c, mem⟩
      let arena := finalArena S port tail js n j c
      let nodes := beforeRefresh (j :: js) n
      let out := 2 ^ port
      let arcs := nodes * out * 2 ^ (port + tail)
      let widths₂ := arena.widths
      let routes₂ := arena.routes
      let restoredArcs := nodes * 2 ^ port * restored * 2 ^ tail
      let wt := routes₂ + arcs
      let rt := wt + out * restored
      let maxima := rt + out * restored
      let regions := nodes * 2 ^ tail
      let copies := maxima + regions
      let hdr := copies + regions
      let inputs : NativeIndexedPayload.Sources := ⟨copies, raw⟩
      let pay := hdr + 2 * (nodes * 2 ^ tail)
      let outWidth := pay + (nodes * 2 ^ tail) * (out * edges)
      let outRoute := outWidth + restoredArcs
      let F : NativeHandoff.Arrays := ⟨⟨widths₂, wt, hdr, pay, outWidth⟩, ⟨routes₂, rt, outRoute⟩⟩
      let W := (S.fieldFactor + 1) ^ (j :: js).length * (c.widthBound + 1)
      ∀ (ports : RotationMap (Fin (2 ^ port)) D) (hn : 2 ≤ 2 ^ port)
        (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
        (edgeNumbers : D ≃ Fin edges) (refreshTerm : (plan Z M).PortTerm (G := ports) (K := K))
        (indexed : refreshTerm.IndexedPayload restored gridSize selector rate slack),
      Ready S c shapes step after N M mem → GridBounds S w → Room S w port tail js n j c →
      x.Bounded w → selector * gridSize ≠ 0 →
      raw + (nodes * 2 ^ tail) * (out * edges) ≤ c.base →
      (∀ v g (s : Fin (2 ^ port)) (e : D),
        mem (raw + (NativeIndexedPayload.regionNumber v g * (out * edges) +
          (s.val * edges + (edgeNumbers e).val))) = ((indexed.indices (v, g)).val (s, e)).val) →
      (∀ a, Fits w ((termNetwork Z M hn nl slots refreshTerm).width a)) →
      Fits w (NativeShape.wordEnvelope F nodes port tail restored edges gridSize selector W) →
      let refresh := NativePortTables.handoffInitial F maxima inputs nodes port tail restored edges
        gridSize selector (slots (.inl ())).val mem
      ∃ z, ExecWithin w (program ports slots edgeNumbers j js)
          (NativeOrdered.banks x refresh.regs) z
          (blockTime i t port restored edges tail js n j) ∧
        NativePortTables.Stored ports slots edgeNumbers F z.mem ∧
        NativeWidths.Selected refreshTerm edgeNumbers F.widths z.mem ∧
        (∀ a, z.mem (outWidth + (arcNumber _ _ _ a).val) =
          (termNetwork Z M hn nl slots refreshTerm).width a) ∧
        (∀ a, z.mem (outRoute + (arcNumber _ _ _ a).val) =
          (arcNumber _ _ _ ((Z.refresh ports hn nl slots).route a)).val) ∧
        (∀ a, z.mem (widths₂ + (arcNumber _ _ _ a).val) =
          M.width a) ∧
        (∀ a, z.mem (routes₂ + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (Z.route a)).val) ∧
        (∀ addr < c.base, z.mem addr = mem addr) ∧ Retained S (.cons step after) N M c z.mem ∧
        RoutesRetained S (.cons step after) c z.mem := by
  obtain ⟨i, t, blk, shrink⟩ := exists_program
  refine ⟨i, t, fun {port} {_} {_} {_} {_} ports slots edgeNumbers j js =>
    NativeOrdered.followedBy (blk port j js) (NativePortTables.handoffCode ports slots edgeNumbers),
    ?_⟩
  intro K D inst finD S w port tail shapes js n j restored pad edges raw gridSize selector slack
    rate A B Z c step after N M mem x arena nodes out arcs widths₂ routes₂ restoredArcs wt rt
    maxima regions copies hdr inputs pay outWidth outRoute F W ports hn nl slots edgeNumbers
    refreshTerm indexed ready grid blockRoom fit den indexEnd refreshFields wordFit
    refreshFit refresh
  obtain ⟨y, first, ws, rs, old, history, routing⟩ :=
    shrink S w port tail shapes js c step after N M mem ready grid blockRoom fit
  obtain ⟨size, sep, lower⟩ := final_layout S port tail js n j c
  change arena.count = arcs at size
  change widths₂ + arena.count = routes₂ at sep
  change c.base ≤ routes₂ at lower
  have below : c.base ≤ wt := lower.trans (Nat.le_add_right ..)
  have maxHdr : maxima ≤ hdr := by dsimp only [hdr, copies]; omega
  have maxOut : maxima ≤ outWidth := by dsimp only [outWidth, pay]; omega
  have firstTape : widths₂ + arcs ≤ wt := by dsimp only [wt]; omega
  have wt_le_rt : wt ≤ rt := Nat.le_add_right ..
  have rt_le_max : rt ≤ maxima := Nat.le_add_right ..
  have wt_le_max := wt_le_rt.trans rt_le_max
  have layout : NativeHandoff.Layout F nodes port tail restored edges :=
    ⟨⟨firstTape.trans (wt_le_max.trans maxOut), rt_le_max.trans maxOut,
      Nat.le_add_right pay _, le_refl outWidth⟩,
      wt_le_max.trans maxOut, maxOut, le_refl outRoute⟩
  have shapeLayout : NativeIndexedPayload.Layout inputs F.widths nodes port tail edges :=
    ⟨le_refl hdr, indexEnd.trans (below.trans (wt_le_max.trans maxHdr)), le_refl pay⟩
  have before : NativePortTables.HandoffLayout F maxima inputs nodes port tail restored edges :=
    ⟨firstTape, le_refl wt, indexEnd.trans below, le_refl rt, le_refl maxima, le_refl copies⟩
  have childBound (a) : M.width a ≤ W :=
    (Nat.le_succ _).trans (width_of_tape S (.cons step after) N M _ ready.matched
      c.widthBound ready.bounded a)
  obtain ⟨z, last, templates, metadata, restoredW, restoredR, keep⟩ :=
    NativePortTables.handoff_exec Z M ports hn nl slots refreshTerm indexed edgeNumbers F maxima W
      inputs y.mem before shapeLayout layout (fun v g s e =>
        (old _ ((Nat.add_lt_add_left (NativeIndexedPayload.index_lt v g s (edgeNumbers e))
          raw).trans_le indexEnd)).trans (refreshFields v g s e)) ws rs den childBound
      refreshFit wordFit
  have nextRun : ExecWithin w (NativePortTables.handoffCode ports slots edgeNumbers)
      ⟨refresh.regs, y.mem⟩ z (NativePortTables.time port restored +
        (NativeShape.time nodes port tail + (NativeIndexedPayload.time nodes port tail edges +
          ((5 * out + 56) * restoredArcs + 4)))) :=
    last
  obtain ⟨final, run, same⟩ := NativeOrdered.followedBy_exec first nextRun
  have earlier (a : ℕ) (ha : a < wt) : final.mem a = y.mem a :=
    (congrFun same a).trans (keep a ha)
  have frame (addr : ℕ) (ha : addr < arena.routes + arena.count) : final.mem addr = y.mem addr :=
    earlier addr (by dsimp only [wt, routes₂]; rwa [size] at ha)
  refine ⟨final, run, same.symm ▸ templates, same.symm ▸ metadata,
    fun a => (congrFun same _).trans (restoredW a),
    fun a => (congrFun same _).trans (restoredR a), ?_, ?_,
    fun a ha => (earlier a (ha.trans_le below)).trans (old a ha),
    retained_of_frame S port tail js step after N M c frame history,
    routes_retained_of_frame S port tail js step after c frame routing⟩
  · intro a
    have h : (arcNumber _ _ _ a).val < arcs := (arcNumber _ _ _ a).isLt
    exact (earlier _ (by dsimp only [wt]; omega)).trans (ws a)
  · intro a
    have h : (arcNumber _ _ _ a).val < arcs := (arcNumber _ _ _ a).isLt
    exact (earlier _ (by dsimp only [wt]; omega)).trans (rs a)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
