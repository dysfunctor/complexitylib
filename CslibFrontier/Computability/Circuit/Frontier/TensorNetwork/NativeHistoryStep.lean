/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkTransition
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkHistoryTape

/-!
# Executing an interior level of the selected shrinking history

The numbered widths and the remaining physical guess tape describe the same child.
The next level receives its graph arrays, bounded memory, width bound and original
shape table, while all earlier records remain below the new allocation frontier.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeShrinkTransition

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

/-- Advance the actual typed history by one shrinking step on its contiguous guess tape. -/
theorem exists_history_step : ∃ (k k₁ k₂ C H : ℕ)
    (program : ℕ → ℕ → Code .exact (Prefix k + (Suffix k₁ k₂ + Suffix k₁ k₂))),
    ∀ {K : Type} [Field K] (S : ShrinkGrid K)
      {n j next port suffix w base wb R guesses shapes : ℕ} {js : List ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next (laneBits port suffix js)))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next (laneBits port suffix js))}
      {D : Level ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ tagBits (2 ^ next))
        (2 ^ js.headD port) (laneBits port suffix js)}
      {Z : Level (beforeRefresh js ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ tagBits (2 ^ next)))
        (2 ^ port) (port + suffix)}
      (T : Tables) (step : ShrinkVertexStep A B) (nextStep : ShrinkVertexStep B D)
      (later : ShrinkVertexHistory port suffix js D Z) (N : A.Network K) (M : Z.Network K)
      (historyTape : PayloadTape (guessRows port suffix (j :: next :: js) n)) (mem : ℕ → ℕ),
      let tail := laneBits port suffix js
      let r := shrinkBits next tail
      let out := 2 ^ next
      let src := arcCount n j r
      let bundles := bundleCount n j r
      let q := Geometry.quarter (2 ^ j)
      let m := bundles * (3 * q)
      let desc := base + 2 * src + bundles + 2 * src + src + src
      let L : NativePayloadLevel.Tables := ⟨desc, guesses, shapes, desc + m * 4⟩
      let table := L.widths + m * 8
      let dst := table + 16
      let arcs := (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r
      let base₂ := dst + arcs * 6
      let nodes := n * 2 ^ tagBits (2 ^ j)
      let v := nodes * 2 ^ r
      let bd := nodes * out
      let darts₁ := NativeChildDartTable.dartBase base₂ v arcs
      let darts₂ := NativeChildDartTable.dartBase (darts₁ + arcs) v arcs
      let widths₂ := darts₂ + arcs
      let routes₂ := widths₂ + arcs
      let childGraph := NativeChildGraph.rawGraph (routes₂ + arcs) bd
      let labels := childGraph.inverse + bd
      let tables := NativeNextLabels.output childGraph nodes next labels
      let endAddr := NativeNextLabels.frontier nodes next labels
      let rest := guessRows port suffix (next :: js) nodes
      MatchesGuessTape S (.cons step (.cons nextStep later)) N M historyTape →
      (∀ i c, mem (guesses + i.val * 8 + c.val) = historyTape i c) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      wb + src ≤ base → (∀ e : Fin src, mem (wb + e.val) = N.width ((arcNumber n _ _).symm e)) →
      (∀ e, N.width e ≤ R) → Fits w (q * R) → Fits w (2 ^ shrinkBits j r) →
      Fits w (4 * (3 * q)) → Fits w 80 → guesses + (m + rest) * 8 ≤ base →
      shapes + (S.resolution + 1) * (S.resolution + 1) ≤ base →
      NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes mem →
      0 < S.resolution → 0 < S.power → Fits w (S.power * S.resolution) →
      Fits w endAddr →
      Fits w (NativePairedDarts.wordEnvelope n j r out base₂) → Fits w (2 ^ tagBits out) →
      (let W := (R + 1) * S.fieldFactor
       let D := 4 * R ^ 2
       Fits w W ∧ Fits w D ∧
         Fits w (31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D) ∧
         Fits w (80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance) ∧
         Fits w (m * (41 * W ^ 2))) →
      let prep := NativeOrdered.banks (NativePieceTable.initial k T n j r base wb mem)
        (NativeGraphAdmission.regs S m L)
      let args : Fin 10 → ℕ := ![L.widths, m, 0, 0, 0, 0, 0, 0, 0, 0]
      let start := NativeSelectedSlots.initial (NativeOrdered.banks
        (R := NativeOrdered.Registers k + 23 + 53) (S := 10) prep args)
        n j r out L.widths table dst
      let branch := fun b => (childInitial k₁ k₂ n j next tail dst desc base₂ T b mem).regs
      let initialState := NativeOrdered.banks start (Fin.append (branch false) (branch true))
      initialState.Bounded w →
      ∃ z, ExecWithin w (program j next)
          (NativeOrdered.banks start (Fin.append (branch false) (branch true))) z
          ((C * (src + bundles + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
            (bundles * (8 * q + 25 * (3 * q) + 17) + 8) + (225 * m + 7) +
            51 * m + 106 * arcs + 65) + (H * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) +
            20 * arcs + 15 * bd + 18 + NativeNextLabels.time nodes next + 2)) ∧
        tables.toTables.Allocated nodes out endAddr ∧ tables.toTables.Holds nextStep z.mem ∧
        Graph B tables z.mem ∧ (∀ a, Fits w (z.mem a)) ∧
        NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes z.mem ∧
        (∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
            (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
          term.order = relativeBundleOrder step.geometry ∧ step.layout = cheaperLayout term.width ∧
          (∃ grid : S.SelectedGridTerm (step.inputNetwork N) term, ∀ (i : Fin m) e,
            ((grid.choice (step.motifAt i)).val e).val =
              mem (guesses + i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) ∧
          (∀ m e, term.width m e ≤ (R + 1) * S.fieldFactor) ∧
          MatchesGuessTape S (.cons nextStep later) (step.outputNumbering.network term.network) M
            (fun i c => z.mem (guesses + m * 8 + i.val * 8 + c.val)) ∧
          (∀ a, (step.outputNumbering.network term.network).width a ≤ (R + 1) * S.fieldFactor) ∧
        (∀ a, z.mem (widths₂ + (arcNumber _ _ _ a).val) =
          (step.outputNumbering.network term.network).width a) ∧
        (∀ a (c : Fin 6), z.mem (dst + (step.slotRow.symm a).val * 6 + c.val) =
          NativeSlotRecord.fields step term.width a c) ∧
        (∀ (i : Fin m) (col : Fin 8), z.mem (L.widths + i.val * 8 + col.val) =
          term.width (step.motifAt i) (NativeAdmission.supplyOrder col)) ∧
        NativeGraphAdmission.DemandImage
          (fun i => term.order.demandAt (step.inputNetwork N).width (step.motifAt i)) desc z.mem ∧
        NativePieceTable.PieceImage step N desc z.mem) ∧
        (∀ a, z.mem (routes₂ + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
        NativePairedDarts.DepartureImage step darts₁ z.mem ∧
        (∀ i : Fin m, z.mem (desc + i.val * 4 + 2) =
          (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) ∧
        (∀ a < base, z.mem a = mem a) ∧
        z.regs (Fin.castAdd _ (Fin.castAdd 78 (Fin.castAdd 3
          (Fin.natAdd (NativeOrdered.Registers k + 23 + 53) NativeLayout.result)))) =
            step.layout.toNat ∧
        z.regs (Fin.castAdd _ (Fin.castAdd 78 (Fin.castAdd 3 (Fin.castAdd 10
          (Fin.natAdd (NativeOrdered.Registers k + 23) NativePayloadLevel.result))))) = 1 := by
  obtain ⟨k, k₁, k₂, C, H, p, build⟩ := exists_builder
  refine ⟨k, k₁, k₂, C, H, p, ?_⟩
  intro K inst S n j next port suffix w base wb R guesses shapes js A B D Z T step nextStep
    later N M historyTape mem tail r out src bundles quarter m desc L table dst arcs base₂ nodes
    v bd darts₁ darts₂ widths₂ routes₂ childGraph labels tables endAddr rest matched stored
    alloc graph wbEnd widths bounded mass lanes stride big guessEnd shapeEnd shape pos powPos
    span room envelope tagFit budget prep args start branch initialState inputFit
  obtain ⟨term, order, selected, grid, words, nextTape⟩ :=
    MatchesGuessTape.read_cons S step (.cons nextStep later) N M historyTape mem matched stored
  have startFit : start.Bounded w := by
    refine ⟨fun i => ?_, inputFit.2⟩
    exact (Fin.append_left start.regs (Fin.append (branch false) (branch true)) i) ▸
      (inputFit.1 (Fin.castAdd _ i))
  have guessCap : guesses + m * 8 + rest * 8 ≤ base := by
    simpa only [Nat.add_mul, Nat.add_assoc] using guessEnd
  obtain ⟨z, run, owned, ready, routed, ws, rs, departures, rows, ids, supplies, demandImage,
    pieceImage, old, layoutBit, accept⟩ :=
    build S T step nextStep N mem term grid order selected words alloc graph wbEnd widths bounded
      mass lanes stride big (by omega : guesses + m * 8 ≤ base) shapeEnd shape pos powPos
      span room envelope tagFit budget startFit
  have nextShape : NativeGridAdmission.Holds S.resolution (fun u => (S.shape u).bound)
      shapes z.mem := by
    intro u
    have h := (finProdFinEquiv (u .ab, u .cd)).isLt
    have h' : (u .ab).val * (S.resolution + 1) + (u .cd).val <
        (S.resolution + 1) * (S.resolution + 1) := by
      simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using h
    exact (old _ ((Nat.add_lt_add_left h' shapes).trans_le shapeEnd)).trans (shape u)
  refine ⟨z, run, owned, ready, routed, (run.bounded inputFit).2, nextShape,
    ⟨term, order, selected, ⟨grid, words⟩,
      NativeGraphAdmission.selected_supply_le step N term grid bounded,
      nextTape z.mem (fun a _ ha => old a (ha.trans_le guessCap)),
      ?_, ws, rows, supplies, demandImage, pieceImage⟩, rs, departures, ids, old, layoutBit, accept⟩
  intro a
  change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm a) ≤ _
  have eq : term.width = fun m => (grid.choice m).width := funext grid.width_eq
  rw [eq]
  exact S.paddedField_le term.order (step.inputNetwork N).width (fun arc => bounded _)
    step.layout grid.direction grid.choice (step.outputNumbering.edges.symm a)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeShrinkTransition
