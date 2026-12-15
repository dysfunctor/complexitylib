/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmittedChildSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets

/-!
# From an admitted shrinking payload to the next weighted graph

One program reads the parent graph and candidate width words. The computed layout
selects the registers for numbering and labeling the child on the same memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeShrinkTransition

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

/-- Registers used to check a payload and materialize its physical child slots. -/
abbrev Prefix (k : ℕ) := NativeSelectedSlots.Registers k

/-- Registers used for two dart ranks, the numbered child graph, and its next labels. -/
abbrev Suffix (k₁ k₂ : ℕ) := ((NativeChildRankProducer.Registers k₁ + 14) +
  (NativeChildRankProducer.Registers k₂ + 14)) + 34 + 50

/-- Both possible suffix configurations use the same public dimensions and addresses. -/
@[expose] def childInitial (k₁ k₂ n j next tail slotBase descBase base : ℕ) (T : Tables)
    (flag : Bool) (mem : ℕ → ℕ) : Data (Suffix k₁ k₂) :=
  let r := shrinkBits next tail
  let out := 2 ^ next
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let v := nodes * 2 ^ r
  let bd := nodes * out
  let arcs := bd * 2 ^ r
  let src := NativeChildDartTable.dartBase base v arcs
  let second := src + arcs
  let dst := NativeChildDartTable.dartBase second v arcs
  let wb := dst + arcs
  let rb := wb + arcs
  let child := NativeChildGraph.rawGraph (rb + arcs) bd
  let labels := child.inverse + bd
  let x₁ := NativeChildDartTable.initial k₁ n j r out v arcs slotBase descBase base T flag mem
  let x₂ := NativeChildDartTable.initial k₂ n j r out v arcs slotBase descBase second T flag mem
  let finish := NativeNumberedChild.initial nodes next tail src dst slotBase wb rb child mem
  let labelStart := NativeNextLabels.initial child nodes next labels mem
  NativeOrdered.banks (NativeOrdered.banks (NativeOrdered.banks x₁ x₂.regs) finish.regs)
    labelStart.regs

/-- A register initialized to zero in the first branch of the numbering pass. -/
def zeroReg (k₁ k₂ : ℕ) : Fin (Suffix k₁ k₂) :=
  Fin.castAdd 50 (Fin.natAdd ((NativeChildRankProducer.Registers k₁ + 14) +
    (NativeChildRankProducer.Registers k₂ + 14)) (Fin.castAdd 14 (Fin.castAdd 10 (0 : Fin 10))))

/-- The dispatch test can read this zero before the first branch starts. -/
theorem zeroReg_eq (k₁ k₂ n j next tail slots desc base : ℕ) (T : Tables)
    (mem : ℕ → ℕ) :
    (childInitial k₁ k₂ n j next tail slots desc base T false mem).regs (zeroReg k₁ k₂) = 0 := by
  simp only [childInitial, zeroReg, NativeNumberedChild.initial, NativeOrdered.banks,
    Fin.append_left, Fin.append_right, NativeChildScatter.initial]
  rfl

/-- The public register arguments of the child pass are independent of memory. -/
theorem childInitial_with_memory (k₁ k₂ n j next tail slots desc base : ℕ) (T : Tables)
    (flag : Bool) (old mem : ℕ → ℕ) :
    childInitial k₁ k₂ n j next tail slots desc base T flag mem =
      ⟨(childInitial k₁ k₂ n j next tail slots desc base T flag old).regs, mem⟩ := by
  rfl

/-- Given a represented child, the single execution verifies its guess, produces the exact
numbered widths and routes, and initializes all the tables needed for its next admission. -/
theorem exists_builder : ∃ (k k₁ k₂ C H : ℕ)
    (program : ℕ → ℕ → Code .exact (Prefix k + (Suffix k₁ k₂ + Suffix k₁ k₂))),
    ∀ {K : Type} [Field K] (S : ShrinkGrid K)
      {n j next tail newOut w base wb R guesses shapes : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
      {D : Level ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ tagBits (2 ^ next)) newOut tail}
      (T : Tables) (step : ShrinkVertexStep A B) (nextStep : ShrinkVertexStep B D)
      (N : A.Network K) (mem : ℕ → ℕ),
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
      ∀ (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
          (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
        (grid : S.SelectedGridTerm (step.inputNetwork N) term),
      term.order = relativeBundleOrder step.geometry → step.layout = cheaperLayout term.width →
      (∀ (i : Fin m) e, ((grid.choice (step.motifAt i)).val e).val =
        mem (guesses + i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      wb + src ≤ base → (∀ e : Fin src, mem (wb + e.val) = N.width ((arcNumber n _ _).symm e)) →
      (∀ e, N.width e ≤ R) → Fits w (q * R) → Fits w (2 ^ shrinkBits j r) →
      Fits w (4 * (3 * q)) → Fits w 80 → guesses + m * 8 ≤ base →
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
      start.Bounded w →
      ∃ z, ExecWithin w (program j next)
          (NativeOrdered.banks start (Fin.append (branch false) (branch true))) z
          ((C * (src + bundles + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
            (bundles * (8 * q + 25 * (3 * q) + 17) + 8) + (225 * m + 7) +
            51 * m + 106 * arcs + 65) + (H * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) +
            20 * arcs + 15 * bd + 18 + NativeNextLabels.time nodes next + 2)) ∧
        tables.toTables.Allocated nodes out endAddr ∧ tables.toTables.Holds nextStep z.mem ∧
        Graph B tables z.mem ∧
        (∀ a, z.mem (widths₂ + (arcNumber _ _ _ a).val) =
          (step.outputNumbering.network term.network).width a) ∧
        (∀ a, z.mem (routes₂ + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
        NativePairedDarts.DepartureImage step darts₁ z.mem ∧
        (∀ a (c : Fin 6), z.mem (dst + (step.slotRow.symm a).val * 6 + c.val) =
          NativeSlotRecord.fields step term.width a c) ∧
        (∀ i : Fin m, z.mem (desc + i.val * 4 + 2) =
          (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) ∧
        (∀ (i : Fin m) (col : Fin 8), z.mem (L.widths + i.val * 8 + col.val) =
          term.width (step.motifAt i) (NativeAdmission.supplyOrder col)) ∧
        NativeGraphAdmission.DemandImage
          (fun i => term.order.demandAt (step.inputNetwork N).width (step.motifAt i)) desc z.mem ∧
        NativePieceTable.PieceImage step N desc z.mem ∧
        (∀ a < base, z.mem a = mem a) ∧
        z.regs (Fin.castAdd _ (Fin.castAdd 78 (Fin.castAdd 3
          (Fin.natAdd (NativeOrdered.Registers k + 23 + 53) NativeLayout.result)))) =
            step.layout.toNat ∧
        z.regs (Fin.castAdd _ (Fin.castAdd 78 (Fin.castAdd 3 (Fin.castAdd 10
          (Fin.natAdd (NativeOrdered.Registers k + 23) NativePayloadLevel.result))))) = 1 := by
  obtain ⟨k, C, p, buildSlots⟩ := NativeSelectedSlots.exists_builder
  obtain ⟨k₁, k₂, H, q, build⟩ := NativeChildGraph.exists_labeled_builder
  let result : Fin (Prefix k) := Fin.castAdd 78 (Fin.castAdd 3
    (Fin.natAdd (NativeOrdered.Registers k + 23 + 53) NativeLayout.result))
  refine ⟨k, k₁, k₂, C, H, fun j next =>
    NativeSelectedSlots.dispatch (p j (2 ^ next)) result (q next) (zeroReg k₁ k₂), ?_⟩
  intro K inst S n j next tail newOut w base wb R guesses shapes A B D T step nextStep N mem
    r out src bundles quarter m desc L table dst arcs base₂ nodes v bd darts₁ darts₂ widths₂
    routes₂ childGraph labels tables endAddr term grid order selected tape
    alloc graph wbEnd widths bounded mass lanes stride big gEnd sEnd shape resPos powPos span
    endFit envelope tagFit budget prep args start branch startFit
  have words := NativePairedDarts.wordBounds envelope
  obtain ⟨_, idx, child, matchRows, physical⟩ := NativeSelectedSlots.exists_selected_index
    S step N term grid (fun i c => mem (guesses + i.val * 8 + c.val)) tape
  obtain ⟨y, run, rows, ids, supplies, demandImage, pieceImage, old, picked, accepted⟩ :=
    buildSlots S T step N mem idx child term grid order selected matchRows physical
      startFit.2 alloc graph wbEnd widths bounded mass lanes stride big gEnd sEnd shape resPos
      powPos span words.base words.degree budget
  have le : base ≤ base₂ := NativeBlock.base_before_rankBase n j r out base
  have below : desc + m * 4 ≤ base₂ := NativeBlock.descriptors_before_rankBase n j r out base
  rw [order] at demandImage
  have image : NativeBlock.Rows step (NativeBlock.arena n j r out base) term.width N y.mem :=
    ⟨rows, ids, supplies, demandImage, pieceImage⟩
  obtain ⟨z, run₂, ready, owned, routed, ws, rs, departures, keep⟩ :=
    build step nextStep N term T y.mem (run.bounded startFit).2
      image.slot image.motif (alloc.mono le) (T.holds_of_agree step alloc graph old)
      (le_refl base₂) below endFit envelope tagFit
  obtain ⟨last, both, same, regs⟩ := NativeSelectedSlots.dispatch_exec result (zeroReg k₁ k₂)
    branch (zeroReg_eq ..) run step.layout picked (· = z.mem) ⟨z, run₂, rfl⟩
  have saved := image.of_frame keep
  refine ⟨last, both, ?_⟩
  rw [same, order]
  exact ⟨ready, owned, routed, ws, rs, departures, saved.cuts, saved.motif, saved.supply,
    saved.demand, saved.pieces, fun a ha => (keep a (ha.trans_le le)).trans (old a ha),
    (regs _).trans picked, (regs _).trans accepted⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeShrinkTransition
