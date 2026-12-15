/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmittedChildSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner

/-!
# Terminal shrink from the selected history tape

Before a port refresh, the last shrinking level has a port prefix followed by the
remaining lanes. Its parent admission and its two numbered scatter passes share
one memory, including the records needed for later tensor lookup.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalTransition

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- Both possible suffix configurations use the same public dimensions and addresses. -/
@[expose] def childInitial (k₁ k₂ n j r out slotBase descBase base : ℕ) (T : Tables)
    (flag : Bool) (mem : ℕ → ℕ) : Data (NativeTerminalChild.Registers k₁ k₂) :=
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let v := nodes * 2 ^ r
  let bd := nodes * out
  let arcs := bd * 2 ^ r
  let src := NativeChildDartTable.dartBase base v arcs
  let second := src + arcs
  let dst := NativeChildDartTable.dartBase second v arcs
  let wb := dst + arcs
  let rb := wb + arcs
  let x₁ := NativeChildDartTable.initial k₁ n j r out v arcs slotBase descBase base T flag mem
  let x₂ := NativeChildDartTable.initial k₂ n j r out v arcs slotBase descBase second T flag mem
  let widths := NativeChildScatter.initial arcs src (slotBase + 5) 6 wb mem
  let routes := NativeChildScatter.initial arcs src dst 1 rb mem
  NativeOrdered.banks (NativeOrdered.banks x₁ x₂.regs) (NativeOrdered.banks widths routes.regs).regs

/-- A register initialized to zero in the first branch of the numbering pass. -/
def zeroReg (k₁ k₂ : ℕ) : Fin (NativeTerminalChild.Registers k₁ k₂) :=
  Fin.natAdd ((NativeChildRankProducer.Registers k₁ + 14) +
    (NativeChildRankProducer.Registers k₂ + 14)) (Fin.castAdd 10 (0 : Fin 10))

/-- The dispatch test can read this zero before the first branch starts. -/
theorem zeroReg_eq (k₁ k₂ n j r out slots desc base : ℕ) (T : Tables)
    (mem : ℕ → ℕ) :
    (childInitial k₁ k₂ n j r out slots desc base T false mem).regs (zeroReg k₁ k₂) = 0 := by
  simp only [childInitial, zeroReg, NativeOrdered.banks,
    Fin.append_left, Fin.append_right, NativeChildScatter.initial]
  rfl

/-- The public register arguments of the child pass are independent of memory. -/
theorem childInitial_with_memory (k₁ k₂ n j r out slots desc base : ℕ) (T : Tables)
    (flag : Bool) (old mem : ℕ → ℕ) :
    childInitial k₁ k₂ n j r out slots desc base T flag mem =
      ⟨(childInitial k₁ k₂ n j r out slots desc base T flag old).regs, mem⟩ := by
  rfl

/-- Register count of the admission prefix and both possible terminal numbering banks. -/
abbrev Registers (k k₁ k₂ : ℕ) := NativeSelectedSlots.Registers k +
  (NativeTerminalChild.Registers k₁ k₂ + NativeTerminalChild.Registers k₁ k₂)

/-- Check the selected history cells and emit the terminal numbered widths and routes.
The program specializes only to public degrees and uses the computed layout bit. -/
theorem exists_builder : ∃ (k k₁ k₂ C H : ℕ)
    (program : ℕ → ℕ → Code .exact (Registers k k₁ k₂)),
    ∀ {K : Type} [Field K] (S : ShrinkGrid K)
      {n j r out w base wb R guesses shapes : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (T : Tables) (step : ShrinkVertexStep A B)
      (N : A.Network K) (mem : ℕ → ℕ),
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
      let darts₁ := NativeChildDartTable.dartBase base₂ v arcs
      let darts₂ := NativeChildDartTable.dartBase (darts₁ + arcs) v arcs
      let widths₂ := darts₂ + arcs
      let routes₂ := widths₂ + arcs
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
      0 < out → Fits w (routes₂ + arcs) →
      Fits w (NativePairedDarts.wordEnvelope n j r out base₂) →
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
      let branch := fun b => (childInitial k₁ k₂ n j r out dst desc base₂ T b mem).regs
      start.Bounded w →
      ∃ z, ExecWithin w (program j out)
          (NativeOrdered.banks start (Fin.append (branch false) (branch true))) z
          ((C * (src + bundles + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
            (bundles * (8 * q + 25 * (3 * q) + 17) + 8) + (225 * m + 7) +
            51 * m + 106 * arcs + 65) + (H * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) +
            20 * arcs + 16 + 2)) ∧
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
  obtain ⟨k, C, p, runAdmission⟩ := NativeSelectedSlots.exists_builder
  obtain ⟨k₁, k₂, H, q, build⟩ := NativeTerminalChild.exists_builder
  let result : Fin (NativeSelectedSlots.Registers k) := Fin.castAdd 78 (Fin.castAdd 3
    (Fin.natAdd (NativeOrdered.Registers k + 23 + 53) NativeLayout.result))
  refine ⟨k, k₁, k₂, C, H, fun j out =>
    NativeSelectedSlots.dispatch (p j out) result q (zeroReg k₁ k₂), ?_⟩
  intro K inst S n j r out w base wb R guesses shapes A B T step N mem
    src bundles quarter m desc L table dst arcs base₂ nodes v darts₁ darts₂ widths₂
    routes₂ term grid order selected tape alloc graph wbEnd widths bounded mass lanes stride
    big gEnd sEnd shape resPos powPos span pos endFit envelope budget prep args start branch
    startFit
  have words := NativePairedDarts.wordBounds envelope
  obtain ⟨_, idx, child, matchRows, physical⟩ := NativeSelectedSlots.exists_selected_index
    S step N term grid (fun i c => mem (guesses + i.val * 8 + c.val)) tape
  obtain ⟨y, run, rows, ids, supplies, demandImage, pieceImage, old, picked, accepted⟩ :=
    runAdmission S T step N mem idx child term grid order selected matchRows physical
      startFit.2 alloc graph wbEnd widths bounded mass lanes stride big gEnd sEnd shape resPos
      powPos span words.base words.degree budget
  have le : base ≤ base₂ := NativeBlock.base_before_rankBase n j r out base
  have below : desc + m * 4 ≤ base₂ := NativeBlock.descriptors_before_rankBase n j r out base
  rw [order] at demandImage
  have image : NativeBlock.Rows step (NativeBlock.arena n j r out base) term.width N y.mem :=
    ⟨rows, ids, supplies, demandImage, pieceImage⟩
  obtain ⟨z, run₂, ws, rs, departures, keep⟩ :=
    build step N term T y.mem (run.bounded startFit).2
      image.slot image.motif (alloc.mono le) (T.holds_of_agree step alloc graph old)
      (le_refl base₂) below pos envelope endFit
  obtain ⟨last, both, same, regs⟩ := NativeSelectedSlots.dispatch_exec result (zeroReg k₁ k₂)
    branch (zeroReg_eq ..) run step.layout picked (· = z.mem) ⟨z, run₂, rfl⟩
  have saved := image.of_frame keep
  refine ⟨last, both, ?_⟩
  rw [same, order]
  exact ⟨ws, rs, departures, saved.cuts, saved.motif, saved.supply,
    saved.demand, saved.pieces, fun a ha => (keep a (ha.trans_le le)).trans (old a ha),
    (regs _).trans picked, (regs _).trans accepted⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalTransition
