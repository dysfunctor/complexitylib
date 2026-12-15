/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryAddressedJobFrame
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryTerminalRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPackedJobTape

/-!
# Tape bounds and native reads at selected numbered occurrences

Use the admitted numerical data from the actual selected term. The tape holds
the same addressed inputs as the local map, and its size is bounded by the
kernel's field envelope. On a whole terminal vertex the record numbering
gives the corresponding extent bound for one shared tape.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Cslib.WordRAM Compressor Finset Geometry SixPartyLayout NativeMotifInput

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K) (S : ShrinkGrid K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (data : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

/-- The tape for this selected map uses the actual kernel's bound for each word. -/
theorem nativeTape_extent_le {W : ℕ} (hW : 0 < W) (h : ∀ e, N.width e + 1 ≤ W) :
    (S.argumentLayout (data.direction m.motif) (data.choice m.motif).val m.party).extent ≤
      9 * (S.kernelFactor (2 ^ j) * W) := by
  let kernel := S.kernelWidths term.order (step.inputNetwork N).width
    data.direction data.choice data.fits step.layout out
  let input := inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute
  obtain ⟨_, fields, _⟩ := kernel.bounds W hW (fun e => h (input.edges.symm e))
  apply S.argumentExtent_le
  · intro e
    exact fields (ShrinkGrid.KernelField.supply m.motif e.val)
  · have target := fields (ShrinkGrid.KernelField.paddedDemand m.motif m.party)
    change (∑ _ : Fin (gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif)
      S.resolution S.power), targetWidth (fun e => S.power * (data.direction m.motif e).val)
        m.party) ≤ S.kernelFactor (2 ^ j) * W at target
    simpa only [sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using target

variable (reads : ContractionReads (step.Records v) K)
  (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
    (step.outputNumbering.nodes.symm v))
  (supply : SourceFields (term.width m.motif) m.party)

/-- The addressed supply words transported to the actual selected payload widths. -/
def nativeSupplyWords : SourceFields (data.choice m.motif).width m.party :=
  cast (congrArg (fun w => SourceFields w m.party) (data.width_eq m.motif))
    (step.supplyWords v N term reads m supply)

/-- The literal private argument tape prepared from the addressed inputs. -/
def nativeArgumentTape :
    BitString
      (S.argumentLayout (data.direction m.motif) (data.choice m.motif).val m.party).extent :=
  S.argumentTape (term.order.demandAt (step.inputNetwork N).width m.motif)
    (data.direction m.motif) (data.choice m.motif).val m.party
    (step.demandWord v N term reads a m) (step.nativeSupplyWords N S term data v m reads supply)

/-- The fixed frame using the constructed physical references gives the actual
coefficient factor at this party key. -/
theorem addressedMap_eq_packedFrame {cap count : ℕ}
    (bound : ∀ e, ((data.choice m.motif).val e).val ≤
      gridCopies (term.order.demandAt (step.inputNetwork N).width m.motif)
        S.resolution S.power * cap) (claim : Fin count → ℕ) :
    let z := data.direction m.motif
    let base := fun e => S.power * (z e).val
    let D := S.packedDescriptor z (data.choice m.motif).val m.party bound claim
    let tape := step.nativeArgumentTape N S term data v m reads a supply
    step.addressedMap v N term reads a m supply = reads.scalar (step.partyKey v m (.inl ()))
      (evalEntry (S.scalar z) (localEntry (S.shape z).width base m.party D.payload
        (D.fields (fun _ => false) tape) (D.demandField (fun _ => false) tape base rfl))) := by
  let old := term.order.demandAt (step.inputNetwork N).width m.motif
  let z := data.direction m.motif
  let payload := (data.choice m.motif).val
  let x := step.demandWord v N term reads a m
  let words := step.nativeSupplyWords N S term data v m reads supply
  exact step.addressedMap_eq_frame N S term data v reads a m supply (fun _ => false)
    (step.nativeArgumentTape N S term data v m reads a supply)
    bound (S.argumentSupply z payload m.party) (S.argumentTarget z payload m.party) claim
    (S.read_argumentSupply old z payload m.party x words)
    (S.read_argumentTarget old z payload m.party x words)

/-- The fixed processor on the prepared tape checks the exact admission and exponent
claim for this addressed map occurrence. -/
theorem nativeTape_exec {cap count w : ℕ} :
    let old := term.order.demandAt (step.inputNetwork N).width m.motif
    let u := gridCopies old S.resolution S.power
    let z := data.direction m.motif
    let payload := (data.choice m.motif).val
    let base := fun e => S.power * (z e).val
    let tape := step.nativeArgumentTape N S term data v m reads a supply
    ∀ (bound : ∀ e, (payload e).val ≤ u * cap) (claim : Fin count → ℕ)
      (shape : NativeScalar.Shape (S.shape z).width base)
      (index : EntryIndex (S.shape z).width base ≃ Fin count),
      shape.bits = cap → cap ≤ w → S.power ≤ w →
      Fits w (S.frameSizes (u := u) z m.party cap count).endpoint →
      let D := S.packedDescriptor z payload m.party bound claim
      InputFits w (words D (fun _ => false) tape shape index) →
      ∃ b ticks : ℕ, b ≤ 1 ∧
        ticks ≤ 41 * (u * S.power) + 99 * (u * cap) + 394 * u + 14 * count + 849 ∧
        Executes w NativeRawLocalJob.processor
          (.init (frameWords (compileFrame D (fun _ => false) shape index, List.ofFn tape)))
          b ticks ∧ (b = 1 ↔ ∃ labels,
          S.partyEntryLabels old z (data.fits m.motif) payload m.party
            (step.demandWord v N term reads a m)
            (step.nativeSupplyWords N S term data v m reads supply) = some labels ∧
          ∀ e, claim (index e) = exponent labels e) := by
  intro old u z payload base tape bound claim shape index hShape hCap hPower hEndpoint D hFits
  exact S.packedFrame_exec old z (data.fits m.motif) payload m.party bound claim
    (step.demandWord v N term reads a m)
    (step.nativeSupplyWords N S term data v m reads supply)
    shape index hShape hCap hPower hEndpoint hFits

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.VertexIteration

open SixPartyLayout.NativeMotifInput

variable {K D : Type} [Fintype D] {B : BlockTables K D} {r t n : ℕ}
  {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
  (history : VertexIteration B r t L F)

/-- The whole terminal record family can address a single shared tape, with the
product bound given by its record count and field envelope. -/
theorem exists_terminalFieldTape (v : NumberedPosition (B.outputBases t n) r)
    (width : (history.terminalRecords (RecordFamily.original _)).Address v → ℕ)
    (W : ℕ) (width_le : ∀ a, width a ≤ W) :
    ∃ (count : ℕ) (layout : FieldTape
      ((history.terminalRecords (RecordFamily.original _)).Address v) count),
      count ≤ B.contractionGrowth ^ t ∧ layout.width = width ∧
        layout.extent ≤ B.contractionGrowth ^ t * W := by
  obtain ⟨count, hc, ⟨order⟩⟩ := history.exists_terminalRecordNumbering v
  let layout := FieldTape.mk order width
  exact ⟨count, layout, hc, rfl, (layout.extent_le W width_le).trans
    (Nat.mul_le_mul_right W hc)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.VertexIteration
