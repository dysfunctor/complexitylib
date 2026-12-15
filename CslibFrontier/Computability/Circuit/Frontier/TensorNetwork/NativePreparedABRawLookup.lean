/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBundleWidths
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkNumbering
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource

/-!
# Raw hidden pointers for the ordered thick halves of an AB demand

The selected bundle uses the native durable ordering of its original thick
departures. A uses each departure and B uses each numbered arrival.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout WordRAM

variable {K : Type} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "wires" => quarter D
local notation "bundle" => Prod.fst (term.order.motifOrder.symm m.motif)

private abbrev numbering :=
  inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute

/-- The original numbered departure of the indicated thick component. -/
def abDeparture (i : Fin wires) : Arc n D (shrinkBits j r) :=
  step.numbering.edges.symm (term.order.abArc (bundle) i)

/-- The physical ordered bundle row stores this selected thick departure ordinal. -/
theorem abDeparture_ordinal (canonical : term.order = relativeBundleOrder step.geometry)
    (i : Fin wires) :
    (step.orderedAt (bundleNumber n j r (bundle))
      ⟨i.val, by unfold bundleStride; have := i.isLt; omega⟩).val =
        arcNumber n _ _ (step.abDeparture N term v m i) := by
  let b := bundle
  let O := relativeBundleOrder step.geometry
  let z : Fin (wires + 3 * wires) := finSumFinEquiv (.inl i)
  have a : term.order.abArc b i = Subtype.val (Subtype.val (O.heavy b i)) := by rw [canonical]; rfl
  have after := step.orderedAt_val b z
  have thick := (step.ordered_left b i).trans (step.ordinal_left _)
  refine (after.trans thick).trans ?_
  change dartOrdinal (Subtype.val (Subtype.val (O.heavy b i))) =
    arcNumber n _ _ (step.numbering.edges.symm (term.order.abArc b i))
  rw [← a]
  rfl

/-- The actual numbered endpoint of a thick input word at one of its parties. -/
def abNumberedEnd (outgoing : Bool) (i : Fin wires) : Arc n D (shrinkBits j r) :=
  step.numbering.edges.symm (term.order.abDart m.motif outgoing i)

/-- The route identifies the physical oriented half used by the actual AB argument. -/
theorem abDart_route (outgoing : Bool) (i : Fin wires) :
    step.abNumberedEnd N term v m outgoing i =
      if outgoing then step.abDeparture N term v m i
      else A.route (step.abDeparture N term v m i) := by
  let a := step.abDeparture N term v m i
  have eEq : step.numbering.edges a = term.order.abArc (bundle) i :=
    step.numbering.edges.apply_symm_apply _
  have route (a : Arc n D (shrinkBits j r)) :
      step.numbering.edges (A.route a) = step.geometry.move (step.numbering.edges a) := by
    obtain ⟨a, g⟩ := a
    exact (step.inputRoute a g).symm
  unfold abNumberedEnd
  cases outgoing
  · apply step.numbering.edges.injective
    rw [Equiv.apply_symm_apply]
    change step.geometry.move (term.order.abArc (bundle) i) =
      step.numbering.edges (A.route a)
    exact ((route a).trans (congrArg step.geometry.move eEq)).symm
  · rfl

local notation "a[" i "]" => step.abDeparture N term v m i

/-- The original departure width is the exact width of its thick AB word. -/
theorem abDeparture_width (i : Fin wires) :
    N.width (step.abDeparture N term v m i) =
      term.order.abWidths (step.inputNetwork N).width m.motif i := by
  unfold abDeparture Geometry.BundleOrder.abWidths
  rfl

private theorem abLookup_end (outgoing : Bool) (i : Fin wires) :
    step.abNumberedEnd N term v m outgoing i =
      if !outgoing then A.route (a[i]) else a[i] := by
  rw [step.abDart_route]
  cases outgoing <;> rfl

/-- The native read-only program gets the raw pointer and true width of a thick word. -/
theorem abRawLookup_exec {w : ℕ} (outgoing : Bool) (i : Fin wires)
    (T : NativePreparedCDRawLookup.Arrays) (mem : ℕ → ℕ)
    (routeAt : mem (T.routes + (arcNumber n _ _ (a[i])).val) =
      (arcNumber n _ _ (A.route (a[i]))).val)
    (widthAt : mem (T.widths + (arcNumber n _ _ (a[i])).val) = N.width (a[i]))
    (routeFit : Fits w (T.routes + n * D * H)) (widthFit : Fits w (T.widths + n * D * H))
    (hiddenFit : Fits w (T.hidden + n * H * (D + D))) :
    let endp := step.abNumberedEnd N term v m outgoing i
    let index := halfWireOrdinal D H (arcNumber n _ _ endp).val (!outgoing)
    ∃ y, ExecWithin w NativePreparedCDRawLookup.code
      (NativePreparedCDRawLookup.initial T D H (arcNumber n _ _ (a[i])).val (!outgoing) mem) y 18 ∧
      y.regs NativePreparedCDRawLookup.halfWire = index ∧
      y.regs NativePreparedCDRawLookup.raw = mem (T.hidden + index) ∧
      y.regs NativePreparedCDRawLookup.fieldWidth =
        term.order.abWidths (step.inputNetwork N).width m.motif i ∧ y.mem = mem := by
  dsimp only
  rw [step.abLookup_end, ← step.abDeparture_width N term v m i]
  exact NativePreparedCDRawLookup.exec N T (a[i]) (!outgoing) mem routeAt widthAt
    routeFit widthFit hiddenFit

/-- The lookup starts by loading the selected thick ordinal from the physical bundle table. -/
theorem abRawLookupStored_exec {w : ℕ} (outgoing : Bool) (i : Fin wires)
    (canonical : term.order = relativeBundleOrder step.geometry)
    (T : NativePreparedCDRawLookup.Arrays) (base : ℕ) (mem : ℕ → ℕ)
    (ordered : ∀ (b : Fin (bundleCount n j r)) (k : Fin (bundleStride j)),
      mem (base + (b.val * bundleStride j + k.val)) = Fin.val (Subtype.val ((step.orderedAt b) k)))
    (routeAt : mem (T.routes + (arcNumber n _ _ (a[i])).val) =
      (arcNumber n _ _ (A.route (a[i]))).val)
    (widthAt : mem (T.widths + (arcNumber n _ _ (a[i])).val) = N.width (a[i]))
    (routeFit : Fits w (T.routes + n * D * H)) (widthFit : Fits w (T.widths + n * D * H))
    (hiddenFit : Fits w (T.hidden + n * H * (D + D))) :
    let address := base + ((bundleNumber n j r (bundle)).val * bundleStride j + i.val)
    let endp := step.abNumberedEnd N term v m outgoing i
    let index := halfWireOrdinal D H (arcNumber n _ _ endp).val (!outgoing)
    ∃ y, ExecWithin w NativePreparedCDRawLookup.fromAddressCode
      (NativePreparedCDRawLookup.fromAddressInitial T D H address (!outgoing) mem) y 19 ∧
      y.regs (NativePreparedCDRawLookup.bank NativePreparedCDRawLookup.halfWire) = index ∧
      y.regs (NativePreparedCDRawLookup.bank NativePreparedCDRawLookup.raw) =
        mem (T.hidden + index) ∧
      y.regs (NativePreparedCDRawLookup.bank NativePreparedCDRawLookup.fieldWidth) =
        term.order.abWidths (step.inputNetwork N).width m.motif i ∧ y.mem = mem := by
  intro address
  let atRow : Fin (bundleStride j) := ⟨i.val, by unfold bundleStride; have := i.isLt; omega⟩
  have held : mem address = (arcNumber n _ _ (a[i])).val :=
    (ordered (bundleNumber n j r (bundle)) atRow).trans
      (congrArg Fin.val (step.abDeparture_ordinal N term v m canonical i))
  dsimp only
  rw [step.abLookup_end, ← step.abDeparture_width N term v m i]
  exact NativePreparedCDRawLookup.exec_fromAddress N T (a[i]) (!outgoing) address mem held
    routeAt widthAt routeFit widthFit hiddenFit

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
