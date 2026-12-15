/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDarts
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeySort
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner
import CslibFrontier.Tactic.Fits

/-!
# A public word bound for both paired-dart register banks

The paired arena and all arithmetic dimensions depend on public graph sizes.
The selected layout changes the Boolean field and the source of the scratch
count equality. It does not change the physical arena size.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePairedDarts

open WordRAM Geometry SixPartyLayout ShrinkVertexStep
open NativeChildDartTable

/-- Number of physical child positions after packing the tag and retained lane. -/
@[expose] def childPositions (n j r : ℕ) : ℕ := n * 2 ^ tagBits (2 ^ j) * 2 ^ r

/-- Including padding, each physical child position has the full degree. -/
@[expose] def childArcs (n j r out : ℕ) : ℕ := childPositions n j r * out

/-- First address beyond both full dart arrays and their workspaces. -/
@[expose] def endAddress (n j r out base : ℕ) : ℕ :=
  let v := childPositions n j r
  let s := childArcs n j r out
  dartBase (dartBase base v s + s) v s + s

/-- The paired allocator uses sixteen words per arc, two per position and two extra cells. -/
theorem endAddress_eq (n j r out base : ℕ) :
    endAddress n j r out base = base + 16 * childArcs n j r out + 2 * childPositions n j r + 2 := by
  simp only [endAddress, dartBase, NativeChildRankProducer.rankBase]
  omega

/-- One public word bound for both initialization banks and the subsequent address arithmetic. -/
@[expose] def wordEnvelope (n j r out base : ℕ) : ℕ :=
  endAddress n j r out base + 6 + out + arcCount n j r + n * 2 ^ shrinkBits j r +
    2 ^ shrinkBits j r + 9 * arcCount n j r * out

/-- All word bounds required by the paired dart passes. -/
structure WordBounds (w n j r out base : ℕ) : Prop where
  arena : Fits w (endAddress n j r out base)
  six : Fits w 6
  degree : Fits w out
  oldArcs : Fits w (arcCount n j r)
  oldNodes : Fits w (n * 2 ^ shrinkBits j r)
  positions : Fits w (childPositions n j r)
  span : Fits w (2 ^ shrinkBits j r)
  lanes : Fits w (2 ^ r)
  key : Fits w (9 * arcCount n j r * out)

/-- The beginning of the paired dart workspace fits whenever its end does. -/
theorem WordBounds.base {w n j r out addr : ℕ} (h : WordBounds w n j r out addr) :
    Fits w addr := by
  have room := h.arena
  rw [endAddress_eq] at room
  fits

/-- A single envelope implies the individual public word bounds. -/
theorem wordBounds {w n j r out base : ℕ}
    (fit : Fits w (wordEnvelope n j r out base)) : WordBounds w n j r out base := by
  unfold wordEnvelope at fit
  have room : Fits w (endAddress n j r out base) := by fits
  rw [endAddress_eq] at room
  have lanes : 2 ^ r ≤ 2 ^ shrinkBits j r :=
    Nat.pow_le_pow_right (by decide) (by unfold shrinkBits; omega)
  constructor <;> fits

open NativeOrdered (fits_append)

private theorem endpoint_bounded {w n j r arcs slotBase descBase base : ℕ} (T : Tables)
    (flag : Bool) (mem : ℕ → ℕ) (hm : ∀ a, Fits w (mem a))
    (alloc : T.Allocated n (2 ^ j) base) (baseFit : Fits w base)
    (slotFit : Fits w slotBase) (descFit : Fits w descBase) (arcsFit : Fits w arcs)
    (span : Fits w (2 ^ shrinkBits j r)) (six : Fits w 6) :
    (NativeEndpointRows.publicInitial T j r flag arcs slotBase descBase base mem).Bounded w := by
  obtain ⟨col, off, dest, shift⟩ := alloc
  have colFit : Fits w T.colors := baseFit.of_le (by omega)
  have offFit : Fits w T.offsets := baseFit.of_le (by omega)
  have destFit : Fits w T.targets := baseFit.of_le (by omega)
  have shiftFit : Fits w T.shifts := baseFit.of_le (by omega)
  have bits : Fits w (shrinkBits j r) := span.of_le Nat.lt_two_pow_self.le
  have pow {a : ℕ} (le : a ≤ shrinkBits j r) : Fits w (2 ^ a) :=
    span.of_le (Nat.pow_le_pow_right (by decide) le)
  have tagFit := pow (a := tagBits (2 ^ j)) (by unfold shrinkBits; omega)
  have laneFit := pow (a := r) (by unfold shrinkBits; omega)
  have degreeFit := pow (a := j) (by unfold shrinkBits; omega)
  have one : Fits w 1 := six.of_le (by decide)
  have two : Fits w 2 := six.of_le (by decide)
  have flagFit : Fits w flag.toNat := by cases flag <;> first | exact fits_zero _ | exact one
  have mask : Fits w (2 * 2 ^ j + 1) := bits.of_le (by unfold shrinkBits; omega)
  have low : Fits w (2 * 2 ^ j + 1 + j) := bits.of_le (by unfold shrinkBits; omega)
  have high : Fits w (2 * 2 ^ j + 1 + j + tagBits (2 ^ j)) :=
    bits.of_le (by unfold shrinkBits; omega)
  have query (i : Fin 18) : Fits w ((NativeOwner.queryInitial T j r flag 0 mem).regs i) := by
    fin_cases i <;> first | assumption | exact fits_zero _
  refine ⟨?_, hm⟩
  simp only [NativeEndpointRows.publicInitial]
  refine fits_append (R := 33) (S := 24) (fun _ => fits_zero _) ?_
  refine fits_append (R := 15) (S := 9) (fun i => query (Fin.castAdd 3 i)) ?_
  intro i
  fin_cases i <;> first | assumption | exact fits_zero _

private theorem dart_bounded {w n j r out positions arcs slotBase descBase base : ℕ}
    (k : ℕ) (T : Tables) (flag : Bool) (mem : ℕ → ℕ) (hm : ∀ a, Fits w (mem a))
    (alloc : T.Allocated n (2 ^ j) base) (slotEnd : slotBase ≤ base) (descEnd : descBase ≤ base)
    (arena : Fits w (dartBase base positions arcs + arcs)) (six : Fits w 6)
    (outFit : Fits w out) (oldArcs : Fits w (arcCount n j r))
    (span : Fits w (2 ^ shrinkBits j r)) (laneFit : Fits w (2 ^ r))
    (keyFit : Fits w (9 * arcCount n j r * out)) :
    let x :=
      NativeChildDartTable.initial k n j r out positions arcs slotBase descBase base T flag mem
    x.Bounded w := by
  intro x
  let ord := base + 2 * arcs + positions + 1
  let keys := base + 2 * arcs + positions + 2 * arcs + 1
  let rank := NativeChildRankProducer.rankBase base positions arcs
  let dart := dartBase base positions arcs
  let startup := NativeEndpointRows.publicInitial T j r flag arcs slotBase descBase base mem
  change Fits w (dart + arcs) at arena
  have cap (a : ℕ) (h : a ≤ dart + arcs) : Fits w a := arena.of_le h
  have cap_le : base + 2 * arcs + positions + 2 * arcs ≤ dart + arcs := by
    simp only [dart, dartBase, NativeChildRankProducer.rankBase]
    omega
  have baseFit := cap base (by omega)
  have slotFit := baseFit.of_le slotEnd
  have descFit := baseFit.of_le descEnd
  have arcFit := cap arcs (Nat.le_add_left ..)
  have ordFit := cap ord (by dsimp [ord, dart, dartBase, NativeChildRankProducer.rankBase]; omega)
  have keysFit := cap keys (by
    dsimp [keys, dart, dartBase, NativeChildRankProducer.rankBase]
    omega)
  have rankFit := cap rank (by dsimp [dart, dartBase]; omega)
  have dartFit := cap dart (Nat.le_add_right ..)
  have one : Fits w 1 := six.of_le (by decide)
  have two : Fits w 2 := six.of_le (by decide)
  have three : Fits w 3 := six.of_le (by decide)
  have four : Fits w 4 := six.of_le (by decide)
  have high : Fits w (residualStart j) := span.of_le
    ((show residualStart j ≤ shrinkBits j r by unfold residualStart shrinkBits; omega).trans
      Nat.lt_two_pow_self.le)
  have padding : Fits w (8 * arcCount n j r * out) :=
    keyFit.of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hstart : startup.Bounded w :=
    endpoint_bounded T flag mem hm alloc baseFit slotFit descFit arcFit span six
  have grouped := NativeKeySort.initial_bounded (k := k) (src := arcs) (dst := positions)
    (base := base) startup hstart two (cap _ cap_le)
  have comp : ∀ i, Fits w
      ((NativeChildSlotComparison.initial n j r out 0 0 0 0 0 mem).regs i) := by
    intro i
    fin_cases i <;> first | assumption | exact fits_zero _
  have row : ∀ i, Fits w ((NativeChildSlotKeyRow.initial n j r out 0 0 descBase mem).regs i) := by
    simp only [NativeChildSlotKeyRow.initial]
    refine fits_append (R := 16) (S := 7) comp ?_
    intro i
    fin_cases i <;> first | assumption | exact fits_zero _
  have keysBank : ∀ i, Fits w
      ((NativeChildSlotKeyRows.initial n j r out arcs slotBase descBase ord keys mem).regs i) := by
    simp only [NativeChildSlotKeyRows.initial]
    refine fits_append (R := 23) (S := 7) row ?_
    intro i
    fin_cases i <;> first | assumption | exact fits_zero _
  have ranksBank : ∀ i, Fits w
      ((GroupedRanks.initial keys ord rank arcs out mem).regs i) :=
    fun i => by fin_cases i <;> first | assumption | exact fits_zero _
  have scan : ∀ i, Fits w
      ((NativeGatheredSlotRanks.initial n j r out arcs slotBase descBase ord keys mem).regs i) :=
    fits_append keysBank ranksBank
  have rankProducer : ∀ i, Fits w
      ((NativeChildRankProducer.initial k n j r out positions arcs slotBase descBase base
        startup).regs i) :=
    fits_append grouped.1 scan
  have endpoints : ∀ i, Fits w
      ((NativeRankedAddresses.initial arcs base rank (2 ^ r) out dart mem).regs i) :=
    fun i => by fin_cases i <;> first | assumption | exact fits_zero _
  exact ⟨fits_append rankProducer endpoints, hm⟩

/-- Both physical register banks fit for either supplied runtime layout bit. -/
theorem publicInitial_bounded {w n j r out base slotBase descBase : ℕ} (k₁ k₂ : ℕ)
    (T : Tables) (flag : Bool) (mem : ℕ → ℕ) (hm : ∀ a, Fits w (mem a))
    (alloc : T.Allocated n (2 ^ j) base) (slotEnd : slotBase ≤ base) (descEnd : descBase ≤ base)
    (fit : Fits w (wordEnvelope n j r out base)) :
    let v := childPositions n j r
    let s := childArcs n j r out
    let next := dartBase base v s + s
    let x₁ := NativeChildDartTable.initial k₁ n j r out v s slotBase descBase base T flag mem
    let x₂ := NativeChildDartTable.initial k₂ n j r out v s slotBase descBase next T flag mem
    (NativeOrdered.banks x₁ x₂.regs).Bounded w := by
  intro v s next x₁ x₂
  have b := wordBounds fit
  have grow : base ≤ next := by
    change base ≤ dartBase base v s + s
    simp only [dartBase, NativeChildRankProducer.rankBase]
    omega
  have finish : next ≤ endAddress n j r out base := by
    change next ≤ dartBase next v s + s
    simp only [dartBase, NativeChildRankProducer.rankBase]
    omega
  have alloc' := alloc.mono grow
  have left : x₁.Bounded w := dart_bounded k₁ T flag mem hm alloc slotEnd descEnd
    (b.arena.of_le finish) b.six b.degree b.oldArcs b.span b.lanes b.key
  have right : x₂.Bounded w := dart_bounded k₂ T flag mem hm alloc' (slotEnd.trans grow)
    (descEnd.trans grow) b.arena b.six b.degree b.oldArcs b.span b.lanes b.key
  exact ⟨fits_append left.1 right.1, hm⟩

/-- The actual selected scratch count gives the physical starting state of the paired producer. -/
theorem initial_bounded {w n j r out base slotBase descBase : ℕ} (k₁ k₂ : ℕ)
    {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    (T : Tables) (mem : ℕ → ℕ) (hm : ∀ a, Fits w (mem a))
    (alloc : T.Allocated n (2 ^ j) base) (slotEnd : slotBase ≤ base) (descEnd : descBase ≤ base)
    (fit : Fits w (wordEnvelope n j r out base)) :
    let m := bundleCount n j r * (3 * quarter (2 ^ j))
    let v := childPositions n j r
    let s := m * (∑ c, cutCounts (2 ^ j) out step.layout c) +
      v * (out - physicalDegree (2 ^ j) out step.layout)
    let next := dartBase base v s + s
    let x₁ := NativeChildDartTable.initial k₁ n j r out v s slotBase descBase base T step.layout mem
    let x₂ := NativeChildDartTable.initial k₂ n j r out v s slotBase descBase next T step.layout mem
    (NativeOrdered.banks x₁ x₂.regs).Bounded w := by
  dsimp only
  have count : bundleCount n j r * (3 * quarter (2 ^ j)) *
      (∑ c, cutCounts (2 ^ j) out step.layout c) +
      childPositions n j r * (out - physicalDegree (2 ^ j) out step.layout) =
        childArcs n j r out :=
    step.slotRow_count.trans (Nat.mul_right_comm (n * 2 ^ tagBits (2 ^ j)) out (2 ^ r))
  rw [count]
  exact publicInitial_bounded k₁ k₂ T step.layout mem hm alloc slotEnd descEnd fit

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePairedDarts
