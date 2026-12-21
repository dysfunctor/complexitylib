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
  have bits : Fits w (shrinkBits j r) := span.of_le Nat.lt_two_pow_self.le
  have pow {a : ℕ} (le : a ≤ shrinkBits j r) : Fits w (2 ^ a) :=
    span.of_le (Nat.pow_le_pow_right (by decide) le)
  have tagFit := pow (a := tagBits (2 ^ j)) (by unfold shrinkBits; omega)
  have laneFit := pow (a := r) (by unfold shrinkBits; omega)
  have degreeFit := pow (a := j) (by unfold shrinkBits; omega)
  have flagFit : Fits w flag.toNat := six.of_le ((Bool.toNat_le flag).trans (by decide))
  unfold shrinkBits at bits
  refine ⟨?_, hm⟩
  simp only [NativeEndpointRows.publicInitial]
  refine fits_append (R := 33) (S := 24) (fun _ => fits_zero _)
    (fits_append (R := 15) (S := 9)
      (fun i => by fin_cases i <;> dsimp [NativeOwner.queryInitial, Function.update] <;> fits)
      (fun i => by fin_cases i <;> dsimp <;> fits))

private theorem dart_bounded {w n j r out positions arcs slotBase descBase base : ℕ}
    (k : ℕ) (T : Tables) (flag : Bool) (mem : ℕ → ℕ) (hm : ∀ a, Fits w (mem a))
    (alloc : T.Allocated n (2 ^ j) base) (slotEnd : slotBase ≤ base) (descEnd : descBase ≤ base)
    (arena : Fits w (dartBase base positions arcs + arcs)) (six : Fits w 6)
    (outFit : Fits w out) (oldArcs : Fits w (arcCount n j r))
    (span : Fits w (2 ^ shrinkBits j r)) (laneFit : Fits w (2 ^ r))
    (keyFit : Fits w (9 * arcCount n j r * out)) :
    (NativeChildDartTable.initial k n j r out positions arcs slotBase descBase base T flag
      mem).Bounded w := by
  have hStart :
      (NativeEndpointRows.publicInitial T j r flag arcs slotBase descBase base mem).Bounded w :=
    endpoint_bounded T flag mem hm alloc
      (by unfold dartBase NativeChildRankProducer.rankBase at arena; fits)
      (by unfold dartBase NativeChildRankProducer.rankBase at arena; fits)
      (by unfold dartBase NativeChildRankProducer.rankBase at arena; fits)
      (by fits) span six
  have high : Fits w (residualStart j) := span.of_le
    ((show residualStart j ≤ shrinkBits j r by unfold residualStart shrinkBits; omega).trans
      Nat.lt_two_pow_self.le)
  have padding : Fits w (8 * arcCount n j r * out) :=
    keyFit.of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold dartBase NativeChildRankProducer.rankBase at arena
  have grouped := NativeKeySort.initial_bounded (k := k) (src := arcs) (dst := positions)
    (base := base) _ hStart (by fits) (by fits) (by fits) (by fits)
  refine ⟨fits_append (fits_append grouped.1 ?_) (fun i => by
    fin_cases i <;> dsimp [NativeRankedAddresses.initial, dartBase,
      NativeChildRankProducer.rankBase] <;> fits), hm⟩
  simp only [NativeGatheredSlotRanks.initial, NativeChildSlotKeyRows.initial,
    NativeChildSlotKeyRow.initial]
  exact fits_append (R := 30) (S := 15)
    (fits_append (R := 23) (S := 7)
      (fits_append (R := 16) (S := 7)
        (fun i => by fin_cases i <;> dsimp [NativeChildSlotComparison.initial] <;> fits)
        (fun i => by fin_cases i <;> dsimp <;> fits))
      (fun i => by fin_cases i <;> dsimp <;> fits))
    (fun i => by fin_cases i <;> dsimp [GroupedRanks.initial,
      NativeChildRankProducer.rankBase] <;> fits)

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
  have grow : base ≤ next := base_le_dart_end base v s
  have finish : next ≤ endAddress n j r out base := base_le_dart_end next v s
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
