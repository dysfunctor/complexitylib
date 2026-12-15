/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedMaskedChoice
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedGuessInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFiberGuess
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedMaskedChoice
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs

/-!
# Materialize the full native choice input from just the contributing guess

The two physical expansions consume the compact old and absorbed sections
and fill all unused slots deterministically. The resulting word image is
the one consumed by the checked native choice witness.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedFiberExpansion

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM

private theorem split_input {n m base : ℕ} {left : BitString n} {right : BitString m}
    {mem : ℕ → ℕ} (image : ChoiceTapeAt (Fin.append left right) base mem) :
    ChoiceTapeAt left base mem ∧ ChoiceTapeAt right (base + n) mem := by
  constructor
  · intro i
    simpa only [Fin.append_left, Fin.val_castAdd] using image (Fin.castAdd m i)
  · intro i
    simpa only [Fin.append_right, Fin.val_natAdd, Nat.add_assoc] using image (Fin.natAdd n i)

private theorem join_input {n m base : ℕ} {left : BitString n} {right : BitString m}
    {mem : ℕ → ℕ} (l : ChoiceTapeAt left base mem) (r : ChoiceTapeAt right (base + n) mem) :
    ChoiceTapeAt (Fin.append left right) base mem := by
  intro i
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rcases s with j | j
  · rw [finSumFinEquiv_apply_left, Fin.append_left, Fin.val_castAdd]
    exact l j
  · rw [finSumFinEquiv_apply_right, Fin.append_right, Fin.val_natAdd, ← Nat.add_assoc]
    exact r j

/-- The two exact deterministic expansions are fixed code on one shared memory. -/
def code : Code .exact 50 :=
  NativeOrdered.followedBy NativePreparedMaskedChoice.code NativePreparedMaskedChoice.code

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (active : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → Prop) [DecidablePred active]

local notation "D" => 2 ^ j
local notation "OldCount" => n * 2 ^ shrinkBits j r * (D + D)
local notation "Motifs" => bundleCount n j r * (3 * quarter D)
local notation "AbsCount" => Motifs * 4
local notation "Half" => NumberedPosition n (shrinkBits j r) × (Fin D ⊕ Fin D)
local notation "OldTape" => oldChoiceTape N
local notation "AbsTape" => step.absorbedChoiceTape N term
local notation "FiberOld" => step.fiberOldTape N active
local notation "FiberAbs" => step.fiberAbsorbedTape N term active

/-- Both masked inputs are below the original full private output tape. -/
structure Before (O P : NativePreparedMaskedChoice.Tables) (raw base no np oldNew absNew : ℕ) :
    Prop where
  oldWidths : O.widths + no ≤ base
  oldFlags : O.flags + no ≤ base
  absorbedWidths : P.widths + np ≤ base
  absorbedFlags : P.flags + np ≤ base
  compact : raw + oldNew + absNew ≤ base

/-- Fixed startup for both compact sections and the contiguous expanded output sections. -/
def initial (O P : NativePreparedMaskedChoice.Tables) (raw base : ℕ) (mem : ℕ → ℕ) : Data 50 :=
  let a := NativePreparedMaskedChoice.initial O raw base OldCount (OldTape).extent mem
  let b := NativePreparedMaskedChoice.initial P (raw + (FiberOld).extent)
    (base + (OldTape).extent) AbsCount (AbsTape).extent mem
  NativeOrdered.banks a b.regs

omit [Field K] in
/-- From just the contributing hidden-choice bits, produce the full input expected by the
checked native choice witness. Inactive choices are fixed by execution. -/
theorem exec {w raw base U : ℕ} (O P : NativePreparedMaskedChoice.Tables)
    (h : step.FiberChoice N term active) (mem : ℕ → ℕ)
    (before : Before O P raw base OldCount AbsCount (FiberOld).extent (FiberAbs).extent)
    (oldWidths : ∀ i : Fin OldCount, mem (O.widths + i.val) = (OldTape).lengths i)
    (absWidths : ∀ i : Fin AbsCount, mem (P.widths + i.val) = (AbsTape).lengths i)
    (oldFlags : ∀ i : Fin OldCount, mem (O.flags + i.val) =
      (decide (active (step.place (Prod.fst ((OldTape).order.symm i))))).toNat)
    (absFlags : ∀ i : Fin AbsCount, mem (P.flags + i.val) =
      (decide (active (step.absorbedChoiceOwner ((AbsTape).order.symm i)))).toNat)
    (oldBound : ∀ i : Fin OldCount, (OldTape).lengths i ≤ U)
    (absBound : ∀ i : Fin AbsCount, (AbsTape).lengths i ≤ U)
    (rawImage : ChoiceTapeAt (step.fiberChoiceBits N term active h) raw mem)
    (fit : Fits w (base + (OldTape).extent + (AbsTape).extent))
    (oldCount : Fits w OldCount) (absCount : Fits w AbsCount) (one : Fits w 1) :
    let oldTicks := (9 * (OldTape).extent + 2) + (OldCount * (7 * U + 16) + 2)
    let absTicks := (9 * (AbsTape).extent + 2) + (AbsCount * (7 * U + 16) + 2)
    ∃ y, ExecWithin w code (initial step N term active O P raw base mem) y (oldTicks + absTicks) ∧
      ChoiceTapeAt (step.privateChoiceBits N term (step.extendFiberChoice N term active h))
        base y.mem ∧
      ∀ a, a < base ∨ base + (OldTape).extent + (AbsTape).extent ≤ a → y.mem a = mem a := by
  intro oldTicks absTicks
  let h' := step.extendFiberChoice N term active h
  let oldGate (q : Half) := active (step.place q.fst)
  let absGate (q : Fin Motifs × Fin 4) := active (step.absorbedChoiceOwner q)
  let old := step.oldChoiceWord N term h'
  let abs := step.absorbedChoiceWord N term h'
  have input : ChoiceTapeAt (Fin.append
      ((FiberOld).pack (RestrictedGuess.word (OldTape) oldGate old))
      ((FiberAbs).pack (RestrictedGuess.word (AbsTape) absGate abs))) raw mem := rawImage
  obtain ⟨rawOld, rawAbs⟩ := split_input input
  have oldFit := fit.of_le (Nat.le_add_right ..)
  have oldRawEnd : raw + (FiberOld).extent ≤ base :=
    (Nat.le_add_right ..).trans before.compact
  obtain ⟨a, first, oldRead, frame⟩ := NativePreparedMaskedChoice.exec (OldTape)
    oldGate O mem old oldWidths oldFlags before.oldWidths before.oldFlags oldRawEnd oldFit
    oldCount one oldBound rawOld (oldFixed step N term active h)
  have preserve (p : ℕ) (hp : p < base) : a.mem p = mem p := frame _ (.inl hp)
  have absWidths' (i : Fin AbsCount) : a.mem (P.widths + i.val) = (AbsTape).lengths i :=
    (preserve _ ((Nat.add_lt_add_left i.isLt _).trans_le before.absorbedWidths)).trans (absWidths i)
  have absFlags' (i : Fin AbsCount) : a.mem (P.flags + i.val) =
    (decide (absGate ((AbsTape).order.symm i))).toNat :=
    (preserve _ ((Nat.add_lt_add_left i.isLt _).trans_le before.absorbedFlags)).trans (absFlags i)
  have rawAbs' := rawAbs.congr_before before.compact preserve
  have absBase : base ≤ base + (OldTape).extent := Nat.le_add_right ..
  obtain ⟨b, second, absRead, frameB⟩ := NativePreparedMaskedChoice.exec (AbsTape) absGate
    P a.mem abs absWidths' absFlags' (before.absorbedWidths.trans absBase)
    (before.absorbedFlags.trans absBase) (before.compact.trans absBase) fit absCount one absBound
    rawAbs' (absFixed step N term active h)
  obtain ⟨y, run, output⟩ := NativeOrdered.followedBy_exec first second
  have oldRead' := oldRead.congr_before (Nat.le_refl (base + (OldTape).extent))
    (fun p hp => frameB _ (.inl hp))
  have data := join_input oldRead' absRead
  refine ⟨y, run, output.symm ▸ data, ?_⟩
  intro p hp
  have hOld : p < base ∨ base + (OldTape).extent ≤ p :=
    hp.elim Or.inl (fun h => .inr ((Nat.le_add_right ..).trans h))
  have hAbs : p < base + (OldTape).extent ∨ base + (OldTape).extent + (AbsTape).extent ≤ p :=
    hp.elim (fun h => .inl (h.trans_le absBase)) Or.inr
  exact (congrFun output _).trans ((frameB p hAbs).trans (frame p hOld))

end NativePreparedFiberExpansion
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
