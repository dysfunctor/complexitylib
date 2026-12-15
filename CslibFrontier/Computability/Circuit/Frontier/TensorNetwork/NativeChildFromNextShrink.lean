/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberExpansion
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChoiceInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFiberGuess

/-!
# Read child half-edges from the next selected shrinking visit

A child edge's two endpoint values are separate choices of the next contraction.
The native lookup reads the actual expanded old half-wire of that next visit, with
its physical orientation and dependent width.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativeChildFromNextShrink

open WordRAM Geometry SixPartyLayout NativeMotifInput
open NativePreparedChoiceInputs (arcHalfKey arcHalfKey_arc arcHalfKey_number)
open NativePreparedCDRawLookup

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (M : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork M) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork M) term)

local notation "D" => 2 ^ j
local notation "Lanes" => shrinkBits j r
local notation "H" => 2 ^ Lanes
local notation "OldTape" => oldChoiceTape M
local notation "OldArc" => Arc n D Lanes
local notation "HalfKey" => NumberedPosition n Lanes × (Fin D ⊕ Fin D)

/-- At the earlier site, the next visit's old callback gives the actual local child argument.
The departure and arrival of one edge can ask different callbacks. -/
noncomputable def argument (hidden : step.LevelHiddenAssignment M term)
    (laterBits : (e : Arc (n * 2 ^ tagBits D) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (site : NumberedPosition n Lanes) (a : OldArc) : BitString (M.width a) :=
  let u : {u // step.place u = step.place site} := ⟨site, rfl⟩
  (step.preparedTerm M term S grid).oldAssignment (step.place site)
    (hidden (step.place site)) laterBits u a

private theorem argument_half (hidden : step.LevelHiddenAssignment M term)
    (laterBits : (e : Arc (n * 2 ^ tagBits D) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (key : HalfKey) (a : OldArc) (same : A.halfArc key.fst key.snd = a)
    (i : Fin ((OldTape).width key)) :
    step.oldChoiceWord M term hidden key i =
      argument step M term S grid hidden laterBits key.fst a
        (Fin.cast (congrArg M.width same) i) := by
  subst a
  rfl

/-- The indices traversed for the two incidences of a child edge are always distinct. -/
theorem distinct_half_slots (a : OldArc) :
    (halfChoiceNumber n j r (arcHalfKey A a false)).val ≠
      (halfChoiceNumber n j r (arcHalfKey A a true)).val := by
  intro h
  have eq := (halfChoiceNumber n j r).injective (Fin.ext h)
  have slots := congrArg Prod.snd eq
  simp [arcHalfKey] at slots

/-- On an adjacent pair of shrinking visits, retrieve the earlier child argument from
the later visit's actual oriented old half-wire bank, preserving all live memory. -/
theorem exec {w source limit : ℕ} (T : Arrays)
    (hidden : step.LevelHiddenAssignment M term)
    (laterBits : (e : Arc (n * 2 ^ tagBits D) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (a : OldArc) (incoming : Bool) (mem : ℕ → ℕ)
    (image : ChoiceTapeAt (step.oldChoiceBits M term hidden) source mem)
    (pointers : ∀ q : HalfKey, mem (T.hidden + (halfChoiceNumber n j r q).val) =
      source + ((OldTape).slice q).start)
    (routeAt : mem (T.routes + (arcNumber n D Lanes a).val) =
      (arcNumber n D Lanes (A.route a)).val)
    (widthAt : mem (T.widths + (arcNumber n D Lanes a).val) = M.width a)
    (routeFit : Fits w (T.routes + n * D * H))
    (widthFit : Fits w (T.widths + n * D * H))
    (hiddenFit : Fits w (T.hidden + n * H * (D + D)))
    (payloadEnd : source + (OldTape).extent ≤ limit) :
    let q := arcHalfKey A a incoming
    let orientation := (halfChoiceNumber n j r q).val
    ∃ y, ExecWithin w code (initial T D H (arcNumber n D Lanes a).val incoming mem) y 18 ∧
      y.regs halfWire = orientation ∧ y.regs fieldWidth = M.width a ∧
      y.regs raw = source + ((OldTape).slice q).start ∧
      y.regs raw + M.width a ≤ limit ∧
      (∀ i : Fin ((OldTape).width q), y.mem (y.regs raw + i.val) =
        (argument step M term S grid hidden laterBits q.fst a
          (Fin.cast (by
            change M.width (A.halfArc q.fst q.snd) = M.width a
            exact congrArg M.width (arcHalfKey_arc (A := A) a incoming)) i)).toNat) ∧
      y.mem = mem := by
  intro q orientation
  obtain ⟨y, run, atHalf, atRaw, width, frame⟩ :=
    NativePreparedCDRawLookup.exec M T a incoming mem routeAt widthAt routeFit widthFit hiddenFit
  rw [← arcHalfKey_number a incoming] at atHalf atRaw
  have rawMatch : y.regs raw = source + ((OldTape).slice q).start := atRaw.trans (pointers q)
  have same : A.halfArc q.fst q.snd = a := arcHalfKey_arc a incoming
  have widthEq : (OldTape).width q = M.width a := congrArg M.width same
  have beforeEnd : y.regs raw + M.width a ≤ limit := by
    rw [rawMatch, ← widthEq, Nat.add_assoc]
    exact (Nat.add_le_add_left ((OldTape).slice q).endpoint _).trans payloadEnd
  refine ⟨y, run, atHalf, width, rawMatch, beforeEnd, ?_, frame⟩
  intro i
  rw [frame, rawMatch]
  exact (ChoiceTapeAt.read (OldTape) (step.oldChoiceWord M term hidden) image q i).trans
    (congrArg Bool.toNat (argument_half step M term S grid hidden laterBits q a same i))

end NativeChildFromNextShrink
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
