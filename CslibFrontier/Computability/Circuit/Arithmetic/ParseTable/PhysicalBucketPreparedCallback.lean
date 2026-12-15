/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalBucketOriginalCallback
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyNumbering
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork

/-!
# Prepare the four fields of the actual weighted-clock callback

After fixing the recursive hidden assignments, the original callback's
numbered arc words agree with the same four records in the terminal tape.
The source bucket position is recovered from the original numbered owner.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout PortRefresh RotationMap
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly.NativeWeightedBucket
open Butterfly.Clock Butterfly.Layers

section Numbered

variable {n j s out : ℕ} {A : Level n (2 ^ j) (shrinkBits j s)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out s} (step : ShrinkVertexStep A B)
  (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) s)

variable {W : Type} {final : RecordFamily W}
  (sourceRecords : RecordFamily (NumberedPosition n (shrinkBits j s)))
  {place : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) s → W}
  (later : RecordTransfer (step.terminalRecords sourceRecords) final place)
  (terminal : W) (owner : place v = terminal)
  (u : {u // step.place u = v})

/-- The prepared record is exactly the old callback's word on the numbered
dart of that departure or arrival half-slot. -/
theorem prepare_bucketPortKey_eq_callback {K E : Type} [Field K]
    {src dst : E → W} {M : WidthNetwork src dst K}
    (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (recent : PreparedContraction (step.outputNumbering.network term.network) M place final.Address)
    (recentHidden : recent.Hidden terminal)
    (initialHidden : (mid : {z // place z = terminal}) → step.PreparedHidden N term mid.val)
    (bits : (e : E) → BitString (M.width e)) (departure arrival : Bool → Fin (2 ^ j)) :
    let first : PreparedContraction N (step.outputNumbering.network term.network) step.place
        (step.terminalRecords sourceRecords).Address :=
      (step.preparedTerm N term S grid).rekey (fun _ => Sum.inl)
        (fun _ => Sum.elim some (fun _ => none))
    let combined := first.append recent later.embedAt later.recover
    let original := (PreparedContraction.composeFiber step.place place terminal).symm
      ⟨⟨v, owner⟩, u⟩
    let words := combined.oldAssignment terminal (recentHidden, initialHidden) bits original
    ∀ i, let slot := bucketHalfSlot departure arrival i
      let a := slot.elim (fun j => ((u.val.1, j), u.val.2))
        (fun j => A.route.symm ((u.val.1, j), u.val.2))
      combined.prepare terminal (recentHidden, initialHidden) bits
        (step.bucketPortKey v sourceRecords later terminal owner u departure arrival i) =
          some ⟨N.width a, words a⟩ := by
  intro first combined original words i slot a
  let args := (initialHidden ⟨v, owner⟩).1 (step.fiberEquiv v u)
  have cb : words = step.originalArguments N v (step.fiberEquiv v u) args := by
    dsimp only [words, combined, PreparedContraction.append, original]
    rw [Equiv.apply_symm_apply]
    rfl
  refine (step.prepare_bucketPortKey v sourceRecords later terminal owner u
    N term S grid recent recentHidden initialHidden bits departure arrival i).trans ?_
  rw [cb]
  change slot.elim (fun e => some (⟨_, args.1 e⟩ : PreparedWord))
    (fun e => some (⟨_, args.2 e⟩ : PreparedWord)) = _
  cases he : slot with
  | inl e =>
    change some (⟨_, args.1 e⟩ : PreparedWord) =
      some ⟨N.width a, step.originalArguments N v (step.fiberEquiv v u) args a⟩
    have ha : a = ((u.val.1, e), u.val.2) := by simp only [a, he, Sum.elim_inl]
    rw [ha]
    exact congrArg some (step.originalArguments_departure v N u args e).symm
  | inr e =>
    change some (⟨_, args.2 e⟩ : PreparedWord) =
      some ⟨N.width a, step.originalArguments N v (step.fiberEquiv v u) args a⟩
    have ha : a = A.route.symm ((u.val.1, e), u.val.2) := by simp only [a, he, Sum.elim_inr]
    rw [ha]
    exact congrArg some (step.originalArguments_arrival v N u args e).symm

end Numbered

section Padded

variable {j s out low t r k w : ℕ} {K : Type} [Field K]
  (hh : 2 ≤ shrinkBits j s) (hd : 2 ≤ 2 ^ j)
  {B : Level (shrinkBits j s * 2 ^ tagBits (2 ^ j)) out s}
  (step : ShrinkVertexStep (paddedButterflyLevel hh (2 ^ j)) B)
  (v : NumberedPosition (shrinkBits j s * 2 ^ tagBits (2 ^ j)) s)
  {W : Type} {final : RecordFamily W}
  (sourceRecords : RecordFamily (NumberedPosition (shrinkBits j s) (shrinkBits j s)))
  {place : NumberedPosition (shrinkBits j s * 2 ^ tagBits (2 ^ j)) s → W}
  (later : RecordTransfer (step.terminalRecords sourceRecords) final place)
  (terminal : W) (owner : place v = terminal)
  (u : {u // step.place u = v})
  (pre : List (BitString (EventOutput.outputWidth w)))
  (cap : pre.length + t = 2 ^ (shrinkBits j s + low))
  (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
  (p : List (Jobs.Instruction .exact r)) (start : RowAdjacency.Row r k)
  (g : Result r → K)

local notation "sourceClock" => paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p
  start g

/-- All four terminal records are already present in the selected recursive
prepared word. Their widths and exact physical bits come from the constructed
initial clock, so the history request requires no additional guessed strings. -/
theorem prepare_paddedBucketPorts {E : Type} {src dst : E → W} {M : WidthNetwork src dst K}
    (term : step.geometry.PackedTerm (step.inputNetwork sourceClock) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork sourceClock) term)
    (recent : PreparedContraction (step.outputNumbering.network term.network) M place final.Address)
    (recentHidden : recent.Hidden terminal)
    (initialHidden : (mid : {z // place z = terminal}) →
      step.PreparedHidden sourceClock term mid.val)
    (bits : (e : E) → BitString (M.width e)) :
    let first : PreparedContraction sourceClock (step.outputNumbering.network term.network)
        step.place (step.terminalRecords sourceRecords).Address :=
      (step.preparedTerm sourceClock term S grid).rekey (fun _ => Sum.inl)
        (fun _ => Sum.elim some (fun _ => none))
    let combined := first.append recent later.embedAt later.recover
    let original := (PreparedContraction.composeFiber step.place place terminal).symm
      ⟨⟨v, owner⟩, u⟩
    let words := combined.oldAssignment terminal (recentHidden, initialHidden) bits original
    let bucket := (numberedButterflyPosition (shrinkBits j s)).symm u.val
    let physical := readPaddedButterflyBits hd words
    let ports := butterflyPortSlot hd
    ∀ i, combined.prepare terminal (recentHidden, initialHidden) bits
      (step.bucketPortKey v sourceRecords later terminal owner u ports ports i) =
        some ⟨inputPortSize (shrinkBits j s) low r k w,
          fun b => physical (packetArc bucket i) (portIndex.symm b)⟩ := by
  intro first combined original words bucket physical ports i
  let slot := bucketHalfSlot ports ports i
  let a := slot.elim (fun e => ((u.val.1, e), u.val.2))
    (fun e => (paddedButterflyLevel hh (2 ^ j)).route.symm ((u.val.1, e), u.val.2))
  have hPosition : numberedButterflyPosition (shrinkBits j s) bucket = u.val :=
    Equiv.apply_symm_apply _ _
  have half : a = paddedButterflyHalfArc hh bucket slot := by
    unfold paddedButterflyHalfArc
    rw [hPosition]
  have actual : a = numberedButterflyArc hd (packetArc bucket i) :=
    half.trans (paddedButterfly_bucket_arcs hh hd bucket i)
  refine (step.prepare_bucketPortKey_eq_callback v sourceRecords later terminal owner u
    sourceClock term S grid recent recentHidden initialHidden bits ports ports i).trans ?_
  change some (⟨(sourceClock).width a, words a⟩ : PreparedWord) = _
  rw [actual]
  apply congrArg some
  let word := readPaddedButterflyWord hd words (packetArc bucket i)
  have hWord : (fun b => physical (packetArc bucket i) (portIndex.symm b)) = word := by
    funext b
    change word (portIndex (portIndex.symm b)) = word b
    rw [Equiv.apply_symm_apply]
  rw [hWord]
  exact (transport_packedWord (fun s : ℕ => s)
    (paddedButterflyWidth_numbered hd (inputPortSize (shrinkBits j s) low r k w) _) _).symm

end Padded

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
