/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSourceGather
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshPaddingTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedMixedGather

/-!
# Requests for the actual prepared addresses

The request at a copy key uses its literal source word. A shrinking demand
request uses the actual selected map argument and its grid's padded width.
-/

@[expose] public section

namespace Cslib.RotationMap.NativeRefreshPadding.Tape

/-- The register frame is determined by four numeric words, independent of the field bits. -/
theorem Request.words_eq (q : Request) :
    q.words = ![q.src, q.dst, q.old, 0, 0, 0, 0, q.dst + q.old, q.dst + q.padded, 0, 1] := by
  funext i
  have stop : q.dst + q.old + (q.padded - q.old) = q.dst + q.padded := by
    rw [Nat.add_assoc, Nat.add_sub_of_le q.fits]
  unfold Request.words NativeRefreshPadding.initial
  fin_cases i <;> first | rfl | exact stop

end Cslib.RotationMap.NativeRefreshPadding.Tape


namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open WordRAM SixPartyLayout
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
  {M : WidthNetwork src' dst' K} {place : V → W} {Address : W → Type}
  (eval : PreparedContraction N M place Address) (v : W) (h : eval.Hidden v)
  (bits : (a : F) → BitString (M.width a)) {count : ℕ} (order : Address v ≃ Fin count)

/-- A pure copy of the exact selected source word into its canonical addressed field. -/
def copyRequest (key : Address v) (raw : ℕ) : Request :=
  let word := eval.sourceWord v h bits key
  ⟨raw, eval.sourceAddress v h bits order (order key), word.fst, word.fst, le_rfl, word.snd⟩

/-- Construct a request from the literal word which the actual gather will read. -/
theorem writesRecord_of_word (q : Request) (key : Address v)
    (address : q.dst = eval.sourceAddress v h bits order (order key))
    (value : eval.sourceWord v h bits key = ⟨q.padded, BitString.zeroExtend q.bits⟩) :
    eval.WritesRecord v h bits order q key := by
  obtain ⟨width, bits⟩ :=
    eval.sourceMemory_word v h bits order key (BitString.zeroExtend (d' := q.padded) q.bits) value
  refine ⟨address, width.symm, fun j => ?_⟩
  rw [address]
  exact (bits j).symm

/-- The exact copy request writes the selected record including the zero-width case. -/
theorem copyRequest_writes (key : Address v) (raw : ℕ) :
    eval.WritesRecord v h bits order (eval.copyRequest v h bits order key raw) key := by
  apply eval.writesRecord_of_word v h bits order _ key rfl
  let word := eval.sourceWord v h bits key
  change word = ⟨word.fst, BitString.zeroExtend word.snd⟩
  rw [BitString.zeroExtend_self]

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout WordRAM
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  {count : ℕ} (order : step.Records v ≃ Fin count)

local notation "eval" => step.preparedTerm N term S grid
local notation "old" => term.order.demandAt (WidthNetwork.width (step.inputNetwork N)) m.motif
local notation "padded" =>
  gridCopies old S.resolution S.power *
    targetWidth (fun e => S.power * Fin.val (grid.direction m.motif e)) m.party
local notation "key" => step.partyKey v m (Sum.inr (Sum.inl ()))

/-- One padded write at the selected demand, from the raw argument's address. -/
noncomputable def demandRequest (raw : ℕ) : Request :=
  ⟨raw, (eval).sourceAddress v h bits order (order key), targetWidth old m.party, padded,
    S.frameTarget_fits old (grid.direction m.motif) m.party (grid.fits m.motif),
    step.demandWord v N term (ContractionReads.actual _ _) h.1 m⟩

/-- The request writes precisely the padded word used by the selected local map. -/
theorem demandRequest_writes (raw : ℕ) :
    (eval).WritesRecord v h bits order (step.demandRequest N term S grid v h bits m order raw)
      key := by
  apply (eval).writesRecord_of_word v h bits order _ key rfl
  let word := step.demandWord v N term (ContractionReads.actual _ _) h.1 m
  change (step.prepareWord N term v S grid h bits key).getD ⟨0, Fin.elim0⟩ =
    ⟨padded, BitString.zeroExtend word⟩
  rw [step.prepareWord_demand, Option.getD_some, S.frameTarget_eq_pad]

/-- The C/D job reads its raw bits directly from the actual prepared old wire. -/
theorem cdRequest_read (atC : Bool) (partyEq : m.party = cdParty atC) (mem : ℕ → ℕ) :
    let half := step.cdHalfKey v m atC partyEq
    let raw := (eval).sourceAddress v h bits order (order half)
    let q := step.demandRequest N term S grid v h bits m order raw
    (eval).ReadsKey v h bits order mem half →
    ∀ i : Fin q.old, mem (q.src + i.val) = (q.bits i).toNat := by
  intro half raw q read i
  let word := step.demandWord v N term (ContractionReads.actual _ _) h.1 m
  have value := step.sourceWord_cdHalf v m atC N term S grid h bits partyEq
  obtain ⟨size, before⟩ := (eval).sourceMemory_word v h bits order half word value
  let j := Fin.cast size.symm i
  exact (read j).trans (before i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
