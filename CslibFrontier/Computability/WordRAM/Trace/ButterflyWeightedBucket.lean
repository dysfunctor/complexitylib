/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralSlices

/-!
# Weighted verification at a physical cursor-zero bucket

The outgoing layer-zero words determine the active successor rows, choice slots
and events. At cursor zero, the local hidden sum therefore has at most one
contributing witness. The remaining tests read the literal initialization
slice, the sorter layers and the predecessor's final row from the actual ports.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers RowAdjacency BinaryChoice Jobs PublicWiring PublicBuses Probe

variable {h low t r k w : ℕ}

/-- Recover all active ticks of a bucket from its full source word array. -/
def recoverTicks (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (l : Lane h)
    (emit : Offset low → BitString (tickWidth r k w + memoryWidth h low w)) :
    Local pre cap (Tick r k w) l := fun j =>
  let o := (Batcher.coordinates h low (position pre cap j.val)).2
  let v := emit o ∘ Fin.castAdd (memoryWidth h low w)
  (slotPart v, rowPart v, eventPart v)

/-- The active guesses in one bucket occupy distinct low row offsets. -/
theorem activeTicks_le (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (l : Lane h) :
    Fintype.card {j : Fin t // lane pre cap j = l} ≤ 2 ^ low := by
  let f (j : {j : Fin t // lane pre cap j = l}) : Offset low :=
    (Batcher.coordinates h low (position pre cap j.val)).2
  have hinj : Function.Injective f := by
    intro i j hij
    have hp := (Batcher.coordinates h low).injective
      (Prod.ext (i.property.trans j.property.symm) hij)
    have he := congrArg Fin.val hp
    change pre + i.val.val = pre + j.val.val at he
    exact Subtype.ext (Fin.ext (Nat.add_left_cancel he))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- Reading packed active ticks returns the unique local hidden assignment. -/
theorem recoverTicks_localRows (pre : ℕ) (cap : pre + t = 2 ^ (h + low)) (start : Row r k)
    (l : Lane h) (literal : Offset low → BitString (EventOutput.outputWidth w))
    (z : Local pre cap.le (Tick r k w) l) :
    recoverTicks pre cap.le l (localRows pre cap start l literal z) = z := by
  funext j
  let o := (Batcher.coordinates h low (position pre cap.le j.val)).2
  have hrow := field_at_local pre cap.le (@Tick.row r k w) (fun _ => start) l z j
  have hslot := field_at_local pre cap.le (fun x : Tick r k w => x.1) (fun _ => (false, 0)) l z j
  have hevent := field_at_local pre cap.le (@Tick.event r k w) (fun _ => literal o) l z j
  have ha : (localRows pre cap start l literal z o ∘ Fin.castAdd (memoryWidth h low w)) =
      pack (z j).row (z j).1 (z j).event := by
    simp only [localRows, Function.comp_def, Fin.append_left]
    rw [hrow, hslot, hevent]
  unfold recoverTicks
  change (slotPart (localRows pre cap start l literal z o ∘ Fin.castAdd (memoryWidth h low w)),
    rowPart (localRows pre cap start l literal z o ∘ Fin.castAdd (memoryWidth h low w)),
    eventPart (localRows pre cap start l literal z o ∘ Fin.castAdd (memoryWidth h low w))) = z j
  rw [ha, row_pack, slot_pack, event_pack]
  rfl

open Classical in
/-- The weighted bucket uses a unique candidate read from the source ports and
compares its reconstructed source rows, including literal and keyed event fields. -/
noncomputable def weightedBucket {R : Type*} [CommSemiring R]
    (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → R)
    (l : Lane h) (literal : Offset low → BitString (EventOutput.outputWidth w))
    (out inc : Port h low r k w → Bool) : R :=
  let emitted := FreeInput.input out
  let z := recoverTicks pre cap.le l emitted
  if localRows pre cap start l literal z = emitted then
    lastWeight pre cap start g l z * Neighbors.factor (physicalSchedule h low r k w)
      (fun _ => emitted) (physicalFinish (t := t) pre cmp family alu p start) l out inc
  else 0

/-- The checks on the occupied ports, in the order the local verifier can execute them.
The outgoing last layer contains the chronological rows and the sorted memory rows. -/
def BucketChecks (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k)
    (l : Lane h) (literal : Offset low → BitString (EventOutput.outputWidth w))
    (out inc : Port h low r k w → Bool) : Prop :=
  let emitted := FreeInput.input out
  let z := recoverTicks pre cap.le l emitted
  let exit := fun o b => out (.inl (Fin.last ((h + low) * (h + low)), o, b))
  let predecessor := Neighbors.predecessor l inc
  localRows pre cap start l literal z = emitted ∧
    Neighbors.checks (physicalSchedule h low r k w) (fun _ => emitted) l out inc ∧
    checks pre (pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false))
      (fun (_ : Fin t) => native cmp family alu p) l
      (fun o => exit o ∘ Fin.castAdd (memoryWidth h low w))
      (predecessor.map fun word => word ∘ Fin.castAdd (memoryWidth h low w)) ∧
    Memory.bucket (h + low) (w + 1) w
      (fun o => exit o ∘ Fin.natAdd (tickWidth r k w))
      (predecessor.map fun word => word ∘ Fin.natAdd (tickWidth r k w))

open Classical in
/-- The actual factor applies its terminal weight once after the deterministic port tests. -/
theorem weightedBucket_eq_checks {R : Type*} [CommSemiring R]
    (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → R)
    (l : Lane h) (literal : Offset low → BitString (EventOutput.outputWidth w))
    (out inc : Port h low r k w → Bool) :
    weightedBucket pre cap cmp family alu p start g l literal out inc =
      if BucketChecks pre cap cmp family alu p start l literal out inc then
        lastWeight pre cap start g l (recoverTicks pre cap.le l (FreeInput.input out))
      else 0 := by
  simp only [weightedBucket, BucketChecks, Neighbors.factor, physicalFinish, Stationary.finish]
  split_ifs <;> simp_all

/-- The hidden-factor sum of the physical clock equals its readback evaluator.
A successful factor has exactly one candidate assignment of all active ticks. -/
theorem weightedBucket_eq_localFactor {R : Type*} [CommSemiring R]
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → R)
    (l : Lane h) (out inc : Port h low r k w → Bool) :
    FreeInput.localFactor (physicalSchedule h low r k w) (physicalRows pre cap start)
        (lastWeight pre.length cap start g)
        (physicalFinish (t := t) pre.length cmp family alu p start) l out inc =
      weightedBucket pre.length cap cmp family alu p start g l
        (literalAt pre ∘ Batcher.row l) out inc :=
  FreeInput.localFactor_readback _ _ _ _ _ _ _ (recoverTicks pre.length cap.le l)
    (recoverTicks_localRows pre.length cap start l (literalAt pre ∘ Batcher.row l))

open Classical in
/-- The actual coefficient clock's tensor at cursor zero applies the weighted
verifier to the occupied sides of the incident physical ports. -/
theorem tensor_eq_weightedBucket {R : Type*} [CommSemiring R]
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → R)
    (v : Position h) (hv : v.1.val = 0) (bits : Arc h → Port h low r k w → Bool) :
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let out := fun b => bits (v, b)
    let inc := fun b => bits (incoming v b)
    (physicalNetwork pre cap cmp family alu p start g).tensor v bits =
      if Butterfly.checks mask (fun _ _ => true) v out inc then
        weightedBucket pre.length cap cmp family alu p start g v.2
          (literalAt pre ∘ Batcher.row v.2) (selected mask v.1 out)
          (selected mask ((finRotate _).symm v.1) inc)
      else 0 := by
  intro mask out inc
  rw [physicalNetwork, tensor_of_bucket _ _ _ v hv]
  split
  · exact weightedBucket_eq_localFactor pre cap cmp family alu p start g _ _ _
  · rfl

/-- Literal advice words issued to this bucket, in the original order. -/
def bucketAdvice (h low t : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (l : Lane h) : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)) :=
  let pad := 2 ^ (h + low) - (advice.length + t)
  let base := l.val * 2 ^ low
  (advice.drop (LiteralSlices.cut pad advice.length base)).take
    (LiteralSlices.count pad advice.length base (2 ^ low))

/-- Issuing one bucket copies exactly its clipped interval and at most one word per row. -/
theorem bucketAdvice_length (h low t : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (l : Lane h) :
    let pad := 2 ^ (h + low) - (advice.length + t)
    (bucketAdvice h low t advice l).length =
      LiteralSlices.count pad advice.length (l.val * 2 ^ low) (2 ^ low) := by
  intro pad
  have hb := LiteralSlices.end_le pad advice.length (l.val * 2 ^ low) (2 ^ low)
  simp only [bucketAdvice, List.length_take, List.length_drop]
  exact min_eq_left (by dsimp only [pad] at hb; omega)

/-- The bucket's literal query needs only the physical first row and the row of the
first issued literal. Blank prefix rows and offsets after the advice use fixed words. -/
def issuedLiteral (base pad first : ℕ) (slice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (o : Offset low) : BitString (EventOutput.outputWidth w) :=
  let i := base + o.val
  if i < pad then Fin.append (probeBits false 0 0) (fun _ => false)
  else (slice[i - pad - first]?).elim (fun _ => false) fun e =>
    Fin.append (probeBits true e.1 e.2) (fun _ => false)

/-- The physical advice query at every row uses only this bucket's compact literal slice. -/
theorem issuedLiteral_eq (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (l : Lane h) :
    let pad := 2 ^ (h + low) - (advice.length + t)
    let base := l.val * 2 ^ low
    issuedLiteral (low := low) base pad (LiteralSlices.cut pad advice.length base)
      (bucketAdvice h low t advice l) =
      literalAt (literals h low t advice) ∘ Batcher.row l := by
  intro pad base
  funext o
  let i := base + o.val
  let j := i - pad
  let first := LiteralSlices.cut pad advice.length base
  let count := LiteralSlices.count pad advice.length base (2 ^ low)
  have hrow : (Batcher.row l o).val = i := by
    change o.val + 2 ^ low * l.val = l.val * 2 ^ low + o.val
    rw [Nat.mul_comm (2 ^ low), Nat.add_comm]
  have hlo : base ≤ i := Nat.le_add_right ..
  have hhi : i < base + 2 ^ low := Nat.add_lt_add_left o.isLt _
  let emit (e : Fin (2 ^ (w + 1)) × Fin (2 ^ w)) : BitString (EventOutput.outputWidth w) :=
    Fin.append (probeBits true e.1 e.2) (fun _ => false)
  change (if i < pad then _ else
    (((advice.drop first).take count)[j - first]?).elim (fun _ => false) emit) =
      (((literals h low t advice)[(Batcher.row l o).val]?).getD (fun _ => false))
  rw [hrow]
  by_cases hpad : i < pad
  · rw [ite_eq_left hpad]
    change _ = ((List.replicate pad _ ++ advice.map emit)[i]?).getD _
    rw [List.getElem?_append_left (by simpa only [List.length_replicate] using hpad),
      List.getElem?_replicate_of_lt hpad]
    rfl
  · rw [ite_eq_right hpad]
    have hj : pad + j = i := Nat.add_sub_of_le (Nat.le_of_not_gt hpad)
    have hfirst : first ≤ j := (Nat.min_le_right _ _).trans (Nat.sub_le_sub_right hlo pad)
    have hcut : first + (j - first) = j := Nat.add_sub_of_le hfirst
    have hmem : j - first < count ↔ j < advice.length := by
      have he := LiteralSlices.mem_iff (pad := pad) (length := advice.length)
        (base := base) (size := 2 ^ low) (i := j)
      change first ≤ j ∧ j < first + count ↔ _ at he
      rw [hj] at he
      omega
    change _ = ((List.replicate pad _ ++ advice.map emit)[i]?).getD _
    rw [List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_of_not_gt hpad),
      List.length_replicate, List.getElem?_map]
    by_cases hin : j < advice.length
    · rw [List.getElem?_take_of_lt (hmem.mpr hin), List.getElem?_drop, hcut,
        List.getElem?_eq_getElem hin]
      rfl
    · have hn : ((advice.drop first).take count).length ≤ j - first := by
        rw [List.length_take]
        exact (Nat.min_le_left _ _).trans (Nat.le_of_not_gt (hmem.not.mpr hin))
      rw [List.getElem?_eq_none hn, List.getElem?_eq_none (Nat.le_of_not_gt hin)]
      rfl

open Classical in
/-- The weighted private entry consumes only its own description words.
Every lane can be issued independently from the original literal image. -/
theorem tensor_eq_issuedBucket {R : Type*} [CommSemiring R]
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (bound : advice.length + t ≤ 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → R)
    (v : Position h) (hv : v.1.val = 0) (bits : Arc h → Port h low r k w → Bool) :
    let cap := length_literals advice bound
    let pre := (literals h low t advice).length
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let out := fun b => bits (v, b)
    let inc := fun b => bits (incoming v b)
    let pad := 2 ^ (h + low) - (advice.length + t)
    let base := v.2.val * 2 ^ low
    let literal := issuedLiteral (low := low) base pad (LiteralSlices.cut pad advice.length base)
      (bucketAdvice h low t advice v.2)
    (physicalNetwork (literals h low t advice) cap cmp family alu p start g).tensor v bits =
      if Butterfly.checks mask (fun _ _ => true) v out inc then
        weightedBucket pre cap cmp family alu p start g v.2 literal
          (selected mask v.1 out) (selected mask ((finRotate _).symm v.1) inc)
      else 0 := by
  intro cap pre mask out inc pad base literal
  have hl : literal = literalAt (literals h low t advice) ∘ Batcher.row v.2 :=
    issuedLiteral_eq advice v.2
  rw [hl]
  exact tensor_eq_weightedBucket _ cap cmp family alu p start g v hv bits

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
