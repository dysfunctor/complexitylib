/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyEventRows
import all CslibFrontier.Computability.WordRAM.Trace.PublicClock

/-!
# Register-clock comparisons on the chronological butterfly fields

Each active row tests one native transition using its carried predecessor, current
registers and public binary slot. The active window starts after the advice
prefix and ends before the padding of the physical sorter.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Probe Layers PublicWiring RowAdjacency BinaryChoice Jobs Circuits Circuits.Boolean

variable {h low t r k w width : ℕ}

/-- The public physical address of tick j following the initialization prefix. -/
def position (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (j : Fin t) :
    Fin (2 ^ (h + low)) := ⟨pre + j.val, by omega⟩

/-- Each offset inside the clock checks its current word and the preceding one.
The initial word is fixed even when a nonempty prefix precedes tick zero. -/
def checks (pre : ℕ) (start : BitString width)
    (step : Fin t → BitString width → BitString width → Prop)
    (l : Lane h) (v : Offset low → BitString width) (edge : Option (BitString width)) : Prop :=
  ∀ o, let i := (Batcher.row l o).val
    if hi : pre ≤ i ∧ i < pre + t then
      step ⟨i - pre, by omega⟩ (if i = pre then start else (Memory.nearby v edge o).getD start)
        (v o)
    else True

/-- The local windows and cross-bucket carries test precisely the chronological
transitions at the prescribed clock, including the empty window. -/
theorem checks_iff (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (start : BitString width)
    (step : Fin t → BitString width → BitString width → Prop)
    (v : Fin (2 ^ (h + low)) → BitString width) :
    (∀ l, checks pre start step l (fun o => v (Batcher.row l o))
      (if 0 < l.val then some (v (Batcher.row (Neighbors.previous l) (Neighbors.last low)))
       else none)) ↔
      ∀ j, step j (if _hj : j.val = 0 then start else v (position pre cap ⟨j.val - 1, by omega⟩))
        (v (position pre cap j)) := by
  have global (i : Fin (2 ^ (h + low))) (hi : pre ≤ i.val ∧ i.val < pre + t) :
      (if i.val = pre then start else (Memory.before v i).getD start) =
        (if hz : i.val - pre = 0 then start else
          v (position pre cap ⟨i.val - pre - 1, by omega⟩)) := by
    by_cases he : i.val = pre
    · simp [he]
    · have hp : 0 < i.val := by omega
      have hn : i.val - pre ≠ 0 := by omega
      simp only [he, hn, Memory.before, hp, ↓reduceIte, ↓reduceDIte, Option.getD_some]
      apply congrArg v
      apply Fin.ext
      change i.val - 1 = pre + (i.val - pre - 1)
      omega
  constructor
  · intro all j
    let i := position pre cap j
    let loc := Batcher.coordinates h low i
    have eqrow : Batcher.row loc.1 loc.2 = i := (Batcher.coordinates h low).symm_apply_apply i
    have hi : pre ≤ i.val ∧ i.val < pre + t := by
      dsimp [i, position]
      omega
    have hc := all loc.1 loc.2
    simp only [Memory.nearby_row, eqrow, hi, global i hi] at hc
    simpa [i, position] using hc
  · intro all l o
    dsimp only
    rw [Memory.nearby_row]
    split
    · rename_i hi
      rw [global _ hi]
      convert all ⟨(Batcher.row l o).val - pre, by omega⟩ using 1
      congr 2
      apply Fin.ext
      change _ = pre + (_ - pre)
      omega
    · trivial

/-- Chronological field containing the state after the tick, the public guess
and the raw probe and command emitted at that tick. -/
abbrev tickWidth (r k w : ℕ) := ((r + 2) * k + (w + 1)) + EventOutput.outputWidth w

/-- Serialize a native tick for the stationary fields of the sorter. -/
def pack (y : Row r k) (x : BinaryChoice.Slot w) (e : BitString (EventOutput.outputWidth w)) :
    BitString (tickWidth r k w) :=
  Fin.append (Fin.append (packedRow y) (Fin.append ((BitString.equivFin w).symm x.2)
    (fun _ => x.1))) e

/-- Decode the guessed register columns of a stationary tick. -/
def rowPart (v : BitString (tickWidth r k w)) : Row r k := fun c =>
  let i : Fin (r + 2) := match c with
    | .status => 0
    | .value => (0 : Fin (r + 1)).succ
    | .reg j => j.succ.succ
  BitString.equivFin k (BitString.block
    (v ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) i)

/-- Read the fixed binary-choice slot attached to the tick. -/
def slotPart (v : BitString (tickWidth r k w)) : BinaryChoice.Slot w :=
  let bits := v ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.natAdd ((r + 2) * k)
  (bits (Fin.last w), BitString.equivFin w (bits ∘ Fin.castAdd 1))

/-- The emitted event and command exposed directly at the source bucket. -/
def eventPart (v : BitString (tickWidth r k w)) : BitString (EventOutput.outputWidth w) :=
  v ∘ Fin.natAdd ((r + 2) * k + (w + 1))

/-- The register decoder recovers the packed register row. -/
theorem row_pack (y : Row r k) (x : BinaryChoice.Slot w)
    (e : BitString (EventOutput.outputWidth w)) : rowPart (pack y x e) = y := by
  funext c
  cases c <;> simp [rowPart, pack, Function.comp_def, block_packedRow, columnAt]
  rfl

/-- The choice decoder recovers the packed public slot. -/
theorem slot_pack (y : Row r k) (x : BinaryChoice.Slot w)
    (e : BitString (EventOutput.outputWidth w)) : slotPart (pack y x e) = x := by
  apply Prod.ext
  · change Fin.append _ _ (Fin.castAdd _ (Fin.natAdd _ (Fin.natAdd w (0 : Fin 1)))) = _
    simp only [Fin.append_left, Fin.append_right]
  · simp only [slotPart, pack, Function.comp_def, Fin.append_left, Fin.append_right,
      Equiv.apply_symm_apply]

/-- The event decoder recovers the packed physical probe and command word. -/
theorem event_pack (y : Row r k) (x : BinaryChoice.Slot w)
    (e : BitString (EventOutput.outputWidth w)) : eventPart (pack y x e) = e := by
  simp [eventPart, pack, Function.comp_def]

/-- Check the real successor comparator bits and the emitted event using the
instruction selected by the previous state and the current public slot. -/
def native (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) (p : List (Instruction .exact r))
    (u v : BitString (tickWidth r k w)) : Prop :=
  let y := rowPart u
  let z := clockSignals family alu w p (readRow y) (slotPart v)
  RowAdjacency.Checks cmp k z (rowPart v) ∧
    List.ofFn (eventPart v) = EventOutput.format w (y .status).val z.action

/-- The native checks at the physical bucket boundaries are equivalent to the complete
register bank and the specified probe and command at every actual clock tick. Prefix
and padding fields may be arbitrary. -/
theorem native_iff (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (ys : Fin t → Row r k)
    (xs : Fin t → BinaryChoice.Slot w) (es : Fin t → BitString (EventOutput.outputWidth w))
    (v : Fin (2 ^ (h + low)) → BitString (tickWidth r k w))
    (hv : ∀ j, v (position pre cap j) = pack (ys j) (xs j) (es j)) :
    let first := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
    (∀ l, checks pre first (fun (_ : Fin t) => native cmp family alu p) l
      (fun o => v (Batcher.row l o)) (if 0 < l.val then
       some (v (Batcher.row (Neighbors.previous l) (Neighbors.last low))) else none)) ↔
      BankAccepts cmp (clockSignals family alu w p) t xs (readRow start) ys ∧
        ∀ j, let y := PublicBuses.previous start ys j
          List.ofFn (es j) = EventOutput.format w (y .status).val
            (clockSignals family alu w p (readRow y) (xs j)).action := by
  intro first
  rw [checks_iff pre cap, bankAccepts_iff, PublicClock.checksPath_iff, ← forall_and]
  apply forall_congr'
  intro j
  by_cases hz : j.val = 0 <;>
    simp only [hz, hv, ↓reduceDIte, ↓reduceIte, native, first, row_pack, slot_pack, event_pack,
      PublicBuses.previous]

/-- Locate one field of an independently chosen bucket assignment by physical row. -/
def atRow {A : Lane h → Type*} {B : Type*} (field : ∀ l, A l → Offset low → B)
    (z : ∀ l, A l) (i : Fin (2 ^ (h + low))) : B :=
  let (l, o) := Batcher.coordinates h low i
  field l (z l) o

private theorem atRow_row {A : Lane h → Type*} {B : Type*} (field : ∀ l, A l → Offset low → B)
    (z : ∀ l, A l) (l : Lane h) (o : Offset low) :
    atRow field z (Batcher.row l o) = field l (z l) o := by
  exact congrArg (fun q : Lane h × Offset low => field q.1 (z q.1) q.2)
    (Batcher.coordinates_row l o)

open Classical in
/-- One closed butterfly checks the native instruction, successor registers, emitted
probe and command and sorted-memory replay for each assignment of the local witnesses.
Literal advice and padding events can be supplied by the same local encoders. -/
theorem contraction_native {A : Lane h → Type*} [∀ l, Fintype (A l)]
    {R : Type*} [CommSemiring R] (hh : 0 < h) (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k)
    (rows : ∀ l, A l → Offset low → Row r k) (slots : ∀ l, A l → Offset low → BinaryChoice.Slot w)
    (events : ∀ l, A l → Offset low → BitString (EventOutput.outputWidth w))
    (weight : ∀ l, A l → R) :
    let first := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
    let state := fun l z o => pack (rows l z o) (slots l z o) (events l z o)
    let raw := fun l z o => events l z o ∘ Fin.castAdd 3
    let d := h + low
    let sched := Batcher.schedule (Memory.sortKey d (w + 1) w) h low
    let sorted := fun (_ : Lane h) v e => if Memory.bucket d (w + 1) w v e then (1 : R) else 0
    let chron := fun l v e =>
      if checks pre first (fun (_ : Fin t) => native cmp family alu p) l v e then (1 : R) else 0
    let joined := Stationary.schedule (tickWidth r k w) sched
    let encode := fun l z o => Fin.append (state l z o) (Memory.eventWord raw l z o)
    (Butterfly.network (Neighbors.mask joined) (fun _ _ => true)
      (FreeInput.localFactor joined encode weight (Stationary.finish chron sorted))).contraction =
      ∑ z : ∀ l, A l,
        let ys := atRow rows z ∘ position pre cap
        let xs := atRow slots z ∘ position pre cap
        let es := atRow events z ∘ position pre cap
        if (replayMemory (List.ofFn (Memory.guessedEvents raw z)) (fun _ => 0)).isSome ∧
          BankAccepts cmp (clockSignals family alu w p) t xs (readRow start) ys ∧
          ∀ j, let y := PublicBuses.previous start ys j
            List.ofFn (es j) = EventOutput.format w (y .status).val
              (clockSignals family alu w p (readRow y) (xs j)).action
        then ∏ l, weight l (z l) else 0 := by
  intro first state raw d sched sorted chron joined encode
  rw [Memory.contraction_chronological_events hh state raw weight chron]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  by_cases hm : (replayMemory (List.ofFn (Memory.guessedEvents raw z)) (fun _ => 0)).isSome
  · simp only [hm, ↓reduceIte, true_and]
    let localOk (l : Lane h) := checks pre first (fun (_ : Fin t) => native cmp family alu p) l
      (state l (z l)) (if 0 < l.val then some
        (state (Neighbors.previous l) (z (Neighbors.previous l)) (Neighbors.last low)) else none)
    have ht := native_iff pre cap cmp family alu p start
      (atRow rows z ∘ position pre cap) (atRow slots z ∘ position pre cap)
      (atRow events z ∘ position pre cap) (atRow state z) (fun _ => rfl)
    simp only [atRow_row] at ht
    change (∀ l, localOk l) ↔ _ at ht
    simp only [← ht]
    change (∏ l, weight l (z l)) * (∏ l, if localOk l then (1 : R) else 0) = _
    by_cases ok : ∀ l, localOk l
    · simp [ok]
    · obtain ⟨l, hl⟩ := not_forall.mp ok
      have hz : (∏ k, if localOk k then (1 : R) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right hl)
      rw [hz, mul_zero, ite_eq_right ok]
  · simp [hm]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
