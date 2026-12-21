/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClockCount
import all CslibFrontier.Computability.WordRAM.Trace.RowClock
import all CslibFrontier.Computability.WordRAM.Trace.RowSignals
import all CslibFrontier.Computability.WordRAM.Trace.RowAdjacency

/-!
# One closed butterfly for a native binary clock

Leading literal rows initialize blank memory. Each active tick guesses a slot,
successor state and emitted word. Only the last physical bucket charges the
terminal result, including when every row is an initialization row.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers RowAdjacency BinaryChoice Jobs Circuits Circuits.Boolean PublicWiring PublicBuses Probe

variable {h low t r k w : ℕ}

/-- All local data guessed at one active tick. -/
abbrev Tick (r k w : ℕ) := BinaryChoice.Slot w × Row r k × BitString (EventOutput.outputWidth w)

/-- Register word guessed at an active tick. -/
def Tick.row : Tick r k w → Row r k
  | (_, y, _) => y

/-- Probe and command guessed at an active tick. -/
def Tick.event : Tick r k w → BitString (EventOutput.outputWidth w)
  | (_, _, e) => e

/-- Address of the last physical row. -/
def finalPos (h low : ℕ) : Fin (2 ^ (h + low)) :=
  ⟨2 ^ (h + low) - 1, by have := Nat.two_pow_pos (h + low); omega⟩

/-- A blank read fills each unused row before any literal advice write. -/
def literals (h low t : ℕ) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    List (BitString (EventOutput.outputWidth w)) :=
  let event := fun (b : BitString (EventOutput.probeWidth w)) => Fin.append b (fun _ => false)
  List.replicate (2 ^ (h + low) - (advice.length + t)) (event (probeBits false 0 0)) ++
    advice.map (fun e => event (probeBits true e.1 e.2))

/-- The literal prefix occupies every row before the first active tick. -/
theorem length_literals (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cap : advice.length + t ≤ 2 ^ (h + low)) :
    (literals h low t advice).length + t = 2 ^ (h + low) := by
  simp only [literals, List.length_append, List.length_replicate, List.length_map]
  omega

private theorem replay_literals (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) :
    replayMemory ((literals h low t advice).map (fun e =>
      Probe.readProbe (w + 1) w (e ∘ Fin.castAdd 3))) (fun _ => 0) =
      some (adviceMemory advice) := by
  have pad (n : ℕ) : replayMemory (List.replicate n (read 0 0)) (fun _ => 0) =
      some (fun _ => 0) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, replayMemory, ih]
  simp only [literals, List.map_append, List.map_replicate, Function.comp_def,
    Fin.append_left, readProbe_probeBits, Bool.false_eq_true, ↓reduceIte, Fin.val_zero,
    List.map_map, replayMemory_append, pad, Option.bind_some]
  exact Probe.replay_writes advice (fun e => e.1.val) (fun e => e.2.val) _

/-- Fixed public word at a prefix address. -/
def literalAt (pre : List (BitString (EventOutput.outputWidth w))) (i : Fin (2 ^ (h + low))) :
    BitString (EventOutput.outputWidth w) := pre[i.val]?.getD (fun _ => false)

private theorem ofFn_events (pre : List (BitString (EventOutput.outputWidth w)))
    (cap : pre.length + t = 2 ^ (h + low)) (z : ∀ l, Local pre.length cap.le (Tick r k w) l) :
    let event := field pre.length cap.le (@Tick.event r k w) (literalAt pre)
    let raw := fun l a o => event l a o ∘ Fin.castAdd 3
    List.ofFn (Memory.guessedEvents raw z) =
      (pre ++ List.ofFn (fun j => (histories pre.length cap.le _ z j).2.2)).map
        (fun v => Probe.readProbe (w + 1) w (v ∘ Fin.castAdd 3)) := by
  intro event raw
  let post := fun j => (histories pre.length cap.le _ z j).2.2
  let read := fun (v : BitString (EventOutput.outputWidth w)) =>
    Probe.readProbe (w + 1) w (v ∘ Fin.castAdd 3)
  have value (i : Fin (2 ^ (h + low))) :
      Memory.guessedEvents raw z i = read (atRow event z i) := rfl
  apply List.ext_getElem (by simp [cap])
  intro i hi hj
  rw [List.getElem_ofFn, value, List.getElem_map]
  apply congrArg read
  by_cases hp : i < pre.length
  · rw [List.getElem_append_left hp]
    have inactive : ¬(pre.length ≤ i ∧ i < pre.length + t) := by omega
    rw [atRow_field_inactive _ _ _ _ _ _ inactive]
    simp [literalAt, hp]
  · rw [List.getElem_append_right (Nat.le_of_not_gt hp), List.getElem_ofFn]
    let j : Fin t := ⟨i - pre.length, by simp only [List.length_ofFn] at hi; omega⟩
    have eqn : (⟨i, by simpa using hi⟩ : Fin (2 ^ (h + low))) = position pre.length cap.le j :=
      Fin.ext (by dsimp [position, j]; omega)
    rw [eqn, atRow_field]
    rfl

/-- Only the bucket containing the final physical word charges the terminal outcome. -/
def lastWeight {R : Type*} [Zero R] [One R] (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (start : Row r k) (g : Result r → R) (l : Lane h) (z : Local pre cap.le (Tick r k w) l) : R :=
  let q := Batcher.coordinates h low (finalPos h low)
  if l = q.1 then
    (readRow (field pre cap.le (@Tick.row r k w) (fun _ => start) l z q.2)).elim 0 g
  else 1

private theorem prod_lastWeight {R : Type*} [CommSemiring R] (pre : ℕ)
    (cap : pre + t = 2 ^ (h + low)) (start : Row r k) (g : Result r → R)
    (z : ∀ l, Local pre cap.le (Tick r k w) l) :
    (∏ l, lastWeight pre cap start g l (z l)) =
      terminalWeight start (fun j => (histories pre cap.le _ z j).2.1) g := by
  classical
  let q := Batcher.coordinates h low (finalPos h low)
  rw [Finset.prod_eq_single q.1]
  · simp only [lastWeight, q, ↓reduceIte, terminalWeight]
    apply congrArg (fun y => (readRow y).elim 0 g)
    change atRow (field pre cap.le (@Tick.row r k w) (fun _ => start)) z
      (finalPos h low) = _
    cases t with
    | zero =>
      rw [atRow_field_inactive]
      · simp [terminalRow]
      · omega
    | succ t =>
      have eqn : finalPos h low = position pre cap.le (Fin.last t) := by
        apply Fin.ext
        change 2 ^ (h + low) - 1 = pre + t
        omega
      rw [eqn, atRow_field]
      simp [terminalRow, Tick.row]
  · intro l _ hl
    exact ite_eq_right hl
  · simp

/-- Bit indices of the actual vector carried by each physical arc of the clock. -/
abbrev Port (h low r k w : ℕ) :=
  Neighbors.Slot h low (tickWidth r k w + ((w + 1 + (h + low)) + Memory.fields (w + 1) w))
    ((h + low) * (h + low))

/-- The event suffix follows the sorting schedule. The chronological fields are stationary. -/
noncomputable def physicalSchedule (h low r k w : ℕ) :
    Schedule h low
      (tickWidth r k w + ((w + 1 + (h + low)) + Memory.fields (w + 1) w))
      ((h + low) * (h + low)) :=
  Stationary.schedule (tickWidth r k w)
    (Batcher.schedule (Memory.sortKey (h + low) (w + 1) w) h low)

/-- Width of the sorter payload and its chronological key. -/
abbrev memoryWidth (h low w : ℕ) := (w + 1 + (h + low)) + Memory.fields (w + 1) w

/-- Pack the source row using just the literal words at this bucket's offsets. The
routed memory word uses the same event as the stationary chronological field. -/
def localRows (pre : ℕ) (cap : pre + t = 2 ^ (h + low)) (start : Row r k)
    (l : Lane h) (literal : Offset low → BitString (EventOutput.outputWidth w))
    (z : Local pre cap.le (Tick r k w) l) (o : Offset low) :
    BitString (tickWidth r k w + memoryWidth h low w) :=
  let row := field pre cap.le (@Tick.row r k w) (fun _ => start)
  let slot := field pre cap.le (fun x : Tick r k w => x.1) (fun _ => (false, 0))
  let event := fun q => field pre cap.le (@Tick.event r k w) (fun _ => literal q) l z q
  let raw := fun q => event q ∘ Fin.castAdd 3
  Fin.append (pack (row l z o) (slot l z o) (event o))
    (Memory.eventWord (fun _ _ q => raw q) l z o)

/-- The complete source row with this bucket's literals read in the initial network. -/
def physicalRows (pre : List (BitString (EventOutput.outputWidth w)))
    (cap : pre.length + t = 2 ^ (h + low)) (start : Row r k)
    (l : Lane h) :
    Local pre.length cap.le (Tick r k w) l → Offset low →
      BitString (tickWidth r k w + memoryWidth h low w) :=
  localRows pre.length cap start l (literalAt pre ∘ Batcher.row l)

open Classical in
/-- The terminal schedule row checks the chronological transition and sorted memory fields. -/
noncomputable def physicalFinish {R : Type*} [CommSemiring R] (pre : ℕ)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) :
    Neighbors.Weight h low
      (tickWidth r k w + ((w + 1 + (h + low)) + Memory.fields (w + 1) w)) R :=
  let first := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
  let d := h + low
  let sorted := fun (_ : Lane h) v e => if Memory.bucket d (w + 1) w v e then (1 : R) else 0
  let chron := fun l v e =>
    if checks pre first (fun (_ : Fin t) => native cmp family alu p) l v e then (1 : R)
    else 0
  Stationary.finish chron sorted

/-- The fixed closed four-port clock network. Every hidden assignment belongs to
one physical bucket, and the terminal weight depends on one state word. -/
noncomputable def physicalNetwork {R : Type*} [CommSemiring R]
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → R) :
    Circuits.Frontier.TensorNetwork R (Port h low r k w → Bool) (Position h) (Arc h) :=
  Butterfly.network (Neighbors.mask (physicalSchedule h low r k w)) (fun _ _ => true)
    (FreeInput.localFactor (physicalSchedule h low r k w) (physicalRows pre cap start)
      (lastWeight pre.length cap start g)
      (physicalFinish (t := t) pre.length cmp family alu p start))

open Classical in
/-- The contraction counts the actual native terminal paths. Its only inputs are
the machine, initial state, literal advice image and a clock that fits the fixed
physical grid. Prefix padding and early termination preserve multiplicities. -/
theorem contraction_paths {R : Type*} [CommSemiring R] (hh : 0 < h) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) (w : ℕ)
    (p : List (Instruction .exact r)) (hp : ∀ pc : ℕ, let f := fields p[pc]?
      Fits w f.first ∧ Fits w f.second ∧ Fits w f.third) (t : ℕ) (s : Registers r)
    (hs : ∀ i, Fits w (s.regs i)) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (ha : ∀ e ∈ advice, e.1.val < 2 ^ w) (bound : advice.length + t ≤ 2 ^ (h + low))
    (g : Result r → R) :
    let k := busWidth r w s.pc t
    let start := initialRow k s
    (physicalNetwork (literals h low t advice) (length_literals advice bound) cmp family alu
      p start g).contraction = ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach (adviceMemory advice))))).map
          (fun o => o.elim 0 (fun z => g z.result))).sum := by
  classical
  intro k start
  let pre := literals h low t advice
  have cap : pre.length + t = 2 ^ (h + low) := length_literals advice bound
  let row := field pre.length cap.le (@Tick.row r k w) (fun _ => start)
  let slot := field pre.length cap.le (fun x : Tick r k w => x.1) (fun _ => (false, 0))
  let event := field pre.length cap.le (@Tick.event r k w) (literalAt pre)
  let term (v : Fin t → Tick r k w) :=
    if Valid cmp family alu p start (adviceMemory advice) (fun j => (v j).1)
      (fun j => (v j).2.1) (fun j => (v j).2.2) then terminalWeight start (fun j => (v j).2.1) g
    else 0
  trans ∑ v, term v
  · rw [← sum_histories pre.length cap.le term]
    refine (contraction_native hh pre.length cap.le cmp family alu p start row slot event
      (lastWeight pre.length cap start g)).trans ?_
    apply Finset.sum_congr rfl
    intro z _
    have get {B : Type} (f : Tick r k w → B) (lit : Fin (2 ^ (h + low)) → B) :
        atRow (field pre.length cap.le f lit) z ∘ position pre.length cap.le =
          fun j => f (histories pre.length cap.le _ z j) := by
      funext j
      exact atRow_field _ _ _ _ _ _
    simp only [ofFn_events pre cap, List.map_append, List.map_ofFn, replayMemory_append,
      replay_literals, Option.bind_some, prod_lastWeight, row, slot, event, term, Valid, pre]
    rw [get (B := BinaryChoice.Slot w) (fun x => x.1) (fun _ => (false, 0)),
      get (@Tick.row r k w) (fun _ => start),
      get (@Tick.event r k w) (literalAt pre)]
    split
    · rename_i ok
      exact (ite_eq_left ok).symm
    · rename_i bad
      exact (ite_eq_right bad).symm
  · rw [← sum_valid emit addr sel cmp family alu w p hp t s hs advice ha g]
    let e := Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => BinaryChoice.Slot w)
      (fun _ => Row r k × BitString (EventOutput.outputWidth w))
    rw [← e.symm.sum_comp term, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro xs _
    let e' := Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => Row r k)
      (fun _ => BitString (EventOutput.outputWidth w))
    rw [← e'.symm.sum_comp, Fintype.sum_prod_type]
    rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
