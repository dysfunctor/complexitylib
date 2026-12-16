/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyFreeInput
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyTraceCount
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyStationary
public import CslibFrontier.Computability.WordRAM.Trace.PublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PublicCount
import all CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import all CslibFrontier.Computability.WordRAM.Trace.RecordGeneration

/-!
# Physical event rows and literal initialization on the memory butterfly

A row appears for each public tick, including an idle tick. Advice writes occupy
their own fixed prefix and the initial contents supplied to every sorter cell are
zero. Both the row positions and the vector port sizes are independent of the witness.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory

open Probe Circuits Circuits.Boolean

variable {h low : ℕ}

/-- Initialization rows followed by the physical tag, address, and value of every tick. -/
def adviceEvents {a w t : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (raw : Fin t → BitString ((a + w) + 1)) : List Probe :=
  advice.map (fun z => write z.1.val z.2.val) ++ List.ofFn (Probe.readProbe a w ∘ raw)

/-- A shared padded clock can check every literal and tick starting from blank memory,
even when initialization assigns one address more than once. -/
theorem contraction_events {a w t : ℕ} (R : Type*) [CommSemiring R] (hh : 0 < h)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) (raw : Fin t → BitString ((a + w) + 1))
    (cap : advice.length + t ≤ 2 ^ (h + low)) :
    (network R h low a w (reserved (h + low) (adviceEvents advice raw) (fun _ => 0))
      (fun _ => 0)).contraction =
      if (replayMemory (List.ofFn (Probe.readProbe a w ∘ raw)) (adviceMemory advice)).isSome
      then 1 else 0 := by
  rw [contraction_reserved R hh a w _ _ (by simpa [adviceEvents] using cap) _
    (fun _ => Nat.two_pow_pos _)]
  · simp only [adviceEvents, replayMemory_append, Probe.replay_advice, Option.bind_some]
    rfl
  · intro q hq
    rcases List.mem_append.mp hq with left | right
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp left
      exact ⟨e.1.isLt, e.2.isLt⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp right
      simp only [Function.comp_apply, Probe.readProbe_address, Probe.readProbe_value]
      exact ⟨Fin.isLt _, Fin.isLt _⟩

/-- Raw physical probes produced by the event circuit before its Boolean memory check. -/
def eventBits {n checks t w : ℕ}
    (out : Circuit signature n (checks + t * EventOutput.outputWidth w)) (x : BitString n)
    (j : Fin t) : BitString (((w + 1) + w) + 1) :=
  BitString.block (out.eval interpretation x ∘ Fin.natAdd checks) j ∘ Fin.castAdd 3

/-- For an arbitrary physical event circuit and every input assignment, the actual
memory-check bit equals the contraction with only literal advice and one row per tick. -/
theorem contraction_event_output {n checks t w : ℕ} (hh : 0 < h)
    (out : Circuit signature n (checks + t * EventOutput.outputWidth w)) (x : BitString n)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cap : advice.length + t ≤ 2 ^ (h + low)) :
    (network ℕ h low (w + 1) w
      (reserved (h + low) (adviceEvents advice (eventBits out x)) (fun _ => 0))
      (fun _ => 0)).contraction =
      ((EventOutput.checkMemory advice out).eval interpretation x (Fin.last _)).toNat := by
  rw [contraction_events ℕ hh advice _ cap]
  have verdict := EventOutput.eval_checkMemory_verdict advice out x
  by_cases ok : (EventOutput.checkMemory advice out).eval interpretation x (Fin.last _) = true
  · exact (ite_eq_left (verdict.mp ok)).trans (by simp [ok])
  · have hz : (EventOutput.checkMemory advice out).eval interpretation x (Fin.last _) = false := by
      simpa using ok
    exact (ite_eq_right (mt verdict.mpr ok)).trans (by simp [hz])

open BinaryChoice Jobs PublicControl RowAdjacency PublicBuses PublicWiring OutputBuses
open PublicClock EventOutput

/-- Sum the native register witnesses and binary choices using the event circuit's local
flags, its actual output commands, and the butterfly's memory weight. Both record position
and padding are fixed in advance, including for rejected public witnesses. -/
noncomputable def observedWeight {R : Type*} [CommSemiring R] (h low : ℕ)
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (g : JobPath r → R)
    (xs : Fin t → BinaryChoice.Slot w) (y : BitString (t * rowWidth r (busWidth r w s.pc t))) : R :=
  let k := busWidth r w s.pc t
  let start := initialRow k s
  let x := Fin.append (Fin.append (packedRow start) y) (slotBits xs)
  let out := EventOutput.circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
  let bits := out.eval interpretation x
  let checks := bits ∘ Fin.castAdd (t * outputWidth w)
  let events := BitString.block (bits ∘ Fin.natAdd (t * ((r + 2) * 1)))
  let memWeight := (network ℕ h low (w + 1) w
    (reserved (h + low) (adviceEvents advice (eventBits out x)) (fun _ => 0))
    (fun _ => 0)).contraction
  if ∀ j i, BitString.block (BitString.block checks j) i 0 = true then
    (memWeight : R) * (readRow (terminalRow start (rowBits r k t y))).elim 0
      (fun result => g ⟨result, (List.ofFn fun j => (readCommand w (events j)).toList).flatten⟩)
  else 0

/-- This physical witness sum counts the actual native paths, with arbitrary weights of
their results and emitted command streams. It requires only a literal advice prefix and
one physical event record per tick at the memory sorter. -/
theorem sum_observedWeight {R : Type*} [CommSemiring R] (hh : 0 < h)
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := Compiler.fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧
      Fits w f.third)
    (t : ℕ) (s : Registers r) (hs : ∀ i, Fits w (s.regs i))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (ha : ∀ e ∈ advice, e.1.val < 2 ^ w) (cap : advice.length + t ≤ 2 ^ (h + low))
    (g : JobPath r → R) :
    (∑ xs : Fin t → BinaryChoice.Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
      observedWeight h low emit addr sel cmp family alu w p t s advice g xs y) =
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach (adviceMemory advice))))).map
          (fun o => o.elim 0 g)).sum := by
  classical
  rw [← PublicCount.sum_observed emit addr sel cmp family alu w p hp t s hs advice ha g]
  apply Finset.sum_congr rfl
  intro xs _
  apply Finset.sum_congr rfl
  intro y _
  unfold observedWeight PublicCount.observed
  simp only [eval_checkMemory_outputs, contraction_event_output hh _ _ advice cap]
  split
  · split
    · rename_i ht
      simp only [ht, Bool.toNat_true, Nat.cast_one, one_mul]
      cases readRow (terminalRow (initialRow (busWidth r w s.pc t) s)
        (rowBits r (busWidth r w s.pc t) t y)) <;> rfl
    · simp_all
  · rfl

open Layers

/-- The raw event of a guessed bucket history at its actual full chronological index. -/
def guessedEvents {A : Lane h → Type*} {a w : ℕ}
    (raw : ∀ l, A l → Offset low → BitString ((a + w) + 1)) (z : ∀ l, A l)
    (i : Fin (2 ^ (h + low))) : Probe :=
  let (l, o) := Batcher.coordinates h low i
  Probe.readProbe a w (raw l (z l) o)

/-- Encode each guessed event at its physical row, including its chronological key
and the zero initial word following explicit advice writes. -/
def eventWord {A : Lane h → Type*} {a w : ℕ}
    (raw : ∀ l, A l → Offset low → BitString ((a + w) + 1)) (l : Lane h) (z : A l)
    (o : Offset low) : BitString ((a + (h + low)) + fields a w) :=
  let q := Probe.readProbe a w (raw l z o)
  keyedRow a (fun _ => q) (fun _ => memoryRow a w (fun _ => 0) q) (Batcher.row l o)

open Classical in
private theorem contraction_eventWord {A : Lane h → Type*} {R : Type*} [CommSemiring R]
    {a w : ℕ} (hh : 0 < h) (raw : ∀ l, A l → Offset low → BitString ((a + w) + 1))
    (z : ∀ l, A l) :
    let d := h + low
    let p := Batcher.schedule (sortKey d a w) h low
    let finish := fun (_ : Lane h) v e => if bucket d a w v e then (1 : R) else 0
    (Butterfly.network (Neighbors.mask p) (fun _ _ => true)
      (Neighbors.factor p (fun l => eventWord raw l (z l)) finish)).contraction =
      if (replayMemory (List.ofFn (guessedEvents raw z)) (fun _ => 0)).isSome then 1 else 0 := by
  intro d p finish
  let probes := guessedEvents raw z
  have agree (l : Lane h) (o : Offset low) :
      probes (Batcher.row l o) = Probe.readProbe a w (raw l (z l) o) := by
    exact congrArg (fun q : Lane h × Offset low => Probe.readProbe a w (raw q.1 (z q.1) q.2))
      (Batcher.coordinates_row l o)
  have hin : (fun l => eventWord raw l (z l)) = fun l o =>
      keyedRow a probes (memoryRow a w (fun _ => 0) ∘ probes) (Batcher.row l o) := by
    funext l o
    simp only [eventWord, keyedRow, timeKey, Function.comp_apply, agree]
  have bounded (i) : Fits a (probes i).address ∧ Fits w (probes i).value := by
    dsimp only [probes, guessedEvents]
    rw [Probe.readProbe_address, Probe.readProbe_value]
    exact ⟨Fin.isLt _, Fin.isLt _⟩
  rw [hin]
  change (network R h low a w probes (fun _ => 0)).contraction = _
  rw [contraction_replay R hh a w probes _ (fun i => (bounded i).1) (fun i => (bounded i).2)
    (fun _ => Nat.two_pow_pos _)]

open Classical in
/-- A single fixed closed tensor network counts independent hidden bucket histories
subject to global chronological replay. Its local sources can fix literals and padding
or emit an event from a private witness. Repeated event records retain their true
witness multiplicity. -/
theorem contraction_guessed_events {A : Lane h → Type*} [∀ l, Fintype (A l)]
    {R : Type*} [CommSemiring R] {a w : ℕ} (hh : 0 < h)
    (raw : ∀ l, A l → Offset low → BitString ((a + w) + 1)) (weight : ∀ l, A l → R) :
    let d := h + low
    let p := Batcher.schedule (sortKey d a w) h low
    let finish := fun (_ : Lane h) v e => if bucket d a w v e then (1 : R) else 0
    (Butterfly.network (Neighbors.mask p) (fun _ _ => true)
      (FreeInput.localFactor p (eventWord raw) weight finish)).contraction =
      ∑ z : ∀ l, A l, if (replayMemory (List.ofFn (guessedEvents raw z)) (fun _ => 0)).isSome
        then ∏ l, weight l (z l) else 0 := by
  intro d p finish
  rw [FreeInput.contraction_local hh]
  apply Finset.sum_congr rfl
  intro z _
  rw [contraction_eventWord hh]
  split <;> simp

open Classical in
/-- One fixed butterfly simultaneously checks chronological rows and sorted memory
events emitted by the same local guesses. Each chronological boundary sees the last
row of the preceding bucket, even while the event bits cross comparator links. -/
theorem contraction_chronological_events {A : Lane h → Type*} [∀ l, Fintype (A l)]
    {R : Type*} [CommSemiring R] {a w side : ℕ} (hh : 0 < h)
    (state : ∀ l, A l → Offset low → BitString side)
    (raw : ∀ l, A l → Offset low → BitString ((a + w) + 1)) (weight : ∀ l, A l → R)
    (chron : Neighbors.Weight h low side R) :
    let d := h + low
    let p := Batcher.schedule (sortKey d a w) h low
    let finish := fun (_ : Lane h) v e => if bucket d a w v e then (1 : R) else 0
    let joined := Stationary.schedule side p
    let encode := fun l z o => Fin.append (state l z o) (eventWord raw l z o)
    (Butterfly.network (Neighbors.mask joined) (fun _ _ => true)
      (FreeInput.localFactor joined encode weight (Stationary.finish chron finish))).contraction =
      ∑ z : ∀ l, A l, if (replayMemory (List.ofFn (guessedEvents raw z)) (fun _ => 0)).isSome
        then (∏ l, weight l (z l)) *
          ∏ l, chron l (state l (z l)) (if 0 < l.val then
            some (state (Neighbors.previous l) (z (Neighbors.previous l)) (Neighbors.last low))
            else none) else 0 := by
  intro d p finish joined encode
  rw [FreeInput.contraction_local hh]
  apply Finset.sum_congr rfl
  intro z _
  rw [Stationary.contraction p hh (fun l => state l (z l)) (fun l => eventWord raw l (z l)),
    contraction_eventWord hh]
  split <;> simp

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory
