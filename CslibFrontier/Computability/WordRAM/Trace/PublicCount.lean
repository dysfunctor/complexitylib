/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import all CslibFrontier.Computability.WordRAM.Trace.RowSignals
public import CslibFrontier.Computability.WordRAM.Trace.EventOutput
public import CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor

/-!
# The path sum of the physically wired public RAM

Accepted witnesses use the state-check, job and shared memory outputs of one circuit.
Removing the reserved idle reads leaves exactly the native chronological access log.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput

private def accesses {w t : ℕ} (bits : Fin t → BitString (outputWidth w)) : List Probe :=
  (List.ofFn (readAccess w ∘ bits)).flatten

private def commands {w t : ℕ} (bits : Fin t → BitString (outputWidth w)) : List Command :=
  (List.ofFn fun j => (readCommand w (bits j)).toList).flatten

private theorem commands_length {w t : ℕ} (bits : Fin t → BitString (outputWidth w)) :
    (commands bits).length ≤ t := by
  induction t with
  | zero => simp [commands]
  | succ t ih =>
    have hhead : (readCommand w (bits 0)).toList.length ≤ 1 := by
      cases readCommand w (bits 0) <;> simp
    have htail := ih (Fin.tail bits)
    simp only [commands, Fin.tail] at htail
    simp only [commands, List.ofFn_succ, List.flatten_cons, List.length_append]
    omega

private theorem mode_bound (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r w : ℕ} (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) :
    (signals family alu w p s x).action.mode < 16 := by
  exact (unpack_bounds w (fun i => ((joint family alu r w).eval interpretation
    (encodeInputs (decoded w (fields p[s.pc]?)) (stateBus w s) x.1
      ((BitString.equivFin w).symm x.2))) (Fin.castAdd (r * w + 1) i))).1

private theorem decode_generated (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r k w t : ℕ} (p : List (Instruction .exact r)) (xs : Fin t → Slot w)
    (start : Row r k) (ys : Fin t → Row r k) (cur : Result r) (z : Generated r)
    (bits : Fin t → BitString (outputWidth w))
    (hstart : readRow start = some cur)
    (hout : ∀ j, List.ofFn (bits j) =
      format w ((previous start ys j) .status).val
        (clockSignals family alu w p (readRow (previous start ys j)) (xs j)).action)
    (hz : generateRows family alu w p t xs cur ys = some z)
    (hbound : ∀ q ∈ z.log, Fits w q.address ∧ Fits w q.value) :
    accesses bits = z.log ∧ commands bits = z.commands ∧
      ∀ j, (EventOutput.readProbe w (bits j)).address = 2 ^ w →
        EventOutput.readProbe w (bits j) = idleProbe w := by
  induction t generalizing start cur z with
  | zero =>
    simp only [generateRows, Option.some.injEq] at hz
    subst z
    simp [accesses, commands]
  | succ t ih =>
    have hhead := hout 0
    rw [show previous start ys 0 = start from by simp [previous], hstart] at hhead
    have htail (j : Fin t) : List.ofFn (Fin.tail bits j) =
        format w ((previous (ys 0) (Fin.tail ys) j) .status).val
          (clockSignals family alu w p (readRow (previous (ys 0) (Fin.tail ys) j))
            (Fin.tail xs j)).action := by
      simpa only [previous_tail, Fin.tail] using hout j.succ
    have append_result (e : Event r) (last : Generated r) (next : Result r)
        (hn : readRow (ys 0) = some next)
        (ht : generateRows family alu w p t (Fin.tail xs) next (Fin.tail ys) = some last)
        (hgen : z = consLog e.commands e.log last)
        (he : readAccess w (bits 0) = e.log ∧
          (readCommand w (bits 0)).toList = e.commands ∧
          ((EventOutput.readProbe w (bits 0)).address = 2 ^ w →
            EventOutput.readProbe w (bits 0) = idleProbe w)) :
        accesses bits = z.log ∧ commands bits = z.commands ∧
          ∀ j, (EventOutput.readProbe w (bits j)).address = 2 ^ w →
            EventOutput.readProbe w (bits j) = idleProbe w := by
      obtain ⟨hlog, hcmd, hpad⟩ := ih (Fin.tail xs) (ys 0) (Fin.tail ys) next last (Fin.tail bits)
        hn htail ht (fun q hq => hbound q (by simp [hgen, consLog, hq]))
      refine ⟨?_, ?_, Fin.cases he.2.2 hpad⟩
      · rw [hgen]
        simpa only [accesses, List.ofFn_succ, List.flatten_cons, Function.comp_def,
          consLog, Fin.tail] using congrArg₂ (· ++ ·) he.1 hlog
      · rw [hgen]
        simpa only [commands, List.ofFn_succ, List.flatten_cons, consLog, Fin.tail] using
          congrArg₂ (· ++ ·) he.2.1 hcmd
    cases cur with
    | next s =>
      have hs : (start .status).val = 0 := by
        unfold readRow at hstart
        split at hstart <;> simp_all
      simp only [generateRows, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at hz
      obtain ⟨e, he, nxt, hn, tail, ht, rfl⟩ := hz
      let z' := signals family alu w p s (xs 0)
      have hc := decode_active z'.action z'.current
        (if z'.fault then .fault else .next ⟨z'.current.pc + 1, z'.arithmetic⟩)
        e (mode_bound family alu p s (xs 0)) ((signals_event family alu w p s (xs 0)).trans he)
        (fun q hq => hbound q (by simp [consLog, hq])) (bits 0)
        (by simpa only [hs, clockSignals] using hhead)
      exact append_result e tail nxt hn ht rfl hc
    | halt v | fault =>
      have hs : (start .status).val ≠ 0 := fun h => by simp [readRow, h] at hstart
      by_cases hslot : xs 0 = (false, 0)
      · simp only [generateRows, hslot, ite_true, Option.bind_eq_some_iff] at hz
        obtain ⟨nxt, hn, hz⟩ := hz
        have hd := decode_inactive _ hs (bits 0) hhead
        exact append_result ⟨nxt, [], []⟩ z nxt hn hz rfl
          ⟨readAccess_idle hd.1, hd.2.symm ▸ rfl, fun _ => hd.1⟩
      · simp [generateRows, hslot] at hz

private def dropIdle (w : ℕ) (p : Probe) : List Probe :=
  if p.address = 2 ^ w then [] else [p]

private theorem replay_dropIdle (w : ℕ) (xs : List Probe) (m : ℕ → ℕ) (hm : m (2 ^ w) = 0)
    (h : ∀ p ∈ xs, p.address = 2 ^ w → p = idleProbe w) :
    Probe.replayMemory (xs.flatMap (dropIdle w)) m = Probe.replayMemory xs m := by
  induction xs generalizing m with
  | nil => rfl
  | cons p ps ih =>
    have ht (q) (hq : q ∈ ps) := h q (List.mem_cons_of_mem _ hq)
    by_cases ha : p.address = 2 ^ w
    · obtain rfl := h p (List.mem_cons_self ..) ha
      simp [dropIdle, idleProbe, Probe.address, Probe.replayMemory, hm, ih m hm ht]
    · cases p with
      | read a v =>
        simp [dropIdle, Probe.address, show a ≠ 2 ^ w from ha, Probe.replayMemory, ih m hm ht]
      | write a v =>
        have hm' : Function.update m a v (2 ^ w) = 0 :=
          (Function.update_of_ne (Ne.symm (show a ≠ 2 ^ w from ha)) v m).trans hm
        simp [dropIdle, Probe.address, show a ≠ 2 ^ w from ha, Probe.replayMemory, ih _ hm' ht]

private theorem replay_accesses {w t : ℕ} (bits : Fin t → BitString (outputWidth w))
    (m : ℕ → ℕ) (hm : m (2 ^ w) = 0)
    (h : ∀ j, (EventOutput.readProbe w (bits j)).address = 2 ^ w →
      EventOutput.readProbe w (bits j) = idleProbe w) :
    Probe.replayMemory (accesses bits) m =
      Probe.replayMemory (List.ofFn fun j => EventOutput.readProbe w (bits j)) m := by
  have he : accesses bits =
      (List.ofFn fun j => EventOutput.readProbe w (bits j)).flatMap (dropIdle w) := by
    simp only [accesses, List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map,
      Function.comp_def, id_eq, readAccess, dropIdle]
  rw [he]
  apply replay_dropIdle _ _ m hm
  intro p hp
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
  exact h j

private theorem advice_bounds {w : ℕ} (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (ha : ∀ e ∈ advice, e.1.val < 2 ^ w) :
    (∀ a, Fits w (Probe.adviceMemory advice a)) ∧ Probe.adviceMemory advice (2 ^ w) = 0 := by
  unfold Probe.adviceMemory
  suffices ∀ (m : ℕ → ℕ), (∀ a, Fits w (m a)) → m (2 ^ w) = 0 →
      (∀ a, Fits w ((advice.foldl (fun z e => Function.update z e.1.val e.2.val) m) a)) ∧
        (advice.foldl (fun z e => Function.update z e.1.val e.2.val) m) (2 ^ w) = 0 from
    this (fun _ => 0) (fun _ => Nat.two_pow_pos w) rfl
  induction advice with
  | nil => exact fun _ hm hz => ⟨hm, hz⟩
  | cons e es ih =>
    intro m hm hz
    refine ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
      (Function.update m e.1.val e.2.val) (fun a => ?_)
      ((Function.update_of_ne (Nat.ne_of_gt (ha e (List.mem_cons_self ..))) _ _).trans hz)
    rw [Function.update_apply]
    split_ifs
    · exact e.2.isLt
    · exact hm a

/-- Read the terminal result and chronological job commands of a witness accepted by the
physical state and memory outputs. The starting row and advice are fixed by the public input. -/
def observed (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) : Option (JobPath r) :=
  let k := busWidth r w s.pc t
  let start := initialRow k s
  let x := Fin.append (Fin.append (packedRow start) y) (slotBits xs)
  let out := EventOutput.checkMemory advice
    (EventOutput.circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p)
  let bits := out.eval interpretation x
  let retained := bits ∘ Fin.castSucc
  let checks := retained ∘ Fin.castAdd (t * outputWidth w)
  let events := BitString.block (retained ∘ Fin.natAdd (t * ((r + 2) * 1)))
  if ∀ j i, BitString.block (BitString.block checks j) i 0 = true then
    if bits (Fin.last _) then
      (readRow (terminalRow start (rowBits r k t y))).map fun result => ⟨result, commands events⟩
    else none
  else none

/-- An accepted witness issues at most one command per physical public clock tick. -/
theorem observed_commands_le (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z) :
    z.commands.length ≤ t := by
  unfold observed at hz
  dsimp only at hz
  split_ifs at hz
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hz
  exact commands_length _

/-- The physically checked witness recovers the logical path and its issued commands. -/
theorem observed_eq (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (hs : ∀ i, Fits w (s.regs i))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (ha : ∀ e ∈ advice, e.1.val < 2 ^ w) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    observed emit addr sel cmp family alu w p t s advice xs y =
      @ite (Option (JobPath r)) (PublicClock.Accepts addr sel cmp family alu w p t s xs y)
        (Classical.propDecidable _)
        (verifyRows family alu w p t xs s (Probe.adviceMemory advice)
          (rowBits r (busWidth r w s.pc t) t y)) none := by
  classical
  let k := busWidth r w s.pc t
  let start := initialRow k s
  let ys := rowBits r k t y
  let x := Fin.append (Fin.append (packedRow start) y) (slotBits xs)
  let run := EventOutput.circuitry emit addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
  let output := (checkMemory advice run).eval interpretation x
  let events := BitString.block (run.eval interpretation x ∘ Fin.natAdd (t * ((r + 2) * 1)))
  have hchecks := eval_circuitry_checks emit addr sel cmp family alu (word_le_busWidth r w s.pc t)
    p x
  have hmemory := eval_checkMemory_outputs advice run x
  unfold observed
  dsimp only
  rw [hmemory, hchecks]
  by_cases hc : PublicClock.Accepts addr sel cmp family alu w p t s xs y
  · rw [ite_eq_left hc]
    have hc' := hc
    unfold PublicClock.Accepts at hc'
    rw [ite_eq_left hc']
    have hstart : readRow start = some (.next s) := read_initialRow w t s hs
    have hpath := all_circuitry_iff addr sel cmp family alu (pc := s.pc) p start ys xs
    dsimp only at hpath
    rw [(rowBits r k t).symm_apply_apply y] at hpath
    have hverified := (bankAccepts_iff cmp (clockSignals family alu w p) t xs _ ys).mp (hpath.mp hc)
    let path := generateRows family alu w p t xs (.next s) ys
    have hfit : ∀ z, path = some z →
        z.log.length ≤ t ∧ ∀ q ∈ z.log, Fits w q.address ∧ Fits w q.value :=
      fun _ hz => generateRows_log_bound cmp family alu w p hp t xs s ys hs (hstart ▸ hverified) hz
    have hresult : path.map (fun z => z.result) = readRow (terminalRow start ys) := by
      simpa only [hstart, Option.bind_some] using
        generateRows_terminal cmp family alu w p t xs start ys
          (hstart.symm ▸ clock_fits family alu w p t s xs hs) hverified
    rcases advice_bounds advice ha with ⟨hwords, hblank⟩
    rw [← hresult, verifyRows, sortGenerated_eq_replay w t _ path hwords hfit]
    cases hz : path with
    | none => simp
    | some z =>
      have hout (j : Fin t) := eval_circuitry_event_state emit addr sel cmp family alu
        (word_le_busWidth r w s.pc t) p start ys xs j
      dsimp only at hout
      rw [(rowBits r k t).symm_apply_apply y] at hout
      obtain ⟨hlog, hcmd, hpad⟩ := decode_generated family alu p xs start ys _ z events
        hstart hout hz (hfit z hz).2
      have hm : output (Fin.last _) = true ↔
          (Probe.replayMemory (List.ofFn fun j => EventOutput.readProbe w (events j))
            (Probe.adviceMemory advice)).isSome = true := eval_checkMemory_verdict advice run x
      rw [← replay_accesses events _ hblank hpad, hlog] at hm
      change (if output (Fin.last _) then _ else none) = _
      by_cases hv : output (Fin.last _) = true
      · dsimp only [events] at hcmd
        simp [hv, hm.mp hv, hcmd]
      · simp [hv, mt hm.mpr hv]
  · rw [ite_eq_right hc]
    unfold PublicClock.Accepts at hc
    rw [ite_eq_right hc]

/-- Summing the original Boolean witness and slot bits, using only the public circuit's
checks and physically issued commands, preserves every native job-path weight. -/
theorem sum_observed {M : Type*} [AddCommMonoid M] (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (hs : ∀ i, Fits w (s.regs i))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (ha : ∀ e ∈ advice, e.1.val < 2 ^ w) (g : JobPath r → M) :
    (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
      (observed emit addr sel cmp family alu w p t s advice xs y).elim 0 g) =
    ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w p t (.running (s.attach (Probe.adviceMemory advice))))).map
        (fun o => o.elim 0 g)).sum := by
  classical
  rw [← PublicClock.sum_circuitry addr sel cmp family alu w p hp t s (Probe.adviceMemory advice)
    ⟨hs, (advice_bounds advice ha).1⟩ g]
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun y _ => ?_
  rw [observed_eq emit addr sel cmp family alu w p hp t s hs advice ha xs y]
  by_cases h : PublicClock.Accepts addr sel cmp family alu w p t s xs y <;> simp [h]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
