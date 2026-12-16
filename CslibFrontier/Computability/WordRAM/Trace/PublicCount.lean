/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.InstructionROM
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
    change ((List.ofFn fun j => (readCommand w (bits j)).toList).flatten).length ≤ t + 1
    rw [List.ofFn_succ, List.flatten_cons, List.length_append]
    change (readCommand w (bits 0)).toList.length + (commands (Fin.tail bits)).length ≤ t + 1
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
      simp only [generateRows] at hz
      cases he : compiledEvent family alu w p s (xs 0) with
      | none => simp [he] at hz
      | some e =>
        simp only [he, Option.bind_eq_bind, Option.bind_some] at hz
        cases hn : readRow (ys 0) with
        | none => simp [hn] at hz
        | some nxt =>
          rw [hn, Option.bind_some] at hz
          cases ht : generateRows family alu w p t (Fin.tail xs) nxt (Fin.tail ys) with
          | none => simp [ht] at hz
          | some tail =>
            simp only [ht, Option.map_some, Option.some.injEq] at hz
            have hlog (q : Probe) (hq : q ∈ e.log) :=
              hbound q (by simp [← hz, consLog, hq])
            let z' := signals family alu w p s (xs 0)
            have hsig := (signals_event family alu w p s (xs 0)).trans he
            have hc := decode_active z'.action z'.current
              (if z'.fault then .fault else .next ⟨z'.current.pc + 1, z'.arithmetic⟩)
              e (mode_bound family alu p s (xs 0)) hsig hlog (bits 0)
              (by simpa only [hs, clockSignals] using hhead)
            exact append_result e tail nxt hn ht hz.symm hc
    | halt v | fault =>
      have hs : (start .status).val ≠ 0 := by
        intro h
        simp [readRow, h] at hstart
      by_cases hslot : xs 0 = (false,0)
      · simp only [generateRows, hslot, ite_true] at hz
        cases hn : readRow (ys 0) with
        | none => simp [hn] at hz
        | some nxt =>
          simp only [hn, Option.bind_some] at hz
          have hd := decode_inactive _ hs (bits 0) hhead
          exact append_result ⟨nxt, [], []⟩ z nxt hn hz rfl
            ⟨readAccess_idle hd.1, by rw [hd.2]; rfl, fun _ => hd.1⟩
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
    · have hp := h p (List.mem_cons_self ..) ha
      subst p
      simp [dropIdle, idleProbe, Probe.address, Probe.replayMemory, hm, ih m hm ht]
    · cases p with
      | read a v =>
        have hne : a ≠ 2 ^ w := ha
        simp [dropIdle, Probe.address, hne, Probe.replayMemory, ih m hm ht]
      | write a v =>
        have hne : a ≠ 2 ^ w := ha
        have hm' : (Function.update m a v) (2 ^ w) = 0 := by
          rw [Function.update_of_ne hne.symm, hm]
        simp [dropIdle, Probe.address, hne, Probe.replayMemory, ih _ hm' ht]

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
  | nil => intro m hm hz; exact ⟨hm, hz⟩
  | cons e es ih =>
    intro m hm hz
    have he := ha e (List.mem_cons_self ..)
    refine ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
      (Function.update m e.1.val e.2.val) ?_ ?_
    · intro a
      by_cases h : a = e.1.val
      · rw [h, Function.update_self]
        exact e.2.isLt
      · simpa only [Function.update_of_ne h] using hm a
    · exact (Function.update_of_ne (Nat.ne_of_gt he) _ _).trans hz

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
  split at hz
  · split at hz
    · generalize readRow (terminalRow (initialRow (busWidth r w s.pc t) s)
        (rowBits r (busWidth r w s.pc t) t y)) = result at hz
      cases result with
      | none => contradiction
      | some result =>
        simp only [Option.map_some, Option.some.injEq] at hz
        subst z
        exact commands_length _
    · contradiction
  · contradiction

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
  have horiginal :
      (run.eval interpretation x ∘ Fin.castAdd (t * outputWidth w)) =
        (PublicClock.circuitry addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p).eval
          interpretation x := hchecks
  unfold observed
  change (if ∀ j i, BitString.block
      (BitString.block ((output ∘ Fin.castSucc) ∘ Fin.castAdd (t * outputWidth w)) j) i 0 = true
    then if output (Fin.last _) then
      (readRow (terminalRow start ys)).map (fun result => JobPath.mk result
        (commands (BitString.block ((output ∘ Fin.castSucc) ∘ Fin.natAdd (t * ((r + 2) * 1))))))
    else none else none) = _
  rw [hmemory, horiginal]
  have heq : (∀ j i, BitString.block (BitString.block
      ((PublicClock.circuitry addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p).eval
        interpretation x) j) i 0 = true) ↔
      PublicClock.Accepts addr sel cmp family alu w p t s xs y := Iff.rfl
  by_cases hc : PublicClock.Accepts addr sel cmp family alu w p t s xs y
  · rw [ite_eq_left (heq.mpr hc), ite_eq_left hc]
    have hstart : readRow start = some (.next s) := read_initialRow w t s hs
    have hpath := all_circuitry_iff addr sel cmp family alu (pc := s.pc) p start ys xs
    dsimp only at hpath
    rw [show (rowBits r k t).symm ys = y from (rowBits r k t).symm_apply_apply y] at hpath
    have hbank := hpath.mp hc
    have hverified := (bankAccepts_iff cmp (clockSignals family alu w p) t xs _ ys).mp hbank
    let path := generateRows family alu w p t xs (.next s) ys
    have hfit : ∀ z, path = some z →
        z.log.length ≤ t ∧ ∀ q ∈ z.log, Fits w q.address ∧ Fits w q.value := by
      intro z hz
      exact generateRows_log_bound cmp family alu w p hp t xs s ys hs
        (hstart ▸ hverified) hz
    have htrajectory : ∀ j,
        (trajectory (clockSignals family alu w p) t xs (readRow start) j).FitsBus k := by
      rw [hstart]
      exact clock_fits family alu w p t s xs hs
    have hresult : path.map (fun z => z.result) = readRow (terminalRow start ys) := by
      simpa only [hstart, Option.bind_some] using
        generateRows_terminal cmp family alu w p t xs start ys htrajectory hverified
    rcases advice_bounds advice ha with ⟨hwords, hblank⟩
    rw [← hresult]
    change (if output (Fin.last _) then (path.map (fun z => z.result)).map
      (fun result => ⟨result, commands events⟩) else none) = sortGenerated w t _ path
    rw [sortGenerated_eq_replay w t _ path hwords hfit]
    cases hz : path with
    | none => simp
    | some z =>
      have hout (j : Fin t) := eval_circuitry_event_state emit addr sel cmp family alu
        (word_le_busWidth r w s.pc t) p start ys xs j
      have hformats (j : Fin t) : List.ofFn (events j) =
          format w ((previous start ys j) .status).val
            (clockSignals family alu w p (readRow (previous start ys j)) (xs j)).action := by
        dsimp only at hout
        rw [show (rowBits r k t).symm ys = y from (rowBits r k t).symm_apply_apply y] at hout
        exact hout j
      obtain ⟨hlog, hcmd, hpad⟩ := decode_generated family alu p xs start ys _ z events
        hstart hformats hz (hfit z hz).2
      have hm := eval_checkMemory_verdict advice run x
      change (output (Fin.last _) = true ↔
        (Probe.replayMemory (List.ofFn fun j => EventOutput.readProbe w (events j))
          (Probe.adviceMemory advice)).isSome = true) at hm
      rw [← replay_accesses events _ hblank hpad, hlog] at hm
      by_cases hv : output (Fin.last _) = true
      · simp [hv, hm.mp hv, hcmd]
      · have hr : ¬(Probe.replayMemory z.log (Probe.adviceMemory advice)).isSome = true :=
          fun h => hv (hm.mpr h)
        simp only [Option.bind_some, ite_eq_right hv, ite_eq_right hr]
  · rw [ite_eq_right (fun h => hc (heq.mp h)), ite_eq_right hc]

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

open Circuits.Frontier Turing Turing.SignedReplay.PrivateBatch

/-- The physical public witness and one fixed trivalent readback graph recover the
completed native path count after the private processors evaluate the chunks. -/
theorem exists_completed_path_readback (w n t : ℕ) (hn : 4096 ≤ n) (hw : n.sqrt < 2 ^ w) :
    let L := processorCount w n t * (n / 8)
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork ℤ (Fin (L + L)) V E), N.Trivalent ∧
      N.volume ≤
        2 * (L + L) + 8 * (Probe.traceCheck (Nat.clog 2 (L + L)) (Nat.clog 2 L) 1).size + 37 ∧
      ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
        (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
        {r : ℕ} (p : List (Instruction .exact r)),
        (∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third) →
        ∀ (s : Registers r), (∀ i, Fits w (s.regs i)) →
        ∀ (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))),
          (∀ e ∈ advice, e.1.val < 2 ^ w) → ∀ d : MultiTapeTM.Universal.Desc,
        (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
          ((observed emit addr sel cmp family alu w p t s advice xs y).bind
            (JobPath.accepted n.sqrt)).elim 0 (fun js =>
              ∑ ys : BitString L, N.contraction (Fin.append (writer w n t js) ys) *
                ((blocks (n / 8) (processorCount w n t) (List.ofFn ys)).map
                  (chunkCount n d)).prod))
          = ((OracleComp.interpret (spec := unifSpec) answers
            (nativeJobs w p t (.running (s.attach (Probe.adviceMemory advice))))).map (fun o =>
              (o.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  dsimp only
  obtain ⟨V, E, _, _, _, N, ht, hvol, hnet⟩ := exists_jobPath_readback w n t hn hw
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, ht, hvol, ?_⟩
  intro emit addr sel cmp family alu r p hp s hs advice ha d
  let g (z : JobPath r) := (z.accepted n.sqrt).elim 0 (privateWeight n d)
  calc
    _ = ∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
          (observed emit addr sel cmp family alu w p t s advice xs y).elim 0 g := by
        refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun y _ => ?_
        cases hz : observed emit addr sel cmp family alu w p t s advice xs y with
        | none => rfl
        | some z => exact hnet z (observed_commands_le emit addr sel cmp family alu
          w p t s advice xs y z hz) d
    _ = _ := by
      rw [sum_observed emit addr sel cmp family alu w p hp t s hs advice ha g]
      congr 1
      apply List.map_congr_left
      intro o _
      cases o <;> rfl

/-- One fixed private program realizes every processor factor in the physical public readback,
with the private signed universal count evaluated at the clock of its `n`-bit processor word. -/
theorem exists_native_completed_path_readback (d : MultiTapeTM.Universal.Desc) :
    ∃ (program : MultiTapeTM.Universal.Desc) (N₀ : ℕ),
      MultiTapeTM.Universal.Signed.valid program ∧
      ∀ (w n t : ℕ), N₀ ≤ n → n.sqrt < 2 ^ w →
        let L := processorCount w n t * (n / 8)
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
          (N : OpenBitNetwork ℤ (Fin (L + L)) V E), N.Trivalent ∧
          N.volume ≤
            2 * (L + L) + 8 * (Probe.traceCheck (Nat.clog 2 (L + L)) (Nat.clog 2 L) 1).size +
              37 ∧
          ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
            (cmp : RowAdjacency.Family) (family : PublicControl.Family)
            (alu : ExactArithmetic.Family) {r : ℕ} (p : List (Instruction .exact r)),
            (∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third) →
            ∀ (s : Registers r), (∀ i, Fits w (s.regs i)) →
            ∀ (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))),
              (∀ e ∈ advice, e.1.val < 2 ^ w) →
            (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
              ((observed emit addr sel cmp family alu w p t s advice xs y).bind
                (JobPath.accepted n.sqrt)).elim 0 (fun js =>
                  ∑ ys : BitString L, N.contraction (Fin.append (writer w n t js) ys) *
                    ((blocks (n / 8) (processorCount w n t) (List.ofFn ys)).map
                      (MultiTapeTM.Universal.Signed.universalCount ∘
                        processorWord program n)).prod))
              = ((OracleComp.interpret (spec := unifSpec) answers
                (nativeJobs w p t (.running (s.attach (Probe.adviceMemory advice))))).map (fun o =>
                  (o.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  obtain ⟨program, bound, hp, hcount⟩ := exists_processorWord_count d
  refine ⟨program, max 4096 bound, hp, fun w n t hn hw => ?_⟩
  dsimp only
  obtain ⟨V, E, _, _, _, N, htri, hvol, hnet⟩ :=
    exists_completed_path_readback w n t (le_trans (le_max_left ..) hn) hw
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, htri, hvol, ?_⟩
  intro emit addr sel cmp family alu r p hfit s hs advice hadvice
  have hchunks (ys : BitString (processorCount w n t * (n / 8))) :
      ((blocks (n / 8) (processorCount w n t) (List.ofFn ys)).map
        (MultiTapeTM.Universal.Signed.universalCount ∘ processorWord program n)).prod =
          ((blocks (n / 8) (processorCount w n t) (List.ofFn ys)).map (chunkCount n d)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro bits hbits
    have hb := length_of_mem_blocks (List.length_ofFn (f := ys)).ge hbits
    exact (hcount n (le_trans (le_max_right ..) hn) bits hb).2
  simp_rw [hchunks]
  exact hnet emit addr sel cmp family alu p hfit s hs advice hadvice d

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
