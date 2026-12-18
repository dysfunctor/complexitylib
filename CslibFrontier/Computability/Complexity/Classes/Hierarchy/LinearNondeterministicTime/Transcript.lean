/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime.FrameCheck
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime.TapeReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.OutputSummary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Hardwire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.DescriptionLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Tactic.EncLen

/-!
# Transition-index transcript verification and universal-simulator equivalence

Defines the linear-time transcript verifier `validTranscript` for binary multi-tape Turing machines
encoded as `Universal.Desc` values, and proves its exact soundness and completeness with respect to
`Universal.simulate`.

Given a machine description `d`, raw binary input `raw`, step budget `T`, and a delimited list of
transition-table indices `τ`, `validTranscript` checks:

1. Every frame in `τ` has bit-length at most `|eDesc d| + 1` (`checkMaxFrameLen`).
2. The transcript has at most `T` steps.
3. Control states, canonical first-match table lookups (`d.table.find?`), binary symbol ranges,
   tape-count arity, output summary (`[eBit true]`), and halting match (`checkCtrl`).
4. The projected read-only input-tape operations replay cleanly on `raw` (`checkInTape`).
5. Every work tape `j < d.tapes` replays cleanly from blank (`checkAllWorkTapes`).

## Main definitions

* `Cslib.Complexity.LinearNTIME.CtrlState`, `Cslib.Complexity.LinearNTIME.checkCtrl`:
  streaming control/table/output checker.
* `Cslib.Complexity.LinearNTIME.checkInTape`, `Cslib.Complexity.LinearNTIME.checkWorkTapeAt`,
  `Cslib.Complexity.LinearNTIME.WorkLoopState`, `Cslib.Complexity.LinearNTIME.checkAllWorkTapes`:
  input-tape and per-work-tape transcript checks.
* `Cslib.Complexity.LinearNTIME.validTranscript`: combined linear-time transcript verifier.

## Main results

* `Cslib.Complexity.LinearNTIME.simulate_eq_accept_of_validTranscript`: soundness — any accepted
  transcript certifies `Universal.simulate d (raw.map eBit) T = ([eBit true], true)`.
* `Cslib.Complexity.LinearNTIME.exists_validTranscript_of_simulate`: completeness — any accepting
  run of `desc eS eBit tm` within `T` steps has a valid transcript `τ : List ℕ` of length `≤ T`
  with entries `< d.table.length`.

## Implementation notes

Soundness threads a structured invariant (`SimLoopInv`) relating `CtrlState`, the universal
simulator configuration `SCfg`, the binary work-tape view, and the remaining input/work replay
checks across each step of `τ`. Completeness packages the exact correspondence between `τ[t]` and
step `t` of `tm.runFrom (tm.initCfg raw)` in `IsRunTranscript`, then discharges `checkCtrl`,
`checkInTape`, and `checkAllWorkTapes` uniformly.
-/

public section

namespace Cslib.Complexity.LinearNTIME

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.Encodings

/-! ### Binary symbol conversions and transcript checker definitions -/

/-- Test whether a universal tape symbol lies in the binary alphabet `{none, some 0, some 1}`. -/
@[expose] def isBitSym : Option ℕ → Bool
  | none => true
  | some 0 => true
  | some 1 => true
  | some _ => false

/-- Project a universal tape symbol onto `Option Bool` (`none ↦ none`, `0 ↦ false`,
`> 0 ↦ true`). -/
@[expose] def optNatToBit : Option ℕ → Option Bool
  | none => none
  | some 0 => some false
  | some _ => some true

/-- Test whether a universal work-tape action writes only binary symbols (or does not write). -/
@[expose] def isBitTapeAct (a : Option (Option ℕ) × SignType) : Bool :=
  match a.1 with
  | none => true
  | some o => isBitSym o

/-- Project a universal optional write symbol onto `Option (Option Bool)`. -/
@[expose] def optOptNatToBit (w : Option (Option ℕ)) : Option (Option Bool) :=
  w.map optNatToBit

private lemma optNatToBit_map_eBit {o : Option ℕ} (h : isBitSym o = true) :
    (optNatToBit o).map eBit = o := by
  rcases o with _ | (_ | (_ | n))
  · rfl
  · rfl
  · rfl
  · simp [isBitSym] at h

private lemma isBitSym_map_eBit (b : Option Bool) : isBitSym (b.map eBit) = true := by
  rcases b with _ | (_ | _) <;> rfl

private lemma optNatToBit_map_eBit_left (b : Option Bool) : optNatToBit (b.map eBit) = b := by
  rcases b with _ | (_ | _) <;> rfl

/-- Control/table/output state threaded through `ComputableInOWithOutput.streamFold_pair_final`. -/
structure CtrlState where
  /-- Encoded Turing-machine description. -/
  desc : Desc
  /-- Current control state (`none` once halted). -/
  state : Option ℕ
  /-- Compact summary of output bits emitted so far. -/
  track : OutputSummary
  /-- Running conjunction of per-step consistency checks. -/
  ok : Bool

/-- Check that `entry` equals the first transition-table entry matching `entry.1`. -/
@[expose] def ctrlMatchFirst (d : Desc) (entry : Key × Act) : Bool :=
  match d.table.find? (fun e => decide (e.1 = entry.1)) with
  | none => false
  | some e => decide (e.1 = entry.1 ∧ e.2.inputTape = entry.2.inputTape ∧
      e.2.workTapes = entry.2.workTapes ∧ e.2.output = entry.2.output ∧ e.2.state = entry.2.state)

/-- Local control, table-lookup, arity, and binary-symbol validity check for a single step. -/
@[expose] def ctrlOkStep (s : CtrlState) (entry : Key × Act) : Bool :=
  decide (s.state = some entry.1.state) &&
  ctrlMatchFirst s.desc entry &&
  decide (entry.1.work.length = s.desc.tapes) &&
  decide (entry.2.workTapes.length = s.desc.tapes) &&
  isBitSym entry.1.input &&
  entry.1.work.all isBitSym &&
  entry.2.workTapes.all isBitTapeAct &&
  isBitSym entry.2.output

/-- Advance `CtrlState` by one transcript frame `p.2` indexing `p.1.desc.table`. -/
@[expose] def ctrlStep (p : CtrlState × List Bool) : CtrlState :=
  let s := p.1
  let d := s.desc
  let idx := ofBits p.2
  if !s.ok then s
  else if !(idx < d.table.length) then { s with ok := false }
  else
    let entry := d.table.getD idx default
    if ctrlOkStep s entry then
      { s with state := entry.2.state, track := s.track.append (optNatToBit entry.2.output) }
    else
      { s with ok := false }

/-- Fold `ctrlStep` over `τ` and verify acceptance (all steps ok, halted, output `[true]`). -/
@[expose] def checkCtrl (d : Desc) (τ : List (List Bool)) : Bool :=
  let fin := τ.foldl (fun s f => ctrlStep (s, f)) ⟨d, some d.q₀, .empty, true⟩
  fin.ok && fin.state.isNone && decide (fin.track = .accept)

/-- Extract the input-tape operation indexed by frame `f` in `d.table`. -/
@[expose] def inOpOfFrame (d : Desc) (f : List Bool) : InOp :=
  let entry := d.table.getD (ofBits f) default
  ⟨optNatToBit entry.1.input, entry.2.inputTape⟩

/-- Extract work-tape `j`'s operation indexed by frame `f` in `d.table`. -/
@[expose] def workOpOfFrame (d : Desc) (j : ℕ) (f : List Bool) : WorkOp :=
  let entry := d.table.getD (ofBits f) default
  let ta := entry.2.workTapes.getD j (none, 0)
  ⟨optNatToBit (entry.1.work.getD j none), optOptNatToBit ta.1, ta.2⟩

/-- Verify input-tape consistency of transcript `τ` on raw input `raw`. -/
@[expose] def checkInTape (d : Desc) (raw : List Bool) (τ : List (List Bool)) : Bool :=
  simInTape raw (τ.map (inOpOfFrame d)) 1

/-- Verify work-tape `j` consistency of transcript `τ` starting from an all-blank tape. -/
@[expose] def checkWorkTapeAt (d : Desc) (j : ℕ) (τ : List (List Bool)) : Bool :=
  simWorkTape (τ.map (workOpOfFrame d j)) (fun _ => none) 0

/-- Loop state `(desc, trace, tapeIdx, ok)` for sweeping all work tapes in `checkAllWorkTapes`. -/
structure WorkLoopState where
  /-- Encoded Turing-machine description. -/
  desc : Desc
  /-- Decoded list of transcript step frames. -/
  trace : List (List Bool)
  /-- Next work-tape index to check. -/
  tapeIdx : ℕ
  /-- Running conjunction of work-tape verification checks so far. -/
  ok : Bool

instance : Inhabited WorkLoopState := ⟨⟨default, [], 0, false⟩⟩

/-- One iteration of the work-tape sweep, checking tape `s.tapeIdx` and incrementing it. -/
@[expose] def workLoopStep (s : WorkLoopState) : WorkLoopState :=
  ⟨s.desc, s.trace, s.tapeIdx + 1, if s.ok then checkWorkTapeAt s.desc s.tapeIdx s.trace else false⟩

/-- Verify all `d.tapes` work tapes sequentially by iterating `workLoopStep`. -/
@[expose] def checkAllWorkTapes (d : Desc) (τ : List (List Bool)) : Bool :=
  (workLoopStep^[d.tapes] ⟨d, τ, 0, true⟩).ok

/-- Closed form for `m` iterations of `workLoopStep` from tape index `0`. -/
lemma workLoopStep_iterate (d : Desc) (τ : List (List Bool)) (m : ℕ) :
    workLoopStep^[m] ⟨d, τ, 0, true⟩ =
      ⟨d, τ, m, (List.range m).all fun j => checkWorkTapeAt d j τ⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, workLoopStep, List.range_succ, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true]
    cases (List.range m).all fun j => checkWorkTapeAt d j τ <;> simp

private lemma checkAllWorkTapes_eq_true_iff (d : Desc) (τ : List (List Bool)) :
    checkAllWorkTapes d τ = true ↔ ∀ j < d.tapes, checkWorkTapeAt d j τ = true := by
  rw [checkAllWorkTapes, workLoopStep_iterate]
  simp only [List.all_eq_true, List.mem_range]

/-- Full linear-time transcript verifier: checks frame-length cap, transcript length `≤ T`,
control/table/output consistency, input-tape replay, and all `d.tapes` work-tape replays. -/
@[expose] def validTranscript (d : Desc) (raw : List Bool) (T : ℕ) (rawτ : List Bool) : Bool :=
  let τ := frames rawτ
  if !checkMaxFrameLen ((eDesc d).length + 1) (encList encBits τ) then false
  else if !(τ.length ≤ T) then false
  else if !checkCtrl d τ then false
  else if !checkInTape d raw τ then false
  else checkAllWorkTapes d τ

/-! ### Soundness: `validTranscript` implies `Universal.simulate` accepts -/

private lemma ctrlStep_foldl_ok_false (zs : List (List Bool)) (s : CtrlState) (hs : s.ok = false) :
    (zs.foldl (fun s f => ctrlStep (s, f)) s).ok = false := by
  induction zs generalizing s with
  | nil => exact hs
  | cons g zs ih =>
    simp only [List.foldl_cons]
    exact ih _ (by simp [ctrlStep, hs])

/-- Properties guaranteed whenever `ctrlStep (st, f)` preserves `ok = true`. -/
private structure CtrlStepOk (d : Desc) (st : CtrlState) (f : List Bool) : Prop where
  idx_lt : ofBits f < d.table.length
  state_eq : st.state = some (d.table.getD (ofBits f) default).1.state
  find_eq : d.table.find? (fun e => decide (e.1 = (d.table.getD (ofBits f) default).1)) =
    some (d.table.getD (ofBits f) default)
  keyWork_len : (d.table.getD (ofBits f) default).1.work.length = d.tapes
  actWork_len : (d.table.getD (ofBits f) default).2.workTapes.length = d.tapes
  input_bit : isBitSym (d.table.getD (ofBits f) default).1.input = true
  keyWork_bit : ∀ s ∈ (d.table.getD (ofBits f) default).1.work, isBitSym s = true
  actWork_bit : ∀ a ∈ (d.table.getD (ofBits f) default).2.workTapes, isBitTapeAct a = true
  output_bit : isBitSym (d.table.getD (ofBits f) default).2.output = true
  step_eq : ctrlStep (st, f) =
    { st with
      state := (d.table.getD (ofBits f) default).2.state
      track := st.track.append (optNatToBit (d.table.getD (ofBits f) default).2.output) }

private lemma ctrlStep_ok_spec {st : CtrlState} {f : List Bool} {d : Desc}
    (hdesc : st.desc = d) (hok : st.ok = true) (hok1 : (ctrlStep (st, f)).ok = true) :
    CtrlStepOk d st f := by
  set entry := d.table.getD (ofBits f) default
  -- Extract bounds and `ctrlOkStep = true` from the branches of `ctrlStep`.
  have hidx_lt : ofBits f < d.table.length := by
    by_contra hlt
    simp only [ctrlStep, hdesc, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hlt, decide_false, Bool.not_false] at hok1
  have hcond : ctrlOkStep st entry = true := by
    simp only [ctrlStep, hdesc, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hidx_lt, decide_true] at hok1
    by_contra hc
    have hcf : ctrlOkStep st (d.table.getD (ofBits f) default) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hok1
  have hcs : ctrlStep (st, f) =
      { st with
        state := entry.2.state, track := st.track.append (optNatToBit entry.2.output) } := by
    simp only [ctrlStep, hdesc, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hidx_lt, decide_true]
    have hct : ctrlOkStep st (d.table.getD (ofBits f) default) = true := hcond
    simp only [hct, ↓reduceIte]
    rfl
  -- Unpack the boolean conjunctions in `ctrlOkStep` and reconstruct `d.table.find?`.
  simp only [ctrlOkStep, hdesc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨hs_eq, hmf⟩, hkw⟩, haw⟩, hki⟩, hkwb⟩, hawb⟩, hao⟩ := hcond
  have hfind : d.table.find? (fun e => decide (e.1 = entry.1)) = some entry := by
    simp only [ctrlMatchFirst] at hmf
    cases hf : d.table.find? (fun e => decide (e.1 = entry.1)) with
    | none =>
      rw [hf] at hmf
      exact Bool.noConfusion hmf
    | some e =>
      rw [hf] at hmf
      simp only [decide_eq_true_eq] at hmf
      obtain ⟨he1, he2, he3, he4, he5⟩ := hmf
      have he2_eq : e.2 = entry.2 := by
        cases h_e2 : e.2
        cases h_a2 : entry.2
        rw [h_e2, h_a2] at he2 he3 he4 he5
        dsimp only at he2 he3 he4 he5
        rw [he2, he3, he4, he5]
      exact congrArg some (Prod.ext he1 he2_eq)
  exact ⟨hidx_lt, hs_eq, hfind, hkw, haw, hki, hkwb, hawb, hao, hcs⟩

/-- Update the binary view of all `d.tapes` work tapes after applying action `act` to `sc`. -/
private def nextWorkTapes {d : Desc} (sc : SCfg) (act : Act)
    (workTapes : Fin d.tapes → ℤ → Option Bool) : Fin d.tapes → ℤ → Option Bool :=
  fun i => applyWorkWrite (workTapes i) (sc.workTapes.getD i.val .blank).head
    (optOptNatToBit (act.workTapes.getD i.val (none, 0)).1)

private lemma simulate_step_workTapes {d : Desc} {raw : List Bool} {sc : SCfg} {act : Act}
    {workTapes : Fin d.tapes → ℤ → Option Bool}
    (hwt_len : sc.workTapes.length = d.tapes) (haw_len : act.workTapes.length = d.tapes)
    (haw_bit : ∀ a ∈ act.workTapes, isBitTapeAct a = true)
    (hcells : ∀ (j : Fin d.tapes) (z : ℤ),
      (sc.workTapes.getD j.val .blank).cellAt z = (workTapes j z).map eBit) (j : Fin d.tapes) :
    (∀ z : ℤ, ((act.apply (raw.map eBit) sc).workTapes.getD j.val .blank).cellAt z =
      (nextWorkTapes sc act workTapes j z).map eBit) ∧
    ((act.apply (raw.map eBit) sc).workTapes.getD j.val .blank).head =
      (sc.workTapes.getD j.val .blank).head + ((act.workTapes.getD j.val (none, 0)).2 : ℤ) := by
  have happly_getD : (act.apply (raw.map eBit) sc).workTapes.getD j.val .blank =
      (sc.workTapes.getD j.val .blank).apply (act.workTapes.getD j.val (none, 0)) :=
    getD_applyTapes sc.workTapes act.workTapes (by omega)
  refine ⟨fun z => ?_, ?_⟩
  · simp only [happly_getD, Tape.apply, Tape.cellAt_move, nextWorkTapes]
    have hab : isBitTapeAct (act.workTapes.getD j.val (none, 0)) = true := by
      rw [← List.getElem_eq_getD (h := by omega) (none, 0)]
      exact haw_bit _ (List.getElem_mem (by omega))
    cases hw : (act.workTapes.getD j.val (none, 0)).1 with
    | none =>
      simp only [Option.elim_none, optOptNatToBit, Option.map_none, applyWorkWrite]
      exact hcells j z
    | some sym =>
      have hsb : isBitSym sym = true := by
        simp only [isBitTapeAct, hw] at hab
        exact hab
      by_cases hz : z = (sc.workTapes.getD j.val .blank).head
      · subst hz
        simp only [Option.elim_some, optOptNatToBit, Option.map_some, applyWorkWrite,
          Tape.cellAt_write, ↓reduceIte, Function.update_self, optNatToBit_map_eBit hsb]
      · simp only [Option.elim_some, optOptNatToBit, Option.map_some, applyWorkWrite,
          Tape.cellAt_write, hz, ↓reduceIte, Function.update_of_ne hz, hcells j z]
  · simp only [happly_getD, Tape.apply, Tape.head_move]
    cases (act.workTapes.getD j.val (none, 0)).1 <;> simp [Tape.write]

/-- Soundness induction invariant coupling `CtrlState`, `SCfg`, binary work tapes, and remaining
input/work replay checks. -/
private structure SimLoopInv (d : Desc) (raw : List Bool) (ys : List (List Bool))
    (st : CtrlState) (sc : SCfg) (out : List Bool)
    (workTapes : Fin d.tapes → ℤ → Option Bool) : Prop where
  desc_eq : st.desc = d
  ok_eq : st.ok = true
  state_eq : sc.state = st.state
  out_eq : OutputSummary.ofList out = st.track
  workTapes_len : sc.workTapes.length = d.tapes
  cells_eq : ∀ (j : Fin d.tapes) (z : ℤ),
    (sc.workTapes.getD j.val .blank).cellAt z = (workTapes j z).map eBit
  in_ok : simInTape raw (ys.map (inOpOfFrame d)) sc.inputPos = true
  work_ok : ∀ j : Fin d.tapes, simWorkTape (ys.map (workOpOfFrame d j.val))
    (workTapes j) (sc.workTapes.getD j.val .blank).head = true

private lemma simulate_step_of_validTranscript_step {d : Desc} {raw f : List Bool}
    {ys : List (List Bool)} {st : CtrlState} {sc : SCfg} {out : List Bool}
    {workTapes : Fin d.tapes → ℤ → Option Bool}
    (hinv : SimLoopInv d raw (f :: ys) st sc out workTapes)
    (hok1 : (ctrlStep (st, f)).ok = true) :
    stepOut d (raw.map eBit) (sc, out.map eBit) =
      ((d.table.getD (ofBits f) default).2.apply (raw.map eBit) sc,
        (out ++ (optNatToBit (d.table.getD (ofBits f) default).2.output).toList).map eBit) ∧
    SimLoopInv d raw ys (ctrlStep (st, f))
      ((d.table.getD (ofBits f) default).2.apply (raw.map eBit) sc)
      (out ++ (optNatToBit (d.table.getD (ofBits f) default).2.output).toList)
      (nextWorkTapes sc (d.table.getD (ofBits f) default).2 workTapes) := by
  set entry := d.table.getD (ofBits f) default
  set act := entry.2
  set sc' := act.apply (raw.map eBit) sc
  set out' := out ++ (optNatToBit act.output).toList
  set workTapes' := nextWorkTapes sc act workTapes
  -- Phase 1: unpack the control check and match the current input symbol.
  have hcs := ctrlStep_ok_spec hinv.desc_eq hinv.ok_eq hok1
  have hin_s := hinv.in_ok
  simp only [List.map_cons, simInTape, inOpOfFrame] at hin_s
  have hin_match : (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?) =
      optNatToBit entry.1.input := by
    by_contra hne
    change (if (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?) =
      optNatToBit entry.1.input then _ else false) = true at hin_s
    simp only [hne, ↓reduceIte] at hin_s
    exact Bool.noConfusion hin_s
  change (if (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?) =
    optNatToBit entry.1.input then _ else false) = true at hin_s
  simp only [hin_match, ↓reduceIte] at hin_s
  have hin_sym_eq : inputSymbol (raw.map eBit) sc.inputPos = entry.1.input := by
    have h1 : inputSymbol (raw.map eBit) sc.inputPos =
        (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?).map eBit := by
      unfold inputSymbol
      split_ifs with hp0
      · rfl
      · rw [List.head?_drop, List.getElem?_map]
    rw [h1, hin_match, optNatToBit_map_eBit hcs.input_bit]
  -- Phase 2: match every work-tape head symbol and establish `Universal.step`.
  have hwork_step (j : Fin d.tapes) :
      workTapes j (sc.workTapes.getD j.val .blank).head =
        optNatToBit (entry.1.work.getD j.val none) ∧
      simWorkTape (ys.map (workOpOfFrame d j.val)) (workTapes' j)
        ((sc.workTapes.getD j.val .blank).head + ((act.workTapes.getD j.val (none, 0)).2 : ℤ)) =
        true := by
    have hwj := hinv.work_ok j
    simp only [List.map_cons, simWorkTape, workOpOfFrame] at hwj
    split_ifs at hwj with hm
    · exact ⟨hm, hwj⟩
  have hreads_eq : sc.workTapes.map Tape.read = entry.1.work := by
    have hwt_len := hinv.workTapes_len
    refine List.ext_getElem
      (by simp only [List.length_map, hwt_len, entry, hcs.keyWork_len]) fun j h₁ h₂ => ?_
    have hj : j < d.tapes := by
      simp only [List.length_map, hwt_len] at h₁
      exact h₁
    have hget : sc.workTapes[j]'(by omega) = sc.workTapes.getD j .blank :=
      List.getElem_eq_getD (h := by omega) Tape.blank
    simp only [List.getElem_map, hget, Tape.read_eq, hinv.cells_eq ⟨j, hj⟩, (hwork_step ⟨j, hj⟩).1]
    rw [← List.getElem_eq_getD (h := h₂) none,
      optNatToBit_map_eBit (hcs.keyWork_bit _ (List.getElem_mem h₂))]
  have hstep_sc : Universal.step d (raw.map eBit) sc = (sc', act.output) := by
    simp only [Universal.step, hinv.state_eq, hcs.state_eq, SCfg.key, hin_sym_eq, hreads_eq,
      entry, hcs.find_eq, sc', act]
  -- Phase 3: verify updated input position, work tapes, and output stream.
  have hpos_next : sc'.inputPos = nextInPos raw sc.inputPos act.inputTape := by
    simp only [sc', Act.apply, moveInput, nextInPos]
    cases act.inputTape with
    | zero | neg => rfl
    | pos =>
      have his : (inputSymbol (raw.map eBit) sc.inputPos).isSome =
          (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?).isSome := by
        rw [hin_sym_eq, ← optNatToBit_map_eBit hcs.input_bit, Option.isSome_map, hin_match]
      rw [his]
  have hwt (j : Fin d.tapes) :=
    simulate_step_workTapes (raw := raw) hinv.workTapes_len hcs.actWork_len hcs.actWork_bit
      hinv.cells_eq j
  have hout_map : out.map eBit ++ act.output.toList = out'.map eBit := by
    simp only [out', List.map_append]
    congr 1
    have h1 := optNatToBit_map_eBit hcs.output_bit
    cases h2 : optNatToBit act.output with
    | none =>
      rw [h2] at h1
      rw [← h1]
      rfl
    | some b =>
      rw [h2] at h1
      rw [← h1]
      rfl
  refine ⟨by simp only [stepOut, hstep_sc, hout_map],
    ⟨?_, hok1, ?_, ?_, ?_, fun j => (hwt j).1, ?_, fun j => ?_⟩⟩
  · rw [hcs.step_eq]
    exact hinv.desc_eq
  · rw [hcs.step_eq]
    rfl
  · rw [hcs.step_eq, ← hinv.out_eq]
    exact OutputSummary.ofList_append out _
  · simp only [sc', Act.apply, length_applyTapes_eq, hinv.workTapes_len]
  · rw [hpos_next]
    exact hin_s
  · rw [(hwt j).2]
    exact (hwork_step j).2

/-- Soundness of `validTranscript`: any accepted transcript certifies that `Universal.simulate`
reaches `([eBit true], true)` within `T` steps. -/
lemma simulate_eq_accept_of_validTranscript {d : Desc} {raw rawτ : List Bool} {T : ℕ}
    (hv : validTranscript d raw T rawτ = true) :
    simulate d (raw.map eBit) T = ([eBit true], true) := by
  unfold validTranscript at hv
  dsimp only at hv
  set τ := frames rawτ
  have ⟨hlen, hctrl, hin, hwork⟩ : τ.length ≤ T ∧ checkCtrl d τ = true ∧
      checkInTape d raw τ = true ∧ ∀ j < d.tapes, checkWorkTapeAt d j τ = true := by
    split_ifs at hv with h1 h2 h3 h4
    refine ⟨of_decide_eq_true (by simpa using h2), by simpa using h3, by simpa using h4,
      (checkAllWorkTapes_eq_true_iff d τ).mp hv⟩
  -- Induct over the suffix `ys` of `τ`, preserving `SimLoopInv` at every step.
  have hloop : ∀ (ys : List (List Bool)) (st : CtrlState) (sc : SCfg) (out : List Bool)
      (workTapes : Fin d.tapes → ℤ → Option Bool),
      SimLoopInv d raw ys st sc out workTapes →
      (ys.foldl (fun s f => ctrlStep (s, f)) st).ok = true →
      ((stepOut d (raw.map eBit))^[ys.length] (sc, out.map eBit)).1.state =
        (ys.foldl (fun s f => ctrlStep (s, f)) st).state ∧
      ∃ out' : List Bool,
        ((stepOut d (raw.map eBit))^[ys.length] (sc, out.map eBit)).2 = out'.map eBit ∧
        OutputSummary.ofList out' = (ys.foldl (fun s f => ctrlStep (s, f)) st).track := by
    intro ys
    induction ys with
    | nil =>
      intro st sc out _ hinv _
      exact ⟨hinv.state_eq, out, rfl, hinv.out_eq⟩
    | cons f ys ih =>
      intro st sc out workTapes hinv hfold
      have hok1 : (ctrlStep (st, f)).ok = true := by
        by_contra hc
        rw [List.foldl_cons, ctrlStep_foldl_ok_false ys _ (Bool.eq_false_iff.mpr hc)] at hfold
        exact Bool.noConfusion hfold
      obtain ⟨hso, hinv'⟩ := simulate_step_of_validTranscript_step hinv hok1
      simp only [List.length_cons, Function.iterate_succ_apply, List.foldl_cons, hso]
      exact ih _ _ _ _ hinv' (by simpa only [List.foldl_cons] using hfold)
  -- Apply the loop invariant to the full transcript `τ` and extend from `τ.length` to `T`.
  simp only [checkCtrl, Bool.and_eq_true, decide_eq_true_eq] at hctrl
  obtain ⟨⟨hok_fin, hnone_fin⟩, hacc_fin⟩ := hctrl
  have hinit_getD (j : Fin d.tapes) : (init d).workTapes.getD j.val .blank = ⟨0, [], []⟩ := by
    simp only [init]
    rw [← List.getElem_eq_getD (h := by simp [j.isLt]) Tape.blank, List.getElem_replicate]
  have hinv₀ : SimLoopInv d raw τ ⟨d, some d.q₀, .empty, true⟩ (init d) [] (fun _ _ => none) := by
    refine ⟨rfl, rfl, rfl, rfl, by simp [init], fun j z => ?_, hin, fun j => ?_⟩
    · rw [hinit_getD j]
      simp only [Tape.cellAt]
      split_ifs <;> rfl
    · rw [hinit_getD j]
      exact hwork j.val j.isLt
  obtain ⟨hstate_m, out', hout'_eq, htr_eq⟩ := hloop τ _ _ _ _ hinv₀ hok_fin
  have hout'_true : out' = [true] :=
    OutputSummary.ofList_eq_accept_iff.mp (htr_eq.trans hacc_fin)
  have hst_none : ((stepOut d (raw.map eBit))^[τ.length] (init d, [])).1.state = none :=
    hstate_m.trans (Option.isNone_iff_eq_none.mp hnone_fin)
  unfold simulate
  rw [Redirect.iterate_stepOut_of_state_eq_none hst_none hlen]
  simp only [List.map_nil] at hout'_eq
  simp only [hout'_eq, hout'_true, hst_none, Option.isNone_none, List.map_cons, List.map_nil]

/-! ### Completeness: accepting `Universal.simulate` runs yield valid transcripts -/

section Completeness

variable {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State)

/-- Structural invariants satisfied by every transition-table entry of `desc eS eBit tm`. -/
private structure DescTableEntryOk (d : Desc) (e : Key × Act) : Prop where
  keyWork_len : e.1.work.length = d.tapes
  actWork_len : e.2.workTapes.length = d.tapes
  input_bit : isBitSym e.1.input = true
  keyWork_bit : ∀ s ∈ e.1.work, isBitSym s = true
  actWork_bit : ∀ a ∈ e.2.workTapes, isBitTapeAct a = true
  output_bit : isBitSym e.2.output = true
  find_eq : d.table.find? (fun x => decide (x.1 = e.1)) = some e

private lemma desc_table_props {e : Key × Act} (he : e ∈ (desc eS eBit tm).table) :
    DescTableEntryOk (desc eS eBit tm) e := by
  simp only [desc, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at he
  obtain ⟨⟨q, inp, wrk⟩, rfl⟩ := he
  refine ⟨by simp [desc, key], by simp [desc, Act.ofAction], isBitSym_map_eBit inp,
    fun s hs => ?_, fun a ha => ?_, isBitSym_map_eBit _, find?_desc eS eBit tm q inp wrk⟩
  · simp only [key, List.mem_ofFn, Function.comp_apply] at hs
    obtain ⟨j, rfl⟩ := hs
    exact isBitSym_map_eBit _
  · simp only [Act.ofAction, Action.map, List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    cases (tm.tr q inp wrk).workTapes j |>.1 with
    | none => rfl
    | some o => exact isBitSym_map_eBit o

/-- `τ` is a length-`m` transcript whose `t`-th frame indexes the exact transition executed by `tm`
at step `t` on input `raw`. -/
private structure IsRunTranscript (raw : List Bool) (m : ℕ) (τ : List (List Bool)) : Prop where
  length_eq : τ.length = m
  entry_at : ∀ (t : ℕ) (ht : t < m),
    ∃ q : State, (tm.runFrom (tm.initCfg raw) t).state = some q ∧
      (desc eS eBit tm).table.getD (ofBits (τ[t]'(by omega))) default =
        (key (eS q) ((tm.runFrom (tm.initCfg raw) t).inputSymbol.map eBit)
          (Option.map eBit ∘ (tm.runFrom (tm.initCfg raw) t).workTapeSymbols),
         Act.ofAction ((tm.tr q (tm.runFrom (tm.initCfg raw) t).inputSymbol
          (tm.runFrom (tm.initCfg raw) t).workTapeSymbols).map eS eBit)) ∧
      ofBits (τ[t]'(by omega)) < (desc eS eBit tm).table.length

private lemma ctrlStep_prefix_of_runFrom {raw : List Bool} {m : ℕ} {τ : List (List Bool)}
    (hτ : IsRunTranscript eS tm raw m τ) :
    ∀ t ≤ m,
      (τ.take t).foldl (fun s f => ctrlStep (s, f))
          ⟨desc eS eBit tm, some (desc eS eBit tm).q₀, .empty, true⟩ =
        ⟨desc eS eBit tm, (tm.runFrom (tm.initCfg raw) t).state.map eS,
          OutputSummary.ofList (tm.runFrom (tm.initCfg raw) t).output, true⟩ := by
  intro t
  induction t with
  | zero =>
    intro _
    rfl
  | succ t iht =>
    intro htm
    have hlt_len : t < τ.length := by
      have := hτ.length_eq
      omega
    rw [List.take_succ_eq_append_getElem hlt_len, List.foldl_append, List.foldl_cons,
      List.foldl_nil, iht (by omega)]
    obtain ⟨q, hq, hent, hidx_lt⟩ := hτ.entry_at t (by omega)
    set entry := (desc eS eBit tm).table.getD (ofBits (τ[t]'hlt_len)) default
    have hmem : entry ∈ (desc eS eBit tm).table := by
      have hentry_eq : entry = (desc eS eBit tm).table[ofBits (τ[t]'hlt_len)]'hidx_lt :=
        (List.getElem_eq_getD (h := hidx_lt) default).symm
      rw [hentry_eq]
      exact List.getElem_mem hidx_lt
    have hprops := desc_table_props eS tm hmem
    have hnext_cfg : tm.runFrom (tm.initCfg raw) (t + 1) =
        (tm.tr q (tm.runFrom (tm.initCfg raw) t).inputSymbol
          (tm.runFrom (tm.initCfg raw) t).workTapeSymbols).apply
          (tm.runFrom (tm.initCfg raw) t) := by
      rw [runFrom_succ, step_of_state hq]
    have hst_m : (tm.runFrom (tm.initCfg raw) t).state.map eS = some entry.1.state := by
      rw [hq, hent]
      rfl
    have hcond : ctrlOkStep ⟨desc eS eBit tm, (tm.runFrom (tm.initCfg raw) t).state.map eS,
        OutputSummary.ofList (tm.runFrom (tm.initCfg raw) t).output, true⟩ entry = true := by
      simp only [ctrlOkStep, ctrlMatchFirst, hst_m, hprops.find_eq, hprops.keyWork_len,
        hprops.actWork_len, hprops.input_bit, List.all_eq_true.mpr hprops.keyWork_bit,
        List.all_eq_true.mpr hprops.actWork_bit, hprops.output_bit,
        Bool.and_true, decide_true, and_self]
    simp only [ctrlStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx_lt, decide_true]
    change (if ctrlOkStep _ entry then _ else _) = _
    simp only [hcond, ↓reduceIte]
    have hst_next : entry.2.state = (tm.runFrom (tm.initCfg raw) (t + 1)).state.map eS := by
      rw [hent, hnext_cfg]
      rfl
    have hout_next : (OutputSummary.ofList (tm.runFrom (tm.initCfg raw) t).output).append
        (optNatToBit entry.2.output) =
        OutputSummary.ofList (tm.runFrom (tm.initCfg raw) (t + 1)).output := by
      rw [hent, hnext_cfg]
      change (OutputSummary.ofList _).append
        (optNatToBit ((tm.tr q _ _).output.map eBit)) = OutputSummary.ofList (_ ++ _)
      rw [optNatToBit_map_eBit_left, ← OutputSummary.ofList_append]
    rw [hst_next, hout_next]

private lemma simInTape_of_runFrom {raw : List Bool} {m : ℕ} {τ : List (List Bool)}
    (hτ : IsRunTranscript eS tm raw m τ) :
    ∀ r ≤ m, simInTape raw ((τ.drop (m - r)).map (inOpOfFrame (desc eS eBit tm)))
      (tm.runFrom (tm.initCfg raw) (m - r)).inputPos.val = true := by
  intro r
  induction r with
  | zero =>
    intro _
    have hlen := hτ.length_eq
    rw [Nat.sub_zero, List.drop_of_length_le (by omega)]
    rfl
  | succ r ihr =>
    intro hr
    have hlen := hτ.length_eq
    have ht_lt : m - (r + 1) < τ.length := by omega
    have hstep_idx : m - (r + 1) + 1 = m - r := by omega
    rw [List.drop_eq_getElem_cons ht_lt, List.map_cons, simInTape, inOpOfFrame]
    set cfg := tm.runFrom (tm.initCfg raw) (m - (r + 1))
    obtain ⟨q, hq, hent, _⟩ := hτ.entry_at (m - (r + 1)) (by omega)
    rw [hent]
    have hsym_eq : (if cfg.inputPos.val = 0 then none else raw[cfg.inputPos.val - 1]?) =
        cfg.inputSymbol := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
    rw [hsym_eq]
    change (if cfg.inputSymbol = optNatToBit (cfg.inputSymbol.map eBit) then _ else false) = true
    rw [optNatToBit_map_eBit_left]
    simp only [↓reduceIte, Act.ofAction, Action.map]
    -- Match `nextInPos` against `moveInputPosNat` for all three head directions.
    have hnext_pos : nextInPos raw cfg.inputPos.val
        (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape =
        (tm.runFrom (tm.initCfg raw) (m - r)).inputPos.val := by
      have hstep : tm.runFrom (tm.initCfg raw) (m - r) =
          (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
        rw [← hstep_idx, runFrom_succ, step_of_state hq]
      rw [hstep, Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat]
      have hlt_p : cfg.inputPos.val < raw.length + 2 := cfg.inputPos.isLt
      cases (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape with
      | zero =>
        have hzero : (SignType.zero : ℤ) = 0 := rfl
        simp only [nextInPos, moveInputPosNat, hzero]
        omega
      | neg =>
        have hneg : (SignType.neg : ℤ) = -1 := rfl
        simp only [nextInPos, moveInputPosNat, hneg]
        omega
      | pos =>
        have hpos1 : (SignType.pos : ℤ) = 1 := rfl
        by_cases h0 : cfg.inputPos.val = 0
        · simp only [nextInPos, moveInputPosNat, hpos1, h0, true_or, ↓reduceIte]
          omega
        · by_cases hlt' : cfg.inputPos.val ≤ raw.length
          · have hsome : (raw[cfg.inputPos.val - 1]?).isSome = true := by
              rw [Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff]
              omega
            simp only [nextInPos, moveInputPosNat, hpos1, h0, hsome, or_true, ↓reduceIte]
            omega
          · have hnone : (raw[cfg.inputPos.val - 1]?).isSome = false := by
              rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, List.getElem?_eq_none_iff]
              omega
            simp only [nextInPos, moveInputPosNat, hpos1, h0, hnone,
              Bool.false_eq_true, or_self, ↓reduceIte]
            omega
    rw [hnext_pos, hstep_idx]
    exact ihr (by omega)

private lemma simWorkTape_of_runFrom {raw : List Bool} {m : ℕ} {τ : List (List Bool)}
    (hτ : IsRunTranscript eS tm raw m τ) (jFin : Fin k) :
    ∀ r ≤ m, simWorkTape ((τ.drop (m - r)).map (workOpOfFrame (desc eS eBit tm) jFin.val))
      ((tm.runFrom (tm.initCfg raw) (m - r)).workTapes jFin)
      ((tm.runFrom (tm.initCfg raw) (m - r)).workTapePos jFin) = true := by
  intro r
  induction r with
  | zero =>
    intro _
    have hlen := hτ.length_eq
    rw [Nat.sub_zero, List.drop_of_length_le (by omega)]
    rfl
  | succ r ihr =>
    intro hr
    have hlen := hτ.length_eq
    have ht_lt : m - (r + 1) < τ.length := by omega
    have hstep_idx : m - (r + 1) + 1 = m - r := by omega
    rw [List.drop_eq_getElem_cons ht_lt, List.map_cons, simWorkTape, workOpOfFrame]
    set cfg := tm.runFrom (tm.initCfg raw) (m - (r + 1))
    obtain ⟨q, hq, hent, _⟩ := hτ.entry_at (m - (r + 1)) (by omega)
    change (desc eS eBit tm).table.getD (ofBits (τ[m - (r + 1)]'ht_lt)) default =
      (key (eS q) (cfg.inputSymbol.map eBit) (Option.map eBit ∘ cfg.workTapeSymbols),
       Act.ofAction ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).map eS eBit)) at hent
    rw [hent]
    -- Project the `jFin`-th work-tape read, write, and head move from the transition entry.
    have hgetK : (key (eS q) (cfg.inputSymbol.map eBit)
        (Option.map eBit ∘ cfg.workTapeSymbols)).work.getD jFin.val none =
        (cfg.workTapeSymbols jFin).map eBit := by
      simp only [key]
      rw [← List.getElem_eq_getD (h := by simp [jFin.isLt]) none, List.getElem_ofFn]
      rfl
    have hgetA : (Act.ofAction ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).map
          eS eBit)).workTapes.getD jFin.val (none, 0) =
        (((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes jFin).1.map (Option.map eBit),
         ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes jFin).2) := by
      simp only [Act.ofAction, Action.map]
      rw [← List.getElem_eq_getD (h := by simp [jFin.isLt]) (none, 0), List.getElem_ofFn]
    simp only [hgetK, hgetA, optNatToBit_map_eBit_left]
    change (if cfg.workTapes jFin (cfg.workTapePos jFin) = cfg.workTapeSymbols jFin
      then _ else false) = true
    simp only [Cfg.workTapeSymbols, ↓reduceIte]
    have hstep : tm.runFrom (tm.initCfg raw) (m - r) =
        (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
      rw [← hstep_idx, runFrom_succ, step_of_state hq]
    have hrec := ihr (by omega)
    rw [hstep_idx]
    rw [hstep, Action.apply_workTapes, Action.apply_workTapePos] at hrec
    cases hw : ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes jFin).1 with
    | none => simpa only [hw, optOptNatToBit, Option.map_none, applyWorkWrite] using hrec
    | some sym =>
      simpa only [hw, optOptNatToBit, Option.map_some, optNatToBit_map_eBit_left,
        applyWorkWrite] using hrec

private lemma exists_desc_step_idx {raw : List Bool} {t : ℕ}
    (hst_some : ((stepOut (desc eS eBit tm) (raw.map eBit))^[t]
      (init (desc eS eBit tm), [])).1.state.isSome = true) :
    ∃ idx : ℕ, ∃ hlt : idx < (desc eS eBit tm).table.length,
      ∃ q : State, (tm.runFrom (tm.initCfg raw) t).state = some q ∧
        (desc eS eBit tm).table[idx]'hlt =
          (key (eS q) ((tm.runFrom (tm.initCfg raw) t).inputSymbol.map eBit)
            (Option.map eBit ∘ (tm.runFrom (tm.initCfg raw) t).workTapeSymbols),
           Act.ofAction ((tm.tr q (tm.runFrom (tm.initCfg raw) t).inputSymbol
            (tm.runFrom (tm.initCfg raw) t).workTapeSymbols).map eS eBit)) := by
  have hcfg := (toCfg_iterate eS eBit tm raw t).1
  have hst_eq := congrArg Cfg.state hcfg
  simp only [Cfg.map_state, SCfg.toCfg] at hst_eq
  rw [← hst_eq, Option.isSome_map] at hst_some
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hst_some
  have hmem : (key (eS q) ((tm.runFrom (tm.initCfg raw) t).inputSymbol.map eBit)
      (Option.map eBit ∘ (tm.runFrom (tm.initCfg raw) t).workTapeSymbols),
      Act.ofAction ((tm.tr q (tm.runFrom (tm.initCfg raw) t).inputSymbol
        (tm.runFrom (tm.initCfg raw) t).workTapeSymbols).map eS eBit)) ∈
      (desc eS eBit tm).table :=
    List.mem_map.mpr ⟨(q, (tm.runFrom (tm.initCfg raw) t).inputSymbol,
      (tm.runFrom (tm.initCfg raw) t).workTapeSymbols), Finset.mem_toList.mpr (Finset.mem_univ _),
      rfl⟩
  obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨idx, hlt, q, hq, heq⟩

private lemma checkMaxFrameLen_encList_nat (d : Desc) {τ : List ℕ}
    (hτ_lt : ∀ idx ∈ τ, idx < d.table.length) :
    checkMaxFrameLen ((eDesc d).length + 1) (encList encBits (τ.map encNat)) = true := by
  rw [checkMaxFrameLen_encList_iff]
  intro w hw
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hw
  have hsz : (encNat idx).length ≤ d.table.length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hτ_lt idx hidx).le
  have htbl : d.table.length ≤ (eDesc d).length := by
    have h1 := length_le_length_encList (encProd eKey eAct) d.table
    enc_len [eDesc_apply]
  simpa only [encBits_apply] using hsz.trans (htbl.trans (Nat.le_succ _))

/-- Completeness of `validTranscript` for `d = desc eS eBit tm`: whenever
`simulate d (raw.map eBit) T = ([eBit true], true)`, there exists a short transcript `τ : List ℕ`
(`τ.length ≤ T`, every entry `< d.table.length`) accepted by
`validTranscript d raw T (encList encNat τ)`. -/
lemma exists_validTranscript_of_simulate {raw : List Bool} {T : ℕ}
    (hsim : simulate (desc eS eBit tm) (raw.map eBit) T = ([eBit true], true)) :
    ∃ τ : List ℕ, τ.length ≤ T ∧ (∀ idx ∈ τ, idx < (desc eS eBit tm).table.length) ∧
      validTranscript (desc eS eBit tm) raw T (encList encNat τ) = true := by
  -- Phase 1: locate the exact first halting step `m ≤ T`.
  have hhalted_T : ((stepOut (desc eS eBit tm) (raw.map eBit))^[T]
      (init (desc eS eBit tm), [])).1.state = none :=
    Option.isNone_iff_eq_none.mp (congrArg Prod.snd hsim)
  have hex_halt : ∃ m, ((stepOut (desc eS eBit tm) (raw.map eBit))^[m]
      (init (desc eS eBit tm), [])).1.state = none := ⟨T, hhalted_T⟩
  classical
  let m := Nat.find hex_halt
  have hm_le : m ≤ T := Nat.find_min' hex_halt hhalted_T
  have hm_halt : ((stepOut (desc eS eBit tm) (raw.map eBit))^[m]
      (init (desc eS eBit tm), [])).1.state = none := Nat.find_spec hex_halt
  have hout_m : ((stepOut (desc eS eBit tm) (raw.map eBit))^[m]
      (init (desc eS eBit tm), [])).2 = [eBit true] := by
    have h1 := Redirect.iterate_stepOut_of_state_eq_none hm_halt hm_le
    unfold simulate at hsim
    rw [h1] at hsim
    exact congrArg Prod.fst hsim
  -- Phase 2: build the transition-index transcript `τ` of length `m` and package `IsRunTranscript`.
  have hstep_idx (t : ℕ) (ht : t < m) :=
    exists_desc_step_idx eS tm (raw := raw)
      (Option.isSome_iff_ne_none.mpr (Nat.find_min hex_halt ht))
  let τ : List ℕ := List.ofFn fun i : Fin m => (hstep_idx i.val i.isLt).choose
  have hτ_len : τ.length = m := List.length_ofFn
  have hτ_lt : ∀ idx ∈ τ, idx < (desc eS eBit tm).table.length := by
    intro idx hidx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hidx
    exact (hstep_idx i.val i.isLt).choose_spec.choose
  refine ⟨τ, by omega, hτ_lt, ?_⟩
  rw [validTranscript]
  have hframes : frames (encList encNat τ) = τ.map encNat := frames_encList encNat τ
  have hmax := checkMaxFrameLen_encList_nat (desc eS eBit tm) hτ_lt
  have hτ_map_len : (τ.map encNat).length = m := by simp [hτ_len]
  simp only [hframes, hmax, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hτ_map_len, hm_le,
    decide_true]
  have hrunτ : IsRunTranscript eS tm raw m (τ.map encNat) := by
    refine ⟨hτ_map_len, fun t ht => ?_⟩
    obtain ⟨hlt, q, hq, heq⟩ := (hstep_idx t ht).choose_spec
    have hbit : ofBits ((τ.map encNat)[t]'(by omega)) = (hstep_idx t ht).choose := by
      simp only [List.getElem_map, τ, List.getElem_ofFn]
      exact Decoder.nat.decode_enc _
    exact ⟨q, hq, by rw [hbit, ← List.getElem_eq_getD (h := hlt) default, heq], hbit.symm ▸ hlt⟩
  -- Phase 3: discharge `checkCtrl`, `checkInTape`, and `checkAllWorkTapes`.
  have hctrl_ok : checkCtrl (desc eS eBit tm) (τ.map encNat) = true := by
    unfold checkCtrl
    have hfin := ctrlStep_prefix_of_runFrom eS tm hrunτ m le_rfl
    rw [← hτ_map_len, List.take_length] at hfin
    rw [hfin]
    have hcfg_m := (toCfg_iterate eS eBit tm raw m).1
    have hst_m : (tm.runFrom (tm.initCfg raw) m).state = none := by
      have h := congrArg Cfg.state hcfg_m
      simp only [Cfg.map_state, SCfg.toCfg, hm_halt] at h
      exact Option.map_eq_none_iff.mp h
    have hout_tm : (tm.runFrom (tm.initCfg raw) m).output = [true] := by
      have h := congrArg Cfg.output hcfg_m
      simp only [Cfg.map_output, SCfg.toCfg, hout_m] at h
      exact List.map_injective_iff.mpr eBit.injective (by simpa using h)
    simp only [hτ_map_len, hst_m, hout_tm, OutputSummary.ofList, Option.map_none,
      Option.isNone_none, Bool.true_and, decide_true, List.cons_ne_nil, ↓reduceIte]
  have hin_ok : checkInTape (desc eS eBit tm) raw (τ.map encNat) = true := by
    unfold checkInTape
    have h := simInTape_of_runFrom eS tm hrunτ m le_rfl
    simpa only [Nat.sub_self, List.drop_zero, runFrom, Function.iterate_zero_apply,
      MultiTapeNTM.initCfg, Cfg.init, Fin.val_one] using h
  have hwork_ok : checkAllWorkTapes (desc eS eBit tm) (τ.map encNat) = true := by
    rw [checkAllWorkTapes_eq_true_iff]
    intro j hj
    unfold checkWorkTapeAt
    have h := simWorkTape_of_runFrom eS tm hrunτ ⟨j, hj⟩ m le_rfl
    simpa only [Nat.sub_self, List.drop_zero, runFrom, Function.iterate_zero_apply,
      MultiTapeNTM.initCfg, Cfg.init] using h
  simp only [hctrl_ok, hin_ok, hwork_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

end Completeness

end Cslib.Complexity.LinearNTIME
