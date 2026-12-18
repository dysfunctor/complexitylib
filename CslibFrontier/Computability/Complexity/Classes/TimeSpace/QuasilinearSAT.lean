/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormula
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaEquiv
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormulaPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StepMachine
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming quasilinear-time, polylog-space Cook–Levin reduction to `ThreeSAT`

Constructs a streaming `StepMachine` reduction from any `A ∈ NTIME encBits id` to `ThreeSAT`
(`encCNF`) in quasilinear time `O((n + 2) * (log₂ (n + 2) + 1)^d)` and polylogarithmic workspace
`O((log₂ (n + 2) + 1)^d)` (`ComputableInO`, with uncharged write-only output tape), outputting
constant-width Bitonic-trace 3-CNF formulas (every clause of exact length `3`) of encoded length
`O((n + 2) * (log₂ (n + 2) + 1)^4)`.

Like `CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GenerationTime`, this is a
sequential multi-tape step after [van Melkebeek, Lemma 2.2][VanMelkebeek2007] for `k = 1`, not
the random-access / `O(log n)`-space bit-accessible reduction used in random-access time–space
tradeoffs: here the machine model is sequential `MultiTapeNTM` (`NTIME encBits id`), the reduction
is a streaming `MultiTapeTM` transducer with polylogarithmic workspace
`O((log₂ (n + 2) + 1)^d)` and uncharged write-only output tape (which does not by itself compose
to preserve subquadratic-time, sublinear-space `TISP` on sequential multi-tape machines), and the
random-access and `O(log n)`-space bit-level access versions remain open under #4225 and #2896.

This strengthens the quasilinear-workspace bound of
`Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME_id` to polylogarithmic
workspace by streaming the `LinTable` clauses directly onto the write-only output tape in four
phases:
(0) scanning `x` right to count `|x|`,
(1) rewinding the input head back to cell `1`,
(2) emitting input-independent framed clauses, and
(3) re-scanning `x` to emit input-dependent framed clauses (halting in phase `4` with `[]`).
For `MultiTapeTM` `SAT` time–space lower bounds, see
`CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability` and
`CslibFrontier.Computability.Complexity.Classes.TimeSpace.SATCrossingSequence`.

## Main results

* `Cslib.Complexity.TimeSpace.LinTable.computableInO_formula`: streaming `ComputableInO`
  implementation of `LinTable.formula` in quasilinear time `O((n + 2) * (log₂ (n + 2) + 1)^d)`
  and polylogarithmic workspace `O((log₂ (n + 2) + 1)^d)` (with uncharged write-only output tape).
* `Cslib.Complexity.exists_quasilinear_polylogSpace_reduce_ThreeSAT`: every
  `A ∈ NTIME encBits id` reduces to `ThreeSAT` (`encCNF`, with every clause of exact length `3`)
  via a streaming transducer in quasilinear time and polylogarithmic workspace with encoded
  formula length `O((n + 2) * (log₂ (n + 2) + 1)^4)`.

## References

* [D. van Melkebeek, *A Survey of Lower Bounds for Satisfiability and Related Problems*]
  [VanMelkebeek2007], Lemma 2.2.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM
open scoped _root_.Turing.StepMachine
open Cslib.Logic.PL Cslib.Complexity.TimeSpace Cslib.Complexity.TimeSpace.LinTable

/-! ### Streaming quasilinear `StepMachine` reduction to `ThreeSAT` -/

/-- State of the 4-phase streaming formula emitter. -/
private structure EmitState where
  /-- Phase index (`0`: count `|x|`, `1`: rewind, `2`: indep clauses, `3`: input clauses,
  `4`: halt). -/
  phase : ℕ
  /-- Input length `|x|` counted in phase `0`. -/
  len : ℕ
  /-- Phase-local counter (rewind offset, independent-clause index, or input position). -/
  idx : ℕ

private enc_structure encEmitState : EmitState where
  phase : encNat, len : encNat, idx : encNat

/-- Step transition of the 4-phase streaming emitter for `encCNF (tbl.formula x)`. -/
private def emitStep (tbl : LinTable) (q : EmitState) (a : Option Bool) :
    StepMachine.Action EmitState Bool :=
  if q.phase == 0 then
    if a.isSome then ⟨⟨0, q.len + 1, 0⟩, 1, []⟩
    else ⟨⟨1, q.len, q.len⟩, 0, []⟩
  else if q.phase == 1 then
    if q.idx == 0 then ⟨⟨2, q.len, 0⟩, 0, []⟩
    else ⟨⟨1, q.len, q.idx - 1⟩, -1, []⟩
  else if q.phase == 2 then
    if decide (q.idx < tbl.numIndepClauses q.len) then
      ⟨⟨2, q.len, q.idx + 1⟩, 0, frameClause (tbl.indepClauseAt q.len q.idx)⟩
    else ⟨⟨3, q.len, 0⟩, 0, []⟩
  else if q.phase == 3 then
    if a.isSome then
      let b := a.getD false
      ⟨⟨3, q.len, q.idx + 1⟩, 1,
        frameClause (tbl.inputClauseAt q.len q.idx b 0) ++
        frameClause (tbl.inputClauseAt q.len q.idx b 1)⟩
    else ⟨⟨4, q.len, q.idx⟩, 0, []⟩
  else ⟨⟨4, q.len, q.idx⟩, 0, []⟩

/-- Four-phase streaming `StepMachine` emitting `encCNF (tbl.formula x)` directly to the
write-only output tape using only `O(log n)`-bit binary counters in its state. -/
private def emitterMachine (tbl : LinTable) : StepMachine EmitState Bool Bool where
  init := ⟨0, 0, 0⟩
  halt q := decide (4 ≤ q.phase)
  step := emitStep tbl

section PolyTimeCerts

-- Keep `fun_prop` and `polytime` from unfolding primitive, structure, and clause definitions.
attribute [local irreducible] encNat encSign encEmitState StepMachine.encAction
  encIndepClauseQuery encInputClauseQuery
  LinTable.frameClause LinTable.indepClauseAt LinTable.inputClauseAt LinTable.numIndepClauses

private theorem polyTime_emitterHalt (tbl : LinTable) :
    ComputableInPolyTime (emitterMachine tbl).halt encEmitState encBool := by
  polytime [emitterMachine]

private theorem polyTime_emitterStep (tbl : LinTable) :
    ComputableInPolyTime (fun p : EmitState × Option Bool => (emitterMachine tbl).step p.1 p.2)
      (encProd encEmitState (encSilentOption encBool))
      (StepMachine.encAction encEmitState) := by
  have hNum := tbl.polyTime_numIndepClauses
  have hInd {α : Type} {e : α ↪ List Bool} {f g : α → ℕ}
      (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
      ComputableInPolyTime (fun a => frameClause (tbl.indepClauseAt (f a) (g a))) e encBits :=
    tbl.polyTime_frameIndepClause.comp (encIndepClauseQuery_mk_polyTime hf hg)
  have hInp {α : Type} {e : α ↪ List Bool} {f g : α → ℕ} {b : α → Bool} {s : α → ℕ}
      (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat)
      (hb : ComputableInPolyTime b e encBool) (hs : ComputableInPolyTime s e encNat) :
      ComputableInPolyTime (fun a => frameClause (tbl.inputClauseAt (f a) (g a) (b a) (s a)))
        e encBits :=
    tbl.polyTime_frameInputClause.comp (encInputClauseQuery_mk_polyTime hf hg hb hs)
  change ComputableInPolyTime (fun p : EmitState × Option Bool => emitStep tbl p.1 p.2) _ _
  polytime [emitStep]

end PolyTimeCerts

private theorem emitterMachine_resourceCertificate (tbl : LinTable) :
    ∃ d : ℕ, (emitterMachine tbl).ResourceCertificate encEmitState
      (fun q => ((encEmitState q).length + 1) ^ d)
      (fun q => ((encEmitState q).length + 1) ^ d) := by
  obtain ⟨d₁, h₁⟩ := (polyTime_emitterHalt tbl).exists_computableInO_pow
  obtain ⟨d₂, h₂⟩ := (polyTime_emitterStep tbl).exists_computableInO_pow
  have hle₁ (q : EmitState) : ((encEmitState q).length + 1) ^ d₁ ≤
      1 * (((encEmitState q).length + 1) ^ max d₁ d₂ + 1) :=
    (Nat.pow_le_pow_right (by omega) (le_max_left d₁ d₂)).trans (by omega)
  have hle₂ (p : EmitState × Option Bool) :
      ((encProd encEmitState (encSilentOption encBool) p).length + 1) ^ d₂ ≤
        6 ^ max d₁ d₂ * (((encEmitState p.1).length + 1) ^ max d₁ d₂ + 1) := by
    have hlen : (encProd encEmitState (encSilentOption encBool) p).length + 1 ≤
        6 * ((encEmitState p.1).length + 1) := by rcases p with ⟨_, _ | _ | _⟩ <;> enc_len
    exact ((Nat.pow_le_pow_right (by omega) (le_max_right d₁ d₂)).trans
      ((Nat.pow_le_pow_left hlen _).trans_eq (mul_pow _ _ _))).trans
        (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact ⟨max d₁ d₂, h₁.mono 1 hle₁ hle₁, h₂.mono (6 ^ max d₁ d₂) hle₂ hle₂⟩

/-! #### Exact 4-phase trace verification of `emitterMachine` -/

private theorem emitter_step_eq (tbl : LinTable) :
    (emitterMachine tbl).step = emitStep tbl := rfl

private theorem emitter_phase0 (tbl : LinTable) (x : List Bool) (j : ℕ) (hj : j ≤ x.length) :
    ((emitterMachine tbl).run x j).state = ⟨0, j, 0⟩ ∧
    ((emitterMachine tbl).run x j).pos.val = j + 1 ∧
    ((emitterMachine tbl).run x j).out = [] := by
  induction j with
  | zero => simp [StepMachine.run, StepMachine.initCfg, emitterMachine]
  | succ j ih =>
    obtain ⟨hs, hp, ho⟩ := ih (by omega)
    have hj' : j < x.length := by omega
    have hsym : inputSymbolAt x ((emitterMachine tbl).run x j).pos = some x[j] := by
      simp [inputSymbolAt, hp, List.getElem?_eq_getElem hj']
    have hnh : (emitterMachine tbl).halt ((emitterMachine tbl).run x j).state = false := by
      rw [hs]; rfl
    rw [(emitterMachine tbl).run_succ_of_not_halt hnh]
    dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
    rw [emitter_step_eq, hs, hsym, ho]
    dsimp only [emitStep]
    simp only [beq_self_eq_true, Option.isSome_some, ↓reduceIte, val_moveInputPos_pos, hp,
      List.append_nil]
    exact ⟨trivial, by omega, trivial⟩

private theorem emitter_phase0_end (tbl : LinTable) (x : List Bool) :
    ((emitterMachine tbl).run x (x.length + 1)).state = ⟨1, x.length, x.length⟩ ∧
    ((emitterMachine tbl).run x (x.length + 1)).pos.val = x.length + 1 ∧
    ((emitterMachine tbl).run x (x.length + 1)).out = [] := by
  obtain ⟨hs, hp, ho⟩ := emitter_phase0 tbl x x.length le_rfl
  have hsym : inputSymbolAt x ((emitterMachine tbl).run x x.length).pos = none := by
    simp [inputSymbolAt, hp]
  have hnh : (emitterMachine tbl).halt ((emitterMachine tbl).run x x.length).state = false := by
    rw [hs]; rfl
  rw [(emitterMachine tbl).run_succ_of_not_halt hnh]
  dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
  rw [emitter_step_eq, hs, hsym, ho]
  dsimp only [emitStep]
  simp only [beq_self_eq_true, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    moveInputPos_zero, List.append_nil]
  exact ⟨trivial, hp, trivial⟩

private theorem emitter_phase1 (tbl : LinTable) (x : List Bool) (j : ℕ) (hj : j ≤ x.length) :
    ((emitterMachine tbl).run x (x.length + 1 + j)).state = ⟨1, x.length, x.length - j⟩ ∧
    ((emitterMachine tbl).run x (x.length + 1 + j)).pos.val = x.length + 1 - j ∧
    ((emitterMachine tbl).run x (x.length + 1 + j)).out = [] := by
  induction j with
  | zero => simpa using emitter_phase0_end tbl x
  | succ j ih =>
    obtain ⟨hs, hp, ho⟩ := ih (by omega)
    have hne : (x.length - j == 0) = false := beq_eq_false_iff_ne.2 (by omega)
    have hnh : (emitterMachine tbl).halt
        ((emitterMachine tbl).run x (x.length + 1 + j)).state = false := by
      rw [hs]; rfl
    rw [show x.length + 1 + (j + 1) = (x.length + 1 + j) + 1 by omega,
      (emitterMachine tbl).run_succ_of_not_halt hnh]
    dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
    rw [emitter_step_eq, hs, ho]
    dsimp only [emitStep]
    simp only [hne, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      val_moveInputPos_neg, hp, List.append_nil]
    exact ⟨congrArg (EmitState.mk 1 x.length) (by omega), by omega, trivial⟩

private theorem emitter_phase1_end (tbl : LinTable) (x : List Bool) :
    ((emitterMachine tbl).run x (2 * x.length + 2)).state = ⟨2, x.length, 0⟩ ∧
    ((emitterMachine tbl).run x (2 * x.length + 2)).pos.val = 1 ∧
    ((emitterMachine tbl).run x (2 * x.length + 2)).out = [] := by
  obtain ⟨hs, hp, ho⟩ := emitter_phase1 tbl x x.length le_rfl
  rw [Nat.sub_self] at hs
  have hnh : (emitterMachine tbl).halt
      ((emitterMachine tbl).run x (x.length + 1 + x.length)).state = false := by
    rw [hs]; rfl
  rw [show 2 * x.length + 2 = (x.length + 1 + x.length) + 1 by omega,
    (emitterMachine tbl).run_succ_of_not_halt hnh]
  dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
  rw [emitter_step_eq, hs, ho]
  dsimp only [emitStep]
  simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    moveInputPos_zero, List.append_nil]
  exact ⟨trivial, by omega, trivial⟩

private theorem emitter_phase2 (tbl : LinTable) (x : List Bool) (j : ℕ)
    (hj : j ≤ tbl.numIndepClauses x.length) :
    ((emitterMachine tbl).run x (2 * x.length + 2 + j)).state = ⟨2, x.length, j⟩ ∧
    ((emitterMachine tbl).run x (2 * x.length + 2 + j)).pos.val = 1 ∧
    ((emitterMachine tbl).run x (2 * x.length + 2 + j)).out =
      encCNF ((List.range j).map (tbl.indepClauseAt x.length)) := by
  induction j with
  | zero => simpa [encCNF] using emitter_phase1_end tbl x
  | succ j ih =>
    obtain ⟨hs, hp, ho⟩ := ih (by omega)
    have hjlt : j < tbl.numIndepClauses x.length := by omega
    have hnh : (emitterMachine tbl).halt
        ((emitterMachine tbl).run x (2 * x.length + 2 + j)).state = false := by
      rw [hs]; rfl
    rw [show 2 * x.length + 2 + (j + 1) = (2 * x.length + 2 + j) + 1 by omega,
      (emitterMachine tbl).run_succ_of_not_halt hnh]
    dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
    rw [emitter_step_eq, hs, ho]
    dsimp only [emitStep]
    simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, decide_eq_true hjlt,
      ↓reduceIte, moveInputPos_zero]
    refine ⟨trivial, hp, ?_⟩
    rw [List.range_succ, List.map_append, List.map_singleton]
    simp only [encCNF, encList_append, encList_cons, encList_nil, List.append_nil, frameClause]

private theorem emitter_phase2_end (tbl : LinTable) (x : List Bool) :
    let r2 := 2 * x.length + 2 + tbl.numIndepClauses x.length + 1
    ((emitterMachine tbl).run x r2).state = ⟨3, x.length, 0⟩ ∧
    ((emitterMachine tbl).run x r2).pos.val = 1 ∧
    ((emitterMachine tbl).run x r2).out =
      encCNF ((List.range (tbl.numIndepClauses x.length)).map (tbl.indepClauseAt x.length)) := by
  obtain ⟨hs, hp, ho⟩ := emitter_phase2 tbl x (tbl.numIndepClauses x.length) le_rfl
  have hnh : (emitterMachine tbl).halt
      ((emitterMachine tbl).run x (2 * x.length + 2 + tbl.numIndepClauses x.length)).state =
        false := by
    rw [hs]; rfl
  dsimp only
  rw [(emitterMachine tbl).run_succ_of_not_halt hnh]
  dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
  rw [emitter_step_eq, hs, ho]
  dsimp only [emitStep]
  simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, lt_irrefl, decide_false,
    ↓reduceIte, moveInputPos_zero, List.append_nil]
  exact ⟨trivial, hp, trivial⟩

private theorem emitter_phase3 (tbl : LinTable) (x : List Bool) (j : ℕ) (hj : j ≤ x.length) :
    let r2 := 2 * x.length + 2 + tbl.numIndepClauses x.length + 1
    ((emitterMachine tbl).run x (r2 + j)).state = ⟨3, x.length, j⟩ ∧
    ((emitterMachine tbl).run x (r2 + j)).pos.val = j + 1 ∧
    ((emitterMachine tbl).run x (r2 + j)).out =
      encCNF ((List.range (tbl.numIndepClauses x.length)).map (tbl.indepClauseAt x.length) ++
        (List.range (2 * j)).map fun idx =>
          tbl.inputClauseAt x.length (idx / 2) (x.getD (idx / 2) false) (idx % 2)) := by
  intro r2
  induction j with
  | zero => simpa [r2] using emitter_phase2_end tbl x
  | succ j ih =>
    obtain ⟨hs, hp, ho⟩ := ih (by omega)
    have hj' : j < x.length := by omega
    have hsym : inputSymbolAt x ((emitterMachine tbl).run x (r2 + j)).pos = some x[j] := by
      simp [inputSymbolAt, hp, List.getElem?_eq_getElem hj']
    have hnh :
        (emitterMachine tbl).halt ((emitterMachine tbl).run x (r2 + j)).state = false := by
      rw [hs]; rfl
    rw [show r2 + (j + 1) = (r2 + j) + 1 by omega,
      (emitterMachine tbl).run_succ_of_not_halt hnh]
    dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
    rw [emitter_step_eq, hs, hsym, ho]
    dsimp only [emitStep]
    simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, Option.isSome_some,
      Option.getD_some, ↓reduceIte, val_moveInputPos_pos, hp]
    refine ⟨trivial, by omega, ?_⟩
    have hget : x.getD j false = x[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_singleton, encCNF, encList_append, encList_cons,
      encList_nil, List.append_nil, frameClause, List.append_assoc,
      show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega,
      show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, hget]

private def emitterRounds (tbl : LinTable) (x : List Bool) : ℕ :=
  3 * x.length + tbl.numIndepClauses x.length + 4

private theorem emitter_finish (tbl : LinTable) (x : List Bool) :
    ((emitterMachine tbl).run x (emitterRounds tbl x)).state = ⟨4, x.length, x.length⟩ ∧
    ((emitterMachine tbl).run x (emitterRounds tbl x)).out = encCNF (tbl.formula x) := by
  obtain ⟨hs, hp, ho⟩ := emitter_phase3 tbl x x.length le_rfl
  set r3 := 2 * x.length + 2 + tbl.numIndepClauses x.length + 1 + x.length
  have hsym : inputSymbolAt x ((emitterMachine tbl).run x r3).pos = none := by
    simp [inputSymbolAt, hp]
  have hnh : (emitterMachine tbl).halt ((emitterMachine tbl).run x r3).state = false := by
    rw [hs]; rfl
  have hr : emitterRounds tbl x = r3 + 1 := by dsimp only [emitterRounds, r3]; omega
  rw [hr, (emitterMachine tbl).run_succ_of_not_halt hnh]
  dsimp only [StepMachine.stepAt, StepMachine.Action.apply]
  rw [emitter_step_eq, hs, hsym, ho]
  dsimp only [emitStep]
  simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, Option.isSome_none, ↓reduceIte,
    List.append_nil]
  exact ⟨trivial, rfl⟩

private theorem emitter_run_state_bounds (tbl : LinTable) (x : List Bool) {i : ℕ}
    (hi : i ≤ emitterRounds tbl x) :
    let q := ((emitterMachine tbl).run x i).state
    (i < emitterRounds tbl x → q.phase < 4) ∧
    q.phase ≤ 4 ∧ q.len ≤ x.length ∧ q.idx ≤ max x.length (tbl.numIndepClauses x.length) := by
  dsimp only [emitterRounds] at hi ⊢
  by_cases h0 : i ≤ x.length
  · rw [(emitter_phase0 tbl x i h0).1]; dsimp only
    exact ⟨fun _ => by omega, by omega, h0, Nat.zero_le _⟩
  · by_cases h1 : i ≤ 2 * x.length + 1
    · have hs := (emitter_phase1 tbl x (i - (x.length + 1)) (by omega)).1
      rw [show x.length + 1 + (i - (x.length + 1)) = i by omega] at hs
      rw [hs]; dsimp only
      exact ⟨fun _ => by omega, by omega, le_rfl, (Nat.sub_le _ _).trans (le_max_left _ _)⟩
    · by_cases h2 : i ≤ 2 * x.length + 2 + tbl.numIndepClauses x.length
      · have hs := (emitter_phase2 tbl x (i - (2 * x.length + 2)) (by omega)).1
        rw [show 2 * x.length + 2 + (i - (2 * x.length + 2)) = i by omega] at hs
        rw [hs]; dsimp only
        exact ⟨fun _ => by omega, by omega, le_rfl,
          (by omega : i - (2 * x.length + 2) ≤ tbl.numIndepClauses x.length).trans
            (le_max_right _ _)⟩
      · by_cases h3 : i ≤ 3 * x.length + tbl.numIndepClauses x.length + 3
        · set r2 := 2 * x.length + 2 + tbl.numIndepClauses x.length + 1
          have hs := (emitter_phase3 tbl x (i - r2) (by dsimp only [r2]; omega)).1
          rw [show r2 + (i - r2) = i by dsimp only [r2]; omega] at hs
          rw [hs]; dsimp only
          exact ⟨fun _ => by omega, by omega, le_rfl,
            (by dsimp only [r2]; omega : i - r2 ≤ x.length).trans (le_max_left _ _)⟩
        · have heq : i = emitterRounds tbl x := by dsimp only [emitterRounds]; omega
          rw [heq, (emitter_finish tbl x).1]; dsimp only
          exact ⟨fun h => by dsimp only [emitterRounds] at h; omega, le_rfl, le_rfl,
            le_max_left _ _⟩

private theorem emitter_haltsAt (tbl : LinTable) (x : List Bool) :
    (emitterMachine tbl).HaltsAt x (emitterRounds tbl x) := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [(emitter_finish tbl x).1]; rfl
  · have hlt := (emitter_run_state_bounds tbl x hi.le).1 hi
    change ¬decide (4 ≤ ((emitterMachine tbl).run x i).state.phase) = true
    rw [decide_eq_true_eq]; omega

private theorem emitter_state_len_le (tbl : LinTable) :
    ∃ K : ℕ, ∀ (x : List Bool) (i : ℕ), i ≤ emitterRounds tbl x →
      (encEmitState ((emitterMachine tbl).run x i).state).length + 1 ≤
        K * (Nat.log2 (x.length + 2) + 1) := by
  obtain ⟨C, hC⟩ := tbl.exists_numIndepClauses_le
  refine ⟨8 * ((C + 1).size + 9) + 20, fun x i hi => ?_⟩
  let n := x.length
  set L := Nat.log2 (n + 2) + 1
  obtain ⟨-, hph, hn', hi'⟩ := emitter_run_state_bounds tbl x hi
  have h1 := length_encNat_le_of_lt_two_pow (p := 3)
    (by omega : ((emitterMachine tbl).run x i).state.phase < 2 ^ 3)
  have h2 : (encNat ((emitterMachine tbl).run x i).state.len).length ≤ L :=
    length_encNat_le_log2 (hn'.trans (by omega : n ≤ n + 2))
  have hpow : (n + 2) * L ^ 3 ≤ (n + 2 + 1) ^ 4 :=
    (Nat.mul_le_mul (Nat.le_add_right _ 1) (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.log2_le_self _) 1) 3)).trans_eq (by ring)
  have h3 : (encNat ((emitterMachine tbl).run x i).state.idx).length ≤ ((C + 1).size + 9) * L :=
    length_encNat_le_of_le_mul_pow (D := 4) (L := n + 2) (hi'.trans (max_le
      ((by nlinarith [Nat.one_le_pow 3 L (by omega : 1 ≤ L)] : n ≤ (n + 2) * L ^ 3).trans
        (hpow.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos C))))
      ((hC n).trans ((mul_assoc C _ _).symm ▸ Nat.mul_le_mul (Nat.le_succ C) hpow))))
  simp only [encEmitState_apply, encEmitStateFields, length_encProd]
  nlinarith [show 1 ≤ L by omega]

/-- Any `tbl : LinTable` has its `formula` map computable in quasilinear time and polylogarithmic
workspace (`ComputableInO`, with uncharged write-only output tape). -/
theorem TimeSpace.LinTable.computableInO_formula (tbl : LinTable) :
    ∃ d : ℕ, ComputableInO tbl.formula encBits encCNF
      (fun x => (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ d)
      (fun x => (Nat.log2 (x.length + 2) + 1) ^ d) := by
  obtain ⟨d₀, hcert⟩ := emitterMachine_resourceCertificate tbl
  obtain ⟨K, hK⟩ := emitter_state_len_le tbl
  obtain ⟨Cr, hCr⟩ := tbl.exists_numIndepClauses_le
  have hcomp := hcert.computableInO (encIn := encBits) (encOut := encCNF) tbl.formula
    (emitterRounds tbl) (emitter_haltsAt tbl) (fun x => (emitter_finish tbl x).2.symm)
    (tMax := fun x => (K * (Nat.log2 (x.length + 2) + 1)) ^ d₀)
    (sMax := fun x => (K * (Nat.log2 (x.length + 2) + 1)) ^ d₀)
    (fun x i hi => ⟨Nat.pow_le_pow_left (hK x i hi) d₀, Nat.pow_le_pow_left (hK x i hi) d₀⟩)
  refine ⟨d₀ + 3, hcomp.weaken ⟨(Cr + 4) * (2 * K ^ d₀ + 1) + 1, fun x => ?_⟩
    ⟨K ^ d₀ + 1, fun x => ?_⟩⟩
  · dsimp only
    set L := Nat.log2 (x.length + 2) + 1
    set M := (x.length + 2) * L ^ (d₀ + 3)
    set A := (Cr + 4) * (2 * K ^ d₀ + 1)
    have hr_le : emitterRounds tbl x + 1 ≤ (Cr + 4) * (x.length + 2) * L ^ 3 := by
      have hCr' : tbl.numIndepClauses x.length ≤ Cr * (x.length + 2) * L ^ 3 := hCr x.length
      dsimp only [emitterRounds]
      nlinarith [hCr', Nat.le_mul_of_pos_right (4 * (x.length + 2))
        (Nat.one_le_pow 3 L (by omega : 1 ≤ L))]
    have hts : (K * L) ^ d₀ + (K * L) ^ d₀ + 1 ≤ (2 * K ^ d₀ + 1) * L ^ d₀ := by
      rw [mul_pow]
      nlinarith [Nat.one_le_pow d₀ L (by omega : 1 ≤ L)]
    have hprod : (emitterRounds tbl x + 1) * ((K * L) ^ d₀ + (K * L) ^ d₀ + 1) ≤ A * M :=
      (Nat.mul_le_mul hr_le hts).trans_eq (by simp only [A, M, pow_add]; ring)
    have hlen : (encBits x).length ≤ M := by
      simp only [encBits_apply, M]
      nlinarith [Nat.one_le_pow (d₀ + 3) L (by omega : 1 ≤ L)]
    nlinarith
  · dsimp only
    set L := Nat.log2 (x.length + 2) + 1
    have hLmono : L ^ d₀ ≤ L ^ (d₀ + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [mul_pow]
    exact (Nat.mul_le_mul (Nat.le_succ _) hLmono).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- **Streaming quasilinear-time, polylog-space Cook–Levin reduction for `NTIME(n)`:**
every language `A ∈ NTIME encBits id` (sequential `MultiTapeNTM`) reduces to `ThreeSAT` (`encCNF`,
with every clause of exact length `3`) via a function `f : List Bool → CNF ℕ` computable in
quasilinear time `O((n + 2) * (log₂ (n + 2) + 1)^d)` and polylogarithmic workspace
`O((log₂ (n + 2) + 1)^d)` (`ComputableInO`, with uncharged write-only output tape), with
encoded formula length `|encCNF (f x)| ≤ c * (|x| + 2) * (log₂ (|x| + 2) + 1)^4`.

This is a sequential multi-tape streaming step after [van Melkebeek, Lemma 2.2][VanMelkebeek2007]
for `k = 1` (#4225, #2896): unlike random-access / `O(log n)`-space bit-accessible reductions, a
write-only streaming transducer does not compose to preserve sequential `TISP`. -/
theorem exists_quasilinear_polylogSpace_reduce_ThreeSAT {A : Set (List Bool)}
    (hA : A ∈ NTIME encBits id) :
    ∃ (f : List Bool → CNF ℕ) (c d : ℕ),
      (∀ x, x ∈ A ↔ f x ∈ ThreeSAT) ∧
      (∀ x, ∀ cl ∈ f x, cl.length = 3) ∧
      ComputableInO f encBits encCNF
        (fun x => (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ d)
        (fun x => (Nat.log2 (x.length + 2) + 1) ^ d) ∧
      (∀ x, (encCNF (f x)).length ≤
        c * (x.length + 2) * (Nat.log2 (x.length + 2) + 1) ^ 4) := by
  obtain ⟨tbl, hiff⟩ := exists_linTable_of_mem_NTIME_id hA
  obtain ⟨d, hcomp⟩ := tbl.computableInO_formula
  obtain ⟨c, hlen⟩ := tbl.exists_length_encCNF_formula_le
  exact ⟨tbl.formula, c, d, hiff,
    fun x _ hc => tbl.length_eq_three_of_mem_formula x hc, hcomp, hlen⟩

end Cslib.Complexity
