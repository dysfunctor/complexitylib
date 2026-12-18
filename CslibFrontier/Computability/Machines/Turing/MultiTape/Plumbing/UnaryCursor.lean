/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import Mathlib.Order.SuccPred.Nat

/-!
# Moving between consecutive separators on the read-only input tape

A framed unary token consists of a run of true bits terminated by false. Keep the physical
cursor on the preceding false. Both directions can now seek the next false without recording
the token length. At the physical right blank the forward scan returns to the last separator.
-/

@[expose] public section

namespace Turing.MultiTapeMachine

/-- Move the physical cursor right or left to a neighboring unary separator. A stationary
request tests whether the preceding run has odd length, emits its answer and restores the head.
A left move reflects at an odd run: this is the marker for the simulated left blank. A right
move reflects at the physical right blank. No operation uses a work tape. -/
def unaryCursor (move : SignType) : MultiTapeMachine 0 Bool (Option Bool ⊕ Unit) Empty Id :=
  ofTr (.inl none) fun state inp _ =>
    let dir : SignType := if move = 1 then 1 else -1
    match state with
    | .inl none => ⟨dir, Fin.elim0, none, some (.inl (some false))⟩
    | .inl (some odd) =>
      match inp with
      | some true => ⟨dir, Fin.elim0, none, some (.inl (some !odd))⟩
      | _ =>
        if move = 1 then ⟨if inp.isNone then -1 else 0, Fin.elim0, none, none⟩
        else if move = 0 ∨ odd then
          ⟨1, Fin.elim0, if move = 0 then some odd else none, some (.inr ())⟩
        else ⟨0, Fin.elim0, none, none⟩
    | .inr () =>
      if inp == some true then ⟨1, Fin.elim0, none, some (.inr ())⟩
      else ⟨0, Fin.elim0, none, none⟩

end Turing.MultiTapeMachine

namespace Turing.MultiTapeTM

open MultiTapeMachine (unaryCursor toTM_ofTr)

private abbrev cfg (input : List Bool) (p : Fin (input.length + 2))
    (q : Option (Option Bool ⊕ Unit)) (out : List Bool) :=
  wordsCfgAt (k := 0) input p q Fin.elim0 out

private theorem run_walk (move : SignType) (input out : List Bool) (n : ℕ)
    (pos : ℕ → Fin (input.length + 2))
    (hmove : ∀ i ≤ n, moveInputPos (pos i) (if move = 1 then 1 else -1) = pos (i + 1))
    (htrue : ∀ i < n, inputAt input (pos (i + 1)).val = some true) :
    (unaryCursor move).toTM.runFrom (cfg input (pos 0) (some (.inl none)) out) (n + 1) =
      cfg input (pos (n + 1)) (some (.inl (some (decide (n % 2 = 1))))) out := by
  induction n with
  | zero =>
    rw [runFrom_one, step_of_state rfl]
    tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, hmove 0 (by omega)]
  | succ n ih =>
    rw [runFrom_succ, ih (fun i hi => hmove i (by omega)) (fun i hi => htrue i (by omega)),
      step_of_state rfl, Cfg.inputSymbol_eq_inputAt]
    have h := htrue n (by omega)
    have hflip : (!decide (n % 2 = 1)) = decide ((n + 1) % 2 = 1) := by
      by_cases hn : n % 2 = 1 <;> simp [hn] <;> omega
    tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, h, hflip, hmove (n + 1) le_rfl]

private theorem run_restore (move : SignType) (input out : List Bool) (n : ℕ)
    (pos : ℕ → Fin (input.length + 2)) (hmove : ∀ i < n, moveInputPos (pos i) 1 = pos (i + 1))
    (htrue : ∀ i < n, inputAt input (pos i).val = some true)
    (hfalse : inputAt input (pos n).val = some false) :
    (unaryCursor move).toTM.runFrom (cfg input (pos 0) (some (.inr ())) out) (n + 1) =
      cfg input (pos n) none out := by
  have hwalk (j : ℕ) (hj : j ≤ n) :
      (unaryCursor move).toTM.runFrom (cfg input (pos 0) (some (.inr ())) out) j =
        cfg input (pos j) (some (.inr ())) out := by
    induction j with
    | zero => rfl
    | succ i ih =>
      rw [runFrom_succ, ih (by omega), step_of_state rfl, Cfg.inputSymbol_eq_inputAt]
      tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, htrue i (by omega), hmove i (by omega)]
  rw [runFrom_succ, hwalk n le_rfl, step_of_state rfl, Cfg.inputSymbol_eq_inputAt]
  tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, hfalse]

/-- Reading a framed unary token gives `true` in the interior and `false` at either
separator. Offsets past the closing separator are clamped to it. -/
theorem inputAt_unaryCursorFrame (pre post : List Bool) (n j : ℕ) :
    inputAt (pre ++ false :: (List.replicate n true ++ false :: post))
      (pre.length + min j (n + 1) + 1) = some (decide (0 < j ∧ j ≤ n)) := by
  rw [inputAt_succ, List.getElem?_append_right (by lia), Nat.add_sub_cancel_left]
  cases j with
  | zero => simp
  | succ i =>
    by_cases hi : i < n
    · simp [Nat.min_eq_left (show i + 1 ≤ n + 1 by lia), List.getElem?_append, hi]
    · rw [Nat.min_eq_right (by lia)]
      simp [show ¬i + 1 ≤ n by lia]

/-- On two separators enclosing `n` true bits, a right move goes from left to right. A left
move traverses an even run and reflects at an odd one. A stationary request inspects the
run to its left and reports its parity without moving. Restoring the head costs a second scan,
but every operation visits zero work cells. -/
theorem transformsTapesAt_unaryCursor (move : SignType) (pre post : List Bool) (n : ℕ) :
    let leftPos := pre.length + 1
    let rightPos := leftPos + n + 1
    let reflect := decide (move ≠ 1 ∧ (move = 0 ∨ n % 2 = 1))
    TransformsTapesAt (unaryCursor move).toTM
      (fun input p _ => input = pre ++ false :: (List.replicate n true ++ false :: post) ∧
        p.val = if move = 1 then leftPos else rightPos)
      (fun _ _ ws p' ws' e => p'.val = (if move = 1 ∨ reflect then rightPos else leftPos) ∧
        ws' = ws ∧ e = (if move = 0 then [decide (n % 2 = 1)] else []))
      (if reflect then 2 * n + 3 else n + 2) 0 := by
  dsimp only
  rintro input p ws out ⟨rfl, hp⟩
  let input := pre ++ false :: (List.replicate n true ++ false :: post)
  have hlen : input.length = pre.length + n + post.length + 2 := by simp [input]; omega
  let point (i : ℕ) : Fin (input.length + 2) :=
    ⟨pre.length + min i (n + 1) + 1, by have := Nat.min_le_right i (n + 1); omega⟩
  let pos (j : ℕ) := point (if move = 1 then j else n + 1 - j)
  have hpoint (i : ℕ) :
      inputAt input (point i).val = some (decide (0 < i ∧ i ≤ n)) :=
    inputAt_unaryCursorFrame pre post n i
  have hrun := run_walk move input out n pos (fun i hi => by
    apply Fin.ext
    by_cases h : move = 1
    · simp only [pos, point, h, ite_true, val_moveInputPos_pos]
      lia
    · simp only [pos, point, h, ite_false, val_moveInputPos_neg]
      lia)
    (fun i hi => by
      dsimp only [pos]
      rw [hpoint _]
      split <;> simp <;> omega)
  have hstart : pos 0 = p := by
    apply Fin.ext
    by_cases h : move = 1 <;> simp_all [pos, point]; omega
  rw [hstart] at hrun
  have hend : inputAt input (pos (n + 1)).val = some false := by
    by_cases h : move = 1 <;> simp [pos, h, hpoint]
  have hws : ws = Fin.elim0 := Subsingleton.elim ..
  subst ws
  let odd := decide (n % 2 = 1)
  by_cases hr : move ≠ 1 ∧ (move = 0 ∨ n % 2 = 1)
  · simp only [decide_eq_true hr, ↓reduceIte, or_true]
    let emitted := if move = 0 then [odd] else []
    have hturn : (unaryCursor move).toTM.step
        (cfg input (pos (n + 1)) (some (.inl (some odd))) out) =
        cfg input (point 1) (some (.inr ())) (out ++ emitted) := by
      rw [step_of_state rfl, Cfg.inputSymbol_eq_inputAt]
      have hm : moveInputPos (pos (n + 1)) 1 = point 1 := by
        apply Fin.ext; simp [pos, point, hr.1, val_moveInputPos_pos]; omega
      have ht : move = 0 ∨ odd = true := by simpa [odd] using hr.2
      by_cases hz : move = 0
      · tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, hr.1, hz, hend, emitted, hm]
      · have ho := ht.resolve_left hz
        tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, hr.1, hz, ho, hend, emitted, hm]
    have hb := run_restore move input (out ++ emitted) n (fun j => point (j + 1))
      (fun i hi => by apply Fin.ext; simp [point, val_moveInputPos_pos]; omega)
      (fun i hi => by rw [hpoint]; simp; omega)
      (by rw [hpoint]; simp)
    refine ⟨point (n + 1), Fin.elim0, emitted, ?_, ⟨?_, rfl, rfl⟩,
      by simp [MultiTapeNTM.RunPath.space]⟩
    · change (unaryCursor move).toTM.runFrom (cfg input p (some (.inl none)) out) _ = _
      rw [show 2 * n + 3 = (n + 1) + (1 + (n + 1)) by omega, runFrom_add, hrun, runFrom_add,
        runFrom_one, hturn, hb]
    · simp [point]; omega
  · simp only [decide_eq_false hr, Bool.false_eq_true, or_false, ↓reduceIte]
    have hz : move ≠ 0 := by rintro rfl; simp at hr
    refine ⟨pos (n + 1), Fin.elim0, [], ?_, ⟨?_, rfl, by simp [hz]⟩,
      by simp [MultiTapeNTM.RunPath.space]⟩
    · change (unaryCursor move).toTM.runFrom (cfg input p (some (.inl none)) out) _ = _
      rw [runFrom_succ, hrun, step_of_state rfl, Cfg.inputSymbol_eq_inputAt]
      by_cases hm : move = 1
      · tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, hm, hend, Option.isNone_some]
      · have hn : ¬n % 2 = 1 := fun h => hr ⟨hm, .inr h⟩
        tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, hm, hz, hn, hend]
    · by_cases hm : move = 1 <;> simp [pos, point, hm]; omega

/-- A right move at the final separator stays there. The machine probes the physical right blank
and returns in two steps, including when the encoded data suffix is empty. -/
theorem transformsTapesAt_unaryCursor_end (pre : List Bool) :
    TransformsTapesAt (unaryCursor 1).toTM
      (fun input p _ => input = pre ++ [false] ∧ p.val = pre.length + 1)
      (fun _ p ws p' ws' e => p' = p ∧ ws' = ws ∧ e = []) 2 0 := by
  rintro input p ws out ⟨rfl, hp⟩
  let input := pre ++ [false]
  let last : Fin (input.length + 2) := ⟨input.length + 1, by omega⟩
  have hws : ws = Fin.elim0 := Subsingleton.elim ..
  subst ws
  have hr : moveInputPos p 1 = last := by
    apply Fin.ext; simp [last, input, hp, val_moveInputPos_pos]
  have hl : moveInputPos last (-1) = p := by
    apply Fin.ext; simp [last, input, hp, val_moveInputPos_neg]
  have h₁ : (unaryCursor 1).toTM.step (cfg input p (some (.inl none)) out) =
      cfg input last (some (.inl (some false))) out := by
    rw [step_of_state rfl]
    tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, hr]
  have hblank : (cfg input last (some (.inl (some false))) out).inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (.inr rfl)
  refine ⟨p, Fin.elim0, [], ?_, ⟨rfl, rfl, rfl⟩, ?_⟩
  · change (unaryCursor 1).toTM.runFrom (cfg input p (some (.inl none)) out) 2 = _
    rw [runFrom_succ, runFrom_one, h₁, step_of_state rfl, hblank]
    tm_step [unaryCursor, toTM_ofTr, cfg, wordsCfgAt, hl, Option.isNone_none]
  · simp [MultiTapeNTM.RunPath.space]

end Turing.MultiTapeTM
