/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.PushdownPassCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Tactic.Space

/-!
# Deterministic pushdown query machine compiler

Compiles an abstract deterministic pushdown query machine (`DetPushdownQueryMachine`) over stack
alphabet `Option Bool` (`none` = frame delimiter, `some b` = data bit) into a native deterministic
`Turing.AuxPDA` (`Turing.AuxPDA.IsDeterministic`) preserving work-tape space up to a constant
factor.

## Main definitions

* `Cslib.Complexity.DetPdaOp`, `Cslib.Complexity.detPdaApply`: stack operations (`halt`, `stay`,
  `pop`, `pushDelim`, `pushFalse`, `pushTrue`) and their action on `List (Option Bool)`.
* `Cslib.Complexity.DetPushdownQueryMachine`: deterministic pushdown query machine over an
  abstract state space `σ` and stack alphabet `Option Bool`, with `halted`, `step`, `run`,
  `Reachable`, and `ValidStep`.

## Main results

* `Cslib.Complexity.exists_detAuxPDA_decidesInSpace`: any `DetPushdownQueryMachine` whose query,
  transition, stack-operation, and acceptance maps are computable in linear space of the encoded
  state, whose reachable states have length `O(S a)`, and whose runs halt cleanly without popping
  an empty stack compiles to a deterministic native `Turing.AuxPDA` deciding the same language in
  work space `O(S a)`.

## Implementation notes

* The compiler lowers the abstract machine through `PushdownPassCompiler` into an initializer `I`,
  a top-of-stack-indexed pass family `P top`, and a finalizer `F`, then wraps them in a native
  deterministic `AuxPDA` (`detPdaMachine`) that reads a 0-to-3-bit flag word on control tape `C`
  to perform the encoded stack operation deterministically.
* Step-level validity (non-halting and non-empty stack before `.pop`) is bundled in the
  `Prop`-valued structure `DetPushdownQueryMachine.ValidStep`.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput _root_.Turing.QueryMachine.Simulation

/-! ### 1. Abstract deterministic pushdown query machines -/

/-- Stack operations for a deterministic pushdown query machine over stack alphabet `Option Bool`
(`none` = frame delimiter, `some b` = bit `b`). -/
inductive DetPdaOp where
  | halt
  | stay
  | pop
  | pushDelim
  | pushFalse
  | pushTrue
  deriving DecidableEq

instance : Fintype DetPdaOp where
  elems := {.halt, .stay, .pop, .pushDelim, .pushFalse, .pushTrue}
  complete x := by cases x <;> simp

/-- Action of a `DetPdaOp` on a pushdown stack over `Option Bool`. -/
@[expose] def detPdaApply : DetPdaOp → List (Option Bool) → List (Option Bool)
  | .halt, st => st
  | .stay, st => st
  | .pop, st => st.tail
  | .pushDelim, st => none :: st
  | .pushFalse, st => some false :: st
  | .pushTrue, st => some true :: st

private def detFlagWord : DetPdaOp → List Bool
  | .halt => []
  | .stay => [false, false]
  | .pop => [false, true]
  | .pushDelim => [true, false]
  | .pushFalse => [true, true, false]
  | .pushTrue => [true, true, true]

private theorem detFlagWord_length_le (op : DetPdaOp) : (detFlagWord op).length ≤ 3 := by
  cases op <;> decide

/-- A deterministic pushdown query machine over abstract state `σ` and stack alphabet
`Option Bool`. -/
structure DetPushdownQueryMachine (σ : Type) where
  /-- Default initial state (may be overridden per input by a `start` map). -/
  init : σ
  /-- Input index queried from the current abstract state. -/
  query : σ → ℕ
  /-- Deterministic state transition given current state, queried input bit, and stack top. -/
  next : σ × Option Bool × Option (Option Bool) → σ
  /-- Stack operation (or `.halt`) encoded by the new state. -/
  pdaOp : σ → DetPdaOp
  /-- Acceptance decision read off a halted state. -/
  accept : σ → Bool

namespace DetPushdownQueryMachine

variable {σ : Type}

/-- Whether state `s` is halted (`M.pdaOp s = .halt`). -/
@[expose] def halted (M : DetPushdownQueryMachine σ) (s : σ) : Bool :=
  decide (M.pdaOp s = DetPdaOp.halt)

private def toQM (M : DetPushdownQueryMachine σ) (top : Option (Option Bool)) :
    QueryMachine σ where
  init := M.init
  query := M.query
  next p := M.next (p.1, p.2, top)
  emit _ := []
  halted := M.halted
  finish s := [M.accept s]

/-- One deterministic step of `M` on `input` from abstract state `s` and stack `st`. -/
@[expose] def step (M : DetPushdownQueryMachine σ) (input : List Bool) (s : σ)
    (st : List (Option Bool)) : σ × List (Option Bool) :=
  if M.halted s then (s, st)
  else
    let s' := M.next (s, input[M.query s]?, st.head?)
    (s', detPdaApply (M.pdaOp s') st)

/-- Iterate `M.step` for `n` steps starting from `(s, st)`. -/
@[expose] def run (M : DetPushdownQueryMachine σ) (input : List Bool) :
    ℕ → σ → List (Option Bool) → σ × List (Option Bool)
  | 0, s, st => (s, st)
  | n + 1, s, st =>
    let r := M.step input s st
    M.run input n r.1 r.2

/-- Running `m + n` steps equals running `m` steps followed by `n` steps. -/
theorem run_add (M : DetPushdownQueryMachine σ) (input : List Bool)
    (m n : ℕ) (s : σ) (st : List (Option Bool)) :
    M.run input (m + n) s st = M.run input n (M.run input m s st).1 (M.run input m s st).2 := by
  induction m generalizing s st with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add, run, run, ih]

/-- `(s, st)` is reachable from `(start, [])` on `input` in finitely many steps. -/
@[expose] def Reachable (M : DetPushdownQueryMachine σ) (input : List Bool)
    (start : σ) (s : σ) (st : List (Option Bool)) : Prop :=
  ∃ n, M.run input n start [] = (s, st)

/-- A configuration `(s, st)` takes a valid live step when `s` is not halted and any `.pop`
operation requested by the next state sees a non-empty stack. -/
structure ValidStep (M : DetPushdownQueryMachine σ) (input : List Bool)
    (s : σ) (st : List (Option Bool)) : Prop where
  /-- The current state is not halted. -/
  not_halted : M.halted s = false
  /-- If the transition requests `.pop`, the stack is non-empty. -/
  pop_nonempty : M.pdaOp (M.next (s, input[M.query s]?, st.head?)) = .pop → st ≠ []

private theorem reachable_init (M : DetPushdownQueryMachine σ) (input : List Bool) (start : σ) :
    M.Reachable input start start [] :=
  ⟨0, rfl⟩

private theorem reachable_step (M : DetPushdownQueryMachine σ) {input : List Bool}
    {start s : σ} {st : List (Option Bool)} (hr : M.Reachable input start s st) :
    M.Reachable input start (M.step input s st).1 (M.step input s st).2 := by
  obtain ⟨n, hn⟩ := hr
  refine ⟨n + 1, ?_⟩
  rw [M.run_add, hn]
  rfl

end DetPushdownQueryMachine

/-! ### 2. Native deterministic `AuxPDA` flag-dispatch machine -/

private inductive DetPdaState (SI : Type) (SP : Option (Option Bool) → Type) (SF : Type) where
  | init (q : SI)
  | dispatch
  | pass (top : Option (Option Bool)) (q : SP top)
  | check0
  | check1 (b0 : Bool)
  | check2
  | back1
  | back1Fail
  | finish (q : SF)

private instance {SI SF : Type} {SP : Option (Option Bool) → Type}
    [Finite SI] [∀ t, Finite (SP t)] [Finite SF] :
    Finite (DetPdaState SI SP SF) :=
  Finite.of_injective
    (fun q : DetPdaState SI SP SF => match q with
      | .init q => (Sum.inl q :
          SI ⊕ (Unit ⊕ ((Σ t : Option (Option Bool), SP t) ⊕
            (Unit ⊕ (Bool ⊕ (Unit ⊕ (Unit ⊕ (Unit ⊕ SF))))))))
      | .dispatch => .inr (.inl ())
      | .pass t q => .inr (.inr (.inl ⟨t, q⟩))
      | .check0 => .inr (.inr (.inr (.inl ())))
      | .check1 b0 => .inr (.inr (.inr (.inr (.inl b0))))
      | .check2 => .inr (.inr (.inr (.inr (.inr (.inl ())))))
      | .back1 => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
      | .back1Fail => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
      | .finish q => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr q))))))))
    (by
      intro q q' h
      cases q <;> cases q' <;> simp_all)

section NativeDetPda

variable {k : ℕ} {SI SF : Type} {SP : Option (Option Bool) → Type}
  (I : MultiTapeTM k Bool SI)
  (P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t))
  (F : MultiTapeTM k Bool SF) (C : Fin k)

private def detPdaRelabel {S S' : Type} (φ : Option S → Option S') (a : Turing.Action k Bool S) :
    AuxPDA.Action k Bool (Option Bool) S' :=
  ⟨⟨a.inputTape, a.workTapes, a.output, φ a.state⟩, .stay⟩

private def detPdaMove (move : SignType) (q : Option (DetPdaState SI SP SF))
    (sop : AuxPDA.StackOp (Option Bool)) :
    AuxPDA.Action k Bool (Option Bool) (DetPdaState SI SP SF) :=
  ⟨⟨0, Function.update (fun _ => (none, 0)) C (none, move), none, q⟩, sop⟩

private def detInitMap : Option SI → Option (DetPdaState SI SP SF) :=
  fun q => some (q.elim .check0 .init)

private def detPassMap (t : Option (Option Bool)) : Option (SP t) → Option (DetPdaState SI SP SF) :=
  fun q => some (q.elim .check0 (.pass t))

private def detFinishMap : Option SF → Option (DetPdaState SI SP SF) :=
  Option.map .finish

/-- Deterministic native `AuxPDA` executing `I`, then deterministic stack-aware passes `P top`
with 3-cell flag dispatch on tape `C`, and deterministic finalizer `F`. -/
private def detPdaMachine : AuxPDA k Bool (Option Bool) (DetPdaState SI SP SF) where
  q₀ := .init I.q₀
  Tr q inp work top act :=
    match q with
    | .init qI => act = detPdaRelabel detInitMap (I.tr qI inp work)
    | .dispatch => act = ⟨⟨0, fun _ => (none, 0), none, some (.pass top (P top).q₀)⟩, .stay⟩
    | .pass t qP => act = detPdaRelabel (detPassMap t) ((P t).tr qP inp work)
    | .check0 =>
      match work C with
      | none => act = ⟨⟨0, fun _ => (none, 0), none, some (.finish F.q₀)⟩, .stay⟩
      | some b0 => act = detPdaMove C .pos (some (.check1 b0)) .stay
    | .check1 false =>
      match work C with
      | some false => act = detPdaMove C .neg (some .dispatch) .stay
      | some true =>
        if top.isSome then act = detPdaMove C .neg (some .dispatch) .pop
        else act = detPdaMove C .neg (some (.finish F.q₀)) .stay
      | none => act = detPdaMove C .neg (some (.finish F.q₀)) .stay
    | .check1 true =>
      match work C with
      | some false => act = detPdaMove C .neg (some .dispatch) (.push none)
      | some true => act = detPdaMove C .pos (some .check2) .stay
      | none => act = detPdaMove C .neg (some (.finish F.q₀)) .stay
    | .check2 =>
      match work C with
      | some b2 => act = detPdaMove C .neg (some .back1) (.push (some b2))
      | none => act = detPdaMove C .neg (some .back1Fail) .stay
    | .back1 => act = detPdaMove C .neg (some .dispatch) .stay
    | .back1Fail => act = detPdaMove C .neg (some (.finish F.q₀)) .stay
    | .finish qF => act = detPdaRelabel detFinishMap (F.tr qF inp work)

private theorem detPdaMachine_isDeterministic : (detPdaMachine I P F C).IsDeterministic := by
  intro q inp work top act₁ act₂ h₁ h₂
  cases q with
  | init _ | dispatch | pass _ _ | back1 | back1Fail | finish _ => exact h₁.trans h₂.symm
  | check0 | check2 =>
    cases hw : work C <;> simp only [detPdaMachine, hw] at h₁ h₂ <;> exact h₁.trans h₂.symm
  | check1 b0 =>
    cases b0 <;> rcases hw : work C with _ | b1
    · simp only [detPdaMachine, hw] at h₁ h₂
      exact h₁.trans h₂.symm
    · cases b1 <;> simp only [detPdaMachine, hw] at h₁ h₂
      · exact h₁.trans h₂.symm
      · split_ifs at h₁ h₂ <;> exact h₁.trans h₂.symm
    · simp only [detPdaMachine, hw] at h₁ h₂
      exact h₁.trans h₂.symm
    · cases b1 <;> simp only [detPdaMachine, hw] at h₁ h₂ <;> exact h₁.trans h₂.symm

private theorem detPda_lift_routine {S : Type} {input : List Bool} {st : List (Option Bool)}
    {D : MultiTapeTM k Bool S} (φ : Option S → Option (DetPdaState SI SP SF))
    (hstep : ∀ c : Turing.Cfg k Bool S input, ¬c.Halted →
      (detPdaMachine I P F C).Step ⟨c.mapState φ, st⟩ ⟨(D.step c).mapState φ, st⟩)
    (q : RelSeries (D.runningStepRel input)) :
    ∃ p : (detPdaMachine I P F C).RunPath input,
      p.head = ⟨q.head.mapState φ, st⟩ ∧ p.last = ⟨q.last.mapState φ, st⟩ ∧
      ∀ c ∈ p, ∃ c₀ ∈ q, c.tapes.workTapePos = c₀.workTapePos := by
  refine ⟨⟨q.length, fun i => ⟨(q i).mapState φ, st⟩, fun i => ?_⟩, rfl, rfl, fun c hc => ?_⟩
  · have hs := q.step i
    have hnext : q i.succ = D.step (q i.castSucc) := (MultiTapeTM.step_iff.mp hs.2).symm
    rw [hnext]
    exact hstep _ hs.1
  · rcases hc with ⟨i, hi⟩
    refine ⟨q i, ⟨i, rfl⟩, ?_⟩
    rw [← hi]
    rfl

private theorem detPdaStep_init {input : List Bool} (c : Turing.Cfg k Bool SI input)
    (h : ¬c.Halted) (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step ⟨c.mapState detInitMap, st⟩
      ⟨(I.step c).mapState detInitMap, st⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  simp only [AuxPDA.Step, detPdaMachine, Turing.Cfg.mapState, hq, detInitMap, Option.elim_some,
    AuxPDA.Action.apply?_eq_some_iff]
  refine ⟨detPdaRelabel detInitMap (I.tr q c.inputSymbol c.workTapeSymbols), rfl, st, rfl, ?_⟩
  congr 1
  rw [MultiTapeTM.step_of_state hq]
  rfl

private theorem detPdaStep_pass {input : List Bool} (t : Option (Option Bool))
    (c : Turing.Cfg k Bool (SP t) input) (h : ¬c.Halted) (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step ⟨c.mapState (detPassMap t), st⟩
      ⟨((P t).step c).mapState (detPassMap t), st⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  simp only [AuxPDA.Step, detPdaMachine, Turing.Cfg.mapState, hq, detPassMap, Option.elim_some,
    AuxPDA.Action.apply?_eq_some_iff]
  refine ⟨detPdaRelabel (detPassMap t) ((P t).tr q c.inputSymbol c.workTapeSymbols),
    rfl, st, rfl, ?_⟩
  congr 1
  rw [MultiTapeTM.step_of_state hq]
  rfl

private theorem detPdaStep_finish {input : List Bool} (c : Turing.Cfg k Bool SF input)
    (h : ¬c.Halted) (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step ⟨c.mapState detFinishMap, st⟩
      ⟨(F.step c).mapState detFinishMap, st⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp h
  simp only [AuxPDA.Step, detPdaMachine, Turing.Cfg.mapState, hq, detFinishMap, Option.map_some,
    AuxPDA.Action.apply?_eq_some_iff]
  refine ⟨detPdaRelabel detFinishMap (F.tr q c.inputSymbol c.workTapeSymbols), rfl, st, rfl, ?_⟩
  congr 1
  rw [MultiTapeTM.step_of_state hq]
  rfl

private theorem detPdaStep_dispatch {input : List Bool} (ws : Fin k → List Bool) (out : List Bool)
    (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step ⟨wordsCfg input (some .dispatch) ws out, st⟩
      ⟨wordsCfg input (some (.pass st.head? (P st.head?).q₀)) ws out, st⟩ := by
  simp only [AuxPDA.Step, detPdaMachine, AuxPDA.Cfg.topSym, wordsCfg,
    AuxPDA.Action.apply?_eq_some_iff]
  refine ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext ?_ rfl⟩
  tm_step []

private def detPdaCfgAt {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) (pos : ℤ) :
    Turing.Cfg k Bool (DetPdaState SI SP SF) input :=
  { wordsCfg input (some q) ws out with workTapePos := Function.update (fun _ => 0) C pos }

private theorem detPdaCfgAt_state {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) (pos : ℤ) :
    (detPdaCfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q pos).state =
      some q := rfl

private theorem detPdaCfgAt_zero {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) :
    detPdaCfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q 0 =
      wordsCfg input (some q) ws out := by
  refine Turing.Cfg.ext rfl rfl rfl (funext fun j => ?_) rfl
  simp only [detPdaCfgAt, wordsCfg]
  by_cases hj : j = C <;> simp [hj]

private theorem detPdaMove_apply_cfgAt {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q q' : DetPdaState SI SP SF) (pos : ℤ) (mv : SignType)
    (sop : AuxPDA.StackOp (Option Bool)) :
    (detPdaMove (SI := SI) (SP := SP) (SF := SF) C mv (some q') sop).tape.apply
        (detPdaCfgAt (input := input) C ws out q pos) =
      detPdaCfgAt (input := input) C ws out q' (pos + mv) := by
  refine Turing.Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_)
    (by simp [Turing.Action.apply, detPdaMove, detPdaCfgAt, wordsCfg])
  · simp only [Turing.Action.apply, detPdaMove, detPdaCfgAt, wordsCfg]
    by_cases hj : j = C <;> simp [hj]
  · simp only [Turing.Action.apply, detPdaMove, detPdaCfgAt, wordsCfg]
    by_cases hj : j = C <;> simp [hj]

private theorem detPdaCfgAt_workTapePos_mem {input : List Bool} (C : Fin k)
    (ws : Fin k → List Bool) (out : List Bool) (q : DetPdaState SI SP SF) {pos : ℤ}
    (hp : pos.natAbs ≤ 2) (i : Fin k) :
    (detPdaCfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q pos).workTapePos i ∈
      window 2 := by
  simp only [detPdaCfgAt, mem_window]
  by_cases hi : i = C <;> simp [hi, hp]

private theorem detPdaRun_check_twoStep {input : List Bool} (ws : Fin k → List Bool)
    (out : List Bool) (st st' : List (Option Bool)) (b0 : Bool)
    (hs1 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out .check0 0, st⟩
      ⟨detPdaCfgAt (input := input) C ws out (.check1 b0) 1, st⟩)
    (hs2 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out (.check1 b0) 1, st⟩
      ⟨detPdaCfgAt (input := input) C ws out .dispatch 0, st'⟩) :
    ∃ p : (detPdaMachine I P F C).RunPath input,
      p.head = ⟨wordsCfg input (some .check0) ws out, st⟩ ∧
      p.last = ⟨wordsCfg input (some .dispatch) ws out, st'⟩ ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window 2 := by
  refine ⟨⟨2, ![⟨detPdaCfgAt (input := input) C ws out .check0 0, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out (.check1 b0) 1, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out .dispatch 0, st'⟩],
    fun i => by
      fin_cases i
      · exact hs1
      · exact hs2⟩,
    by simp [RelSeries.head, detPdaCfgAt_zero],
    by simp [RelSeries.last, Fin.last, detPdaCfgAt_zero], fun c ⟨i, hi⟩ j => ?_⟩
  rw [← hi]
  fin_cases i <;> exact detPdaCfgAt_workTapePos_mem C ws out _ (by decide) j

private theorem detPdaCfgAt_workTapeSymbols_C {input : List Bool} (ws : Fin k → List Bool)
    (out : List Bool) (q : DetPdaState SI SP SF) (pos : ℤ) (hpos : 0 ≤ pos) (op : DetPdaOp)
    (hC : ws C = detFlagWord op) :
    (detPdaCfgAt (input := input) C ws out q pos).workTapeSymbols C =
      (detFlagWord op)[pos.toNat]? := by
  cases pos with
  | ofNat n => simp [Cfg.workTapeSymbols, detPdaCfgAt, wordsCfg, tapeOfList, hC]
  | negSucc _ => omega

private theorem detPdaStep_check0 {input : List Bool} (ws : Fin k → List Bool) (out : List Bool)
    (op : DetPdaOp) (hC : ws C = detFlagWord op) (b0 : Bool) (h0 : (detFlagWord op)[0]? = some b0)
    (st : List (Option Bool)) :
    (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out .check0 0, st⟩
      ⟨detPdaCfgAt (input := input) C ws out (.check1 b0) 1, st⟩ := by
  simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state,
    detPdaCfgAt_workTapeSymbols_C (input := input) C ws out .check0 0 le_rfl op hC,
    Int.toNat_zero, h0, AuxPDA.Action.apply?_eq_some_iff]
  exact ⟨_, rfl, st, rfl,
    AuxPDA.Cfg.ext (detPdaMove_apply_cfgAt C ws out .check0 (.check1 b0) 0 .pos .stay).symm rfl⟩

private theorem detPdaRun_check_pushBit {input : List Bool} (ws : Fin k → List Bool)
    (out : List Bool) (st : List (Option Bool)) (op : DetPdaOp) (hC : ws C = detFlagWord op)
    (b : Bool) (h0 : (detFlagWord op)[0]? = some true)
    (h1 : (detFlagWord op)[1]? = some true) (h2 : (detFlagWord op)[2]? = some b) :
    ∃ p : (detPdaMachine I P F C).RunPath input,
      p.head = ⟨wordsCfg input (some .check0) ws out, st⟩ ∧
      p.last = ⟨wordsCfg input (some .dispatch) ws out, some b :: st⟩ ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window 2 := by
  have hs1 := detPdaStep_check0 (input := input) I P F C ws out op hC true h0 st
  have hs2 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out (.check1 true) 1, st⟩
      ⟨detPdaCfgAt (input := input) C ws out .check2 2, st⟩ := by
    simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state,
      detPdaCfgAt_workTapeSymbols_C (input := input) C ws out (.check1 true) 1 (by decide) op hC,
      Int.toNat_one, h1, AuxPDA.Action.apply?_eq_some_iff]
    exact ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext
      (by simpa using (detPdaMove_apply_cfgAt C ws out (.check1 true) .check2 1 .pos .stay).symm)
      rfl⟩
  have h2nat : (2 : ℤ).toNat = 2 := rfl
  have hs3 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out .check2 2, st⟩
      ⟨detPdaCfgAt (input := input) C ws out .back1 1, some b :: st⟩ := by
    simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state,
      detPdaCfgAt_workTapeSymbols_C (input := input) C ws out .check2 2 (by decide) op hC,
      h2nat, h2, AuxPDA.Action.apply?_eq_some_iff]
    exact ⟨_, rfl, some b :: st, rfl, AuxPDA.Cfg.ext
      (by simpa using
        (detPdaMove_apply_cfgAt C ws out .check2 .back1 2 .neg (.push (some b))).symm) rfl⟩
  have hs4 : (detPdaMachine I P F C).Step
      ⟨detPdaCfgAt (input := input) C ws out .back1 1, some b :: st⟩
      ⟨detPdaCfgAt (input := input) C ws out .dispatch 0, some b :: st⟩ := by
    simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state, AuxPDA.Action.apply?_eq_some_iff]
    exact ⟨_, rfl, some b :: st, rfl, AuxPDA.Cfg.ext
      (by simpa using (detPdaMove_apply_cfgAt C ws out .back1 .dispatch 1 .neg .stay).symm) rfl⟩
  refine ⟨⟨4, ![⟨detPdaCfgAt (input := input) C ws out .check0 0, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out (.check1 true) 1, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out .check2 2, st⟩,
      ⟨detPdaCfgAt (input := input) C ws out .back1 1, some b :: st⟩,
      ⟨detPdaCfgAt (input := input) C ws out .dispatch 0, some b :: st⟩],
    fun i => by
      fin_cases i
      · exact hs1
      · exact hs2
      · exact hs3
      · exact hs4⟩,
    by simp [RelSeries.head, detPdaCfgAt_zero],
    by simp [RelSeries.last, Fin.last, detPdaCfgAt_zero], fun c ⟨i, hi⟩ j => ?_⟩
  rw [← hi]
  fin_cases i <;> exact detPdaCfgAt_workTapePos_mem C ws out _ (by decide) j

private theorem detPdaRun_check {input : List Bool} (ws : Fin k → List Bool) (out : List Bool)
    (st : List (Option Bool)) (op : DetPdaOp) (hC : ws C = detFlagWord op)
    (hpop : op = .pop → st ≠ []) :
    ∃ p : (detPdaMachine I P F C).RunPath input,
      p.head = ⟨wordsCfg input (some .check0) ws out, st⟩ ∧
      p.last = (if op = .halt then ⟨wordsCfg input (some (.finish F.q₀)) ws out, st⟩
        else ⟨wordsCfg input (some .dispatch) ws out, detPdaApply op st⟩) ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window 2 := by
  -- Decode the 0-to-3-bit flag word on control tape `C` and apply the matching stack operation.
  cases op with
  | halt =>
    have hs : (detPdaMachine I P F C).Step ⟨wordsCfg input (some .check0) ws out, st⟩
        ⟨wordsCfg input (some (.finish F.q₀)) ws out, st⟩ := by
      have hsym0' :
          (wordsCfg input (some (.check0 : DetPdaState SI SP SF)) ws out).workTapeSymbols C =
            none := by
        rw [← detPdaCfgAt_zero C,
          detPdaCfgAt_workTapeSymbols_C (input := input) C ws out .check0 0 le_rfl .halt hC]
        rfl
      have hst0 : (wordsCfg input (some (.check0 : DetPdaState SI SP SF)) ws out).state =
          some .check0 := rfl
      simp only [AuxPDA.Step, detPdaMachine, hst0, hsym0', AuxPDA.Action.apply?_eq_some_iff]
      exact ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext (by tm_step []) rfl⟩
    refine ⟨⟨1, fun i => if i = 0 then ⟨wordsCfg input (some .check0) ws out, st⟩
        else ⟨wordsCfg input (some (.finish F.q₀)) ws out, st⟩, fun i => by
          fin_cases i
          exact hs⟩,
      rfl, rfl, fun c ⟨i, hi⟩ j => ?_⟩
    rw [← hi]
    fin_cases i <;> simp [wordsCfg, mem_window]
  | stay =>
    simpa [detPdaApply] using detPdaRun_check_twoStep I P F C ws out st st false
      (detPdaStep_check0 (input := input) I P F C ws out .stay hC false rfl st) (by
        simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state,
          detPdaCfgAt_workTapeSymbols_C (input := input) C ws out (.check1 false) 1 (by decide)
            .stay hC,
          Int.toNat_one, detFlagWord, AuxPDA.Action.apply?_eq_some_iff]
        exact ⟨_, rfl, st, rfl, AuxPDA.Cfg.ext
          (by simpa using
            (detPdaMove_apply_cfgAt C ws out (.check1 false) .dispatch 1 .neg .stay).symm) rfl⟩)
  | pop =>
    cases st with
    | nil => exact absurd rfl (hpop rfl)
    | cons sym tail =>
      simpa [detPdaApply] using detPdaRun_check_twoStep I P F C ws out (sym :: tail) tail false
        (detPdaStep_check0 (input := input) I P F C ws out .pop hC false rfl (sym :: tail)) (by
          simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state,
            detPdaCfgAt_workTapeSymbols_C (input := input) C ws out (.check1 false) 1 (by decide)
              .pop hC,
            Int.toNat_one, detFlagWord, AuxPDA.Cfg.topSym, List.head?_cons, Option.isSome_some,
            ↓reduceIte, AuxPDA.Action.apply?_eq_some_iff]
          exact ⟨_, rfl, tail, rfl, AuxPDA.Cfg.ext
            (by simpa using
              (detPdaMove_apply_cfgAt C ws out (.check1 false) .dispatch 1 .neg .pop).symm) rfl⟩)
  | pushDelim =>
    simpa [detPdaApply] using detPdaRun_check_twoStep I P F C ws out st (none :: st) true
      (detPdaStep_check0 (input := input) I P F C ws out .pushDelim hC true rfl st) (by
        simp only [AuxPDA.Step, detPdaMachine, detPdaCfgAt_state,
          detPdaCfgAt_workTapeSymbols_C (input := input) C ws out (.check1 true) 1 (by decide)
            .pushDelim hC,
          Int.toNat_one, detFlagWord, AuxPDA.Action.apply?_eq_some_iff]
        exact ⟨_, rfl, none :: st, rfl, AuxPDA.Cfg.ext
          (by simpa using
            (detPdaMove_apply_cfgAt C ws out (.check1 true) .dispatch 1 .neg (.push none)).symm)
          rfl⟩)
  | pushFalse =>
    simpa [detPdaApply] using
      detPdaRun_check_pushBit I P F C ws out st .pushFalse hC false rfl rfl rfl
  | pushTrue =>
    simpa [detPdaApply] using
      detPdaRun_check_pushBit I P F C ws out st .pushTrue hC true rfl rfl rfl

end NativeDetPda

/-! ### 3. Compiling pass routines into a halting deterministic `AuxPDA` -/

private structure DetPdaRoutines {α σ : Type} (M : DetPushdownQueryMachine σ) (start : α → σ)
    (enc : α ↪ List Bool) (S : α → ℕ) where
  k : ℕ
  SI : Type
  SP : Option (Option Bool) → Type
  SF : Type
  finiteI : Finite SI
  finiteP : ∀ t, Finite (SP t)
  finiteF : Finite SF
  I : MultiTapeTM k Bool SI
  P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)
  F : MultiTapeTM k Bool SF
  C : Fin k
  boundary : σ → List Bool → (Fin k → List Bool)
  boundary_flag : ∀ s fl, boundary s fl C = fl
  c : ℕ
  initial_spec : ∀ a, ∃ t, TransformsTapes I
    (fun inp ws => inp = enc a ∧ ws = fun _ => [])
    (fun _ _ ws' e => ws' = boundary (start a) (detFlagWord (M.pdaOp (start a))) ∧ e = [])
    t (c * S a)
  pass_spec : ∀ a s st, M.Reachable (enc a) (start a) s st → M.halted s = false →
    ∀ fl, fl.length ≤ 3 → ∃ t, TransformsTapes (P st.head?)
      (fun inp ws => inp = enc a ∧ ws = boundary s fl)
      (fun _ _ ws' e =>
        let s' := M.next (s, (enc a)[M.query s]?, st.head?)
        ws' = boundary s' (detFlagWord (M.pdaOp s')) ∧ e = []) t (c * S a)
  final_spec : ∀ a s st, M.Reachable (enc a) (start a) s st → ∀ fl, fl.length ≤ 3 → ∃ t,
    TransformsTapes F (fun inp ws => inp = enc a ∧ ws = boundary s fl)
      (fun _ _ _ e => e = [M.accept s]) t (c * S a)

/-- Canonical `AuxPDA` configuration at a pass boundary for abstract state/stack pair `r`. -/
private def detPdaPassCfg {α σ : Type} {M : DetPushdownQueryMachine σ} {start : α → σ}
    {enc : α ↪ List Bool} {S : α → ℕ} (R : DetPdaRoutines M start enc S) (a : α)
    (q : DetPdaState R.SI R.SP R.SF) (r : σ × List (Option Bool)) :
    AuxPDA.Cfg R.k Bool (Option Bool) (DetPdaState R.SI R.SP R.SF) (enc a) :=
  ⟨wordsCfg (enc a) (some q) (R.boundary r.1 (detFlagWord (M.pdaOp r.1))) [], r.2⟩

private theorem detPda_smash_win {k : ℕ} {SI SF : Type} {SP : Option (Option Bool) → Type}
    {I : MultiTapeTM k Bool SI} {P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)}
    {F : MultiTapeTM k Bool SF} {C : Fin k} {input : List Bool} {W : ℕ}
    (p₁ p₂ : (detPdaMachine I P F C).RunPath input) (heq : p₁.last = p₂.head)
    (h₁ : ∀ c ∈ p₁, ∀ i, c.tapes.workTapePos i ∈ window W)
    (h₂ : ∀ c ∈ p₂, ∀ i, c.tapes.workTapePos i ∈ window W) :
    ∀ c ∈ p₁.smash p₂ heq, ∀ i, c.tapes.workTapePos i ∈ window W := by
  intro c hc i
  rcases hc with ⟨j, rfl⟩
  refine j.addCases (m := p₁.length) (n := p₂.length + 1) ?_ ?_
  · intro j₁
    have he : (p₁.smash p₂ heq) (Fin.castAdd (p₂.length + 1) j₁) = p₁ j₁.castSucc := by
      dsimp only [RelSeries.smash]
      exact Fin.addCases_left j₁
    rw [he]
    exact h₁ _ ⟨j₁.castSucc, rfl⟩ i
  · intro j₂
    have he : (p₁.smash p₂ heq) (Fin.natAdd p₁.length j₂) = p₂ j₂ := by
      dsimp only [RelSeries.smash]
      exact Fin.addCases_right j₂
    rw [he]
    exact h₂ _ ⟨j₂, rfl⟩ i

private theorem detPda_lift_transforms {k : ℕ} {SI SF S : Type} {SP : Option (Option Bool) → Type}
    {I : MultiTapeTM k Bool SI} {P : (t : Option (Option Bool)) → MultiTapeTM k Bool (SP t)}
    {F : MultiTapeTM k Bool SF} {C : Fin k} {D : MultiTapeTM k Bool S}
    {input : List Bool} {ws : Fin k → List Bool} {st : List (Option Bool)} {t s W : ℕ}
    {Pr : List Bool → (Fin k → List Bool) → Prop}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    (φ : Option S → Option (DetPdaState SI SP SF))
    (hstep : ∀ c : Turing.Cfg k Bool S input, ¬c.Halted →
      (detPdaMachine I P F C).Step ⟨c.mapState φ, st⟩ ⟨(D.step c).mapState φ, st⟩)
    (htr : TransformsTapes D Pr Q t s) (hpre : Pr input ws) (hsW : s ≤ W) :
    ∃ (ws' : Fin k → List Bool) (e' : List Bool) (p : (detPdaMachine I P F C).RunPath input),
      Q input ws ws' e' ∧
      p.head = ⟨wordsCfg input (φ (some D.q₀)) ws [], st⟩ ∧
      p.last = ⟨wordsCfg input (φ none) ws' e', st⟩ ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window W := by
  obtain ⟨ws', e', hQ, q₀, hq₀h, hq₀l, -, hq₀s⟩ := htr input ws [] hpre
  have hq₀_halted : q₀.last.Halted := by
    rw [hq₀l]
    rfl
  obtain ⟨q, hqh, hql, -, hqmem⟩ := q₀.exists_running hq₀_halted
  obtain ⟨p, hph, hpl, hppos⟩ := detPda_lift_routine I P F C φ hstep q
  refine ⟨ws', e', p, hQ, ?_, ?_, ?_⟩
  · rw [hph, hqh, hq₀h, mapState_wordsCfg]
  · rw [hpl, hql, hq₀l, mapState_wordsCfg, List.nil_append]
  · have hw := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hq₀h]) hq₀s
    intro c hc i
    obtain ⟨c₀, hc₀, hpos⟩ := hppos c hc
    rw [hpos]
    exact mem_window.mpr ((mem_window.mp (hw c₀ (hqmem c₀ hc₀) i)).trans (by exact_mod_cast hsW))

private theorem detPda_run_one_pass {α σ : Type}
    {M : DetPushdownQueryMachine σ} {start : α → σ} {enc : α ↪ List Bool} {S : α → ℕ}
    (R : DetPdaRoutines M start enc S) (a : α) (N m : ℕ) (_hm : m < N)
    (hvp : M.ValidStep (enc a) (M.run (enc a) m (start a) []).1 (M.run (enc a) m (start a) []).2)
    (hnext_halt : m + 1 = N → M.halted (M.run (enc a) (m + 1) (start a) []).1 = true)
    (hnext_live : m + 1 ≠ N → M.halted (M.run (enc a) (m + 1) (start a) []).1 = false) :
    ∃ p : (detPdaMachine R.I R.P R.F R.C).RunPath (enc a),
      p.head = detPdaPassCfg R a .dispatch (M.run (enc a) m (start a) []) ∧
      p.last = (if m + 1 = N then
          detPdaPassCfg R a (.finish R.F.q₀) (M.run (enc a) (m + 1) (start a) [])
        else
          detPdaPassCfg R a .dispatch (M.run (enc a) (m + 1) (start a) [])) ∧
      ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window (max (R.c * S a) 2) := by
  set rm := M.run (enc a) m (start a) []
  set rm1 := M.run (enc a) (m + 1) (start a) []
  set W := max (R.c * S a) 2
  -- Execute dispatch, the stack-top pass `R.P rm.2.head?`, and the flag-check gadget.
  have hdisp := detPdaStep_dispatch R.I R.P R.F R.C (input := enc a)
    (R.boundary rm.1 (detFlagWord (M.pdaOp rm.1))) [] rm.2
  obtain ⟨tP, hP⟩ := R.pass_spec a rm.1 rm.2 ⟨m, rfl⟩ hvp.not_halted _ (detFlagWord_length_le _)
  obtain ⟨wsP, eP, pP, ⟨hwsP, rfl⟩, hpPh, hpPl, hpP_win⟩ :=
    detPda_lift_transforms (detPassMap rm.2.head?)
      (fun c hc => detPdaStep_pass R.I R.P R.F R.C rm.2.head? c hc rm.2)
      hP ⟨rfl, rfl⟩ (le_max_left _ _)
  set s' := M.next (rm.1, (enc a)[M.query rm.1]?, rm.2.head?)
  have hrm1 : rm1 = (s', detPdaApply (M.pdaOp s') rm.2) := by
    dsimp only [rm1]
    rw [M.run_add]
    simp [DetPushdownQueryMachine.run, DetPushdownQueryMachine.step, hvp.not_halted, rm, s']
  obtain ⟨pChk, hpChkh, hpChkl, hpChkw⟩ := detPdaRun_check R.I R.P R.F R.C
    (R.boundary s' (detFlagWord (M.pdaOp s'))) [] rm.2 (M.pdaOp s') (R.boundary_flag _ _)
    hvp.pop_nonempty
  have hpPh' : pP.head = ⟨wordsCfg (enc a) (some (.pass rm.2.head? (R.P rm.2.head?).q₀))
      (R.boundary rm.1 (detFlagWord (M.pdaOp rm.1))) [], rm.2⟩ := by
    simpa [detPassMap] using hpPh
  have hpPl' : pP.last = pChk.head := by
    rw [hpPl, hwsP, hpChkh]
    rfl
  -- Stitch the dispatch step, pass run, and flag-check run into one `RunPath`.
  let pDisp : (detPdaMachine R.I R.P R.F R.C).RunPath (enc a) :=
    ⟨1, ![detPdaPassCfg R a .dispatch rm, pP.head],
      fun i => by
        fin_cases i
        exact hpPh' ▸ hdisp⟩
  have hpDisp_win : ∀ c ∈ pDisp, ∀ i, c.tapes.workTapePos i ∈ window W := by
    intro c ⟨j, hj⟩ i
    rw [← hj]
    fin_cases j
    · simp [pDisp, detPdaPassCfg, wordsCfg, mem_window]
    · exact hpP_win _ pP.head_mem i
  have hlink : pDisp.last = pP.head := by simp [pDisp, RelSeries.last, Fin.last]
  let pStep1 := pDisp.smash pP hlink
  have hpStep1_win := detPda_smash_win pDisp pP hlink hpDisp_win hpP_win
  have hlink2 : pStep1.last = pChk.head := by
    dsimp only [pStep1]
    rw [RelSeries.last_smash]
    exact hpPl'
  refine ⟨pStep1.smash pChk hlink2,
    by
      dsimp only [pStep1]
      rw [RelSeries.head_smash, RelSeries.head_smash]
      rfl,
    ?_,
    detPda_smash_win pStep1 pChk hlink2 hpStep1_win fun c hc i =>
      mem_window.mpr ((mem_window.mp (hpChkw c hc i)).trans
        (by exact_mod_cast le_max_right (R.c * S a) 2))⟩
  rw [RelSeries.last_smash, hpChkl]
  by_cases hdone : m + 1 = N
  · have hhalt' : M.pdaOp s' = .halt := by
      have h := hnext_halt hdone
      change M.halted rm1.1 = true at h
      rw [hrm1] at h
      simpa [DetPushdownQueryMachine.halted] using h
    simp [hdone, hhalt', hrm1, detPdaPassCfg, detPdaApply]
  · have hlive' : M.pdaOp s' ≠ .halt := by
      have h := hnext_live hdone
      change M.halted rm1.1 = false at h
      rw [hrm1] at h
      simpa [DetPushdownQueryMachine.halted] using h
    simp [hdone, hlive', hrm1, detPdaPassCfg]

private theorem detPdaRoutines_exists_haltingPath {α σ : Type}
    {M : DetPushdownQueryMachine σ} {start : α → σ} {enc : α ↪ List Bool} {S : α → ℕ}
    (R : DetPdaRoutines M start enc S) (a : α) (N : ℕ)
    (hinit : M.pdaOp (start a) = .stay)
    (hvp : ∀ i < N, M.ValidStep (enc a) (M.run (enc a) i (start a) []).1
      (M.run (enc a) i (start a) []).2)
    (hhalt : M.halted (M.run (enc a) N (start a) []).1 = true) :
    ∃ q : (detPdaMachine R.I R.P R.F R.C).ComputationPath (enc a),
      q.last.Halted ∧ q.space ≤ R.k * (2 * max (R.c * S a) 2 + 1) ∧
      q.last.tapes.output = [M.accept (M.run (enc a) N (start a) []).1] := by
  let mach := detPdaMachine R.I R.P R.F R.C
  set W := max (R.c * S a) 2
  -- Phase 1: run initializer `R.I` and the initial `.stay` flag check.
  obtain ⟨tI, hI⟩ := R.initial_spec a
  obtain ⟨wsI, eI, pI, ⟨rfl, rfl⟩, hpIh, hpIl, hpI_win⟩ :=
    detPda_lift_transforms detInitMap
      (fun c hc => detPdaStep_init R.I R.P R.F R.C c hc []) hI ⟨rfl, rfl⟩ (le_max_left _ _)
  have hinit_ne_pop : M.pdaOp (start a) = .pop → ([] : List (Option Bool)) ≠ [] := by
    rw [hinit]
    decide
  obtain ⟨pChk0, hpChk0h, hpChk0l, hpChk0w⟩ := detPdaRun_check R.I R.P R.F R.C
    (R.boundary (start a) (detFlagWord (M.pdaOp (start a)))) [] [] (M.pdaOp (start a))
    (R.boundary_flag _ _) hinit_ne_pop
  have hpIl_eq : pI.last = pChk0.head := by
    rw [hpIl, hpChk0h]
    rfl
  have hpChk0l_eq : pChk0.last = detPdaPassCfg R a .dispatch (start a, []) := by
    rw [hpChk0l]
    simp [detPdaPassCfg, hinit, detPdaApply]
  -- Phase 2: inductively chain `N` deterministic passes from `.dispatch` to `.finish`.
  have hpasses : ∀ m ≤ N,
      ∃ p : mach.RunPath (enc a),
        p.head = detPdaPassCfg R a .dispatch (start a, []) ∧
        p.last = (if m = N then
            detPdaPassCfg R a (.finish R.F.q₀) (M.run (enc a) m (start a) [])
          else
            detPdaPassCfg R a .dispatch (M.run (enc a) m (start a) [])) ∧
        ∀ c ∈ p, ∀ i, c.tapes.workTapePos i ∈ window W := by
    intro m
    induction m with
    | zero =>
      intro _
      by_cases h0N : 0 = N
      · subst h0N
        have h1 : M.halted (start a) = true := hhalt
        simp [DetPushdownQueryMachine.halted, hinit] at h1
      · refine ⟨RelSeries.singleton _ _, rfl, ?_, fun c ⟨j, hj⟩ i => ?_⟩
        · simp [h0N, DetPushdownQueryMachine.run, detPdaPassCfg]
        · rw [← hj]
          fin_cases j
          simp [RelSeries.singleton, wordsCfg, mem_window]
    | succ m ihm =>
      intro hm
      obtain ⟨pPre, hpPreh, hpPrel, hpPrew⟩ := ihm (by omega)
      have hm_ne : m ≠ N := by omega
      simp only [hm_ne, ↓reduceIte] at hpPrel
      obtain ⟨pStep, hpSteph, hpStepl, hpStepw⟩ := detPda_run_one_pass R a N m (by omega)
        (hvp m (by omega)) (fun h => h ▸ hhalt) (fun h => (hvp (m + 1) (by omega)).not_halted)
      exact ⟨pPre.smash pStep (hpPrel.trans hpSteph.symm),
        by rw [RelSeries.head_smash, hpPreh], by rw [RelSeries.last_smash, hpStepl],
        detPda_smash_win pPre pStep _ hpPrew hpStepw⟩
  obtain ⟨pMid, hpMidh, hpMidl, hpMidw⟩ := hpasses N le_rfl
  simp only [↓reduceIte] at hpMidl
  -- Phase 3: run finalizer `R.F`, stitch all segments, and bound total visited cells.
  set rN := M.run (enc a) N (start a) []
  obtain ⟨tF, hF⟩ := R.final_spec a rN.1 rN.2 ⟨N, rfl⟩ _ (detFlagWord_length_le _)
  obtain ⟨wsF, eF, pF, rfl, hpFh, hpFl, hpF_win⟩ :=
    detPda_lift_transforms detFinishMap
      (fun c hc => detPdaStep_finish R.I R.P R.F R.C c hc rN.2) hF ⟨rfl, rfl⟩ (le_max_left _ _)
  let p01 := pI.smash pChk0 hpIl_eq
  have h012 : p01.last = pMid.head := by simpa [p01, hpChk0l_eq] using hpMidh.symm
  let p012 := p01.smash pMid h012
  have hAll : p012.last = pF.head := by
    simpa [p012, hpMidl, detPdaPassCfg, detFinishMap] using hpFh.symm
  let pAll := p012.smash pF hAll
  have hp01_win := detPda_smash_win pI pChk0 hpIl_eq hpI_win fun c hc i =>
    mem_window.mpr ((mem_window.mp (hpChk0w c hc i)).trans
      (by exact_mod_cast le_max_right (R.c * S a) 2))
  have hpAll_win := detPda_smash_win p012 pF hAll
    (detPda_smash_win p01 pMid h012 hp01_win hpMidw) hpF_win
  have hpAll_head : pAll.head = mach.initCfg (enc a) := by
    rw [RelSeries.head_smash, RelSeries.head_smash, RelSeries.head_smash, hpIh]
    refine AuxPDA.Cfg.ext ?_ rfl
    simp [mach, detPdaMachine, detInitMap, AuxPDA.initCfg, AuxPDA.Cfg.init, wordsCfg,
      Turing.Cfg.init]
  have hpAll_last : pAll.last = ⟨wordsCfg (enc a) none wsF [M.accept rN.1], rN.2⟩ := by
    rw [RelSeries.last_smash, hpFl]
    rfl
  refine ⟨⟨pAll, hpAll_head⟩, ?_, ?_, ?_⟩
  · rw [hpAll_last]
    rfl
  · calc (⟨pAll, hpAll_head⟩ : mach.ComputationPath (enc a)).space
        = ∑ i : Fin R.k, (AuxPDA.RunPath.visitedByTapeHead pAll i).card := rfl
      _ ≤ ∑ _ : Fin R.k, (window W).card := Finset.sum_le_sum fun i _ =>
          Finset.card_le_card fun z hz => by
            obtain ⟨c, hc, rfl⟩ := (AuxPDA.RunPath.mem_visitedByTapeHead pAll).mp hz
            exact hpAll_win c hc i
      _ = R.k * (2 * W + 1) := by simp [card_window]
  · rw [hpAll_last]
    rfl

/-- Compile a deterministic pushdown query machine via `PushdownPassCompiler`. -/
private theorem exists_detPdaRoutines {α σ : Type} {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : DetPushdownQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ top : Option (Option Bool),
      ComputableInSpaceWithOutput (fun p : σ × Option Bool => M.next (p.1, p.2, top))
        (encProd encS (encSilentOption encBool)) encS
        fun p => (encProd encS (encSilentOption encBool) p).length)
    (hpdaOp : ComputableInSpaceWithOutput M.pdaOp encS (encFinite DetPdaOp) fun s =>
      (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput start enc encS S)
    (hsize : ∃ c, ∀ a s st, M.Reachable (enc a) (start a) s st → (encS s).length ≤ c * S a) :
    Nonempty (DetPdaRoutines M start enc S) := by
  obtain ⟨cS, hS⟩ := hsize
  have hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length := by
    have := hpdaOp
    space [DetPushdownQueryMachine.halted]
  have hflag : ComputableInSpaceWithOutput (fun p : PassState σ => detFlagWord (M.pdaOp p.state))
      (encPass encS) encBits fun p => (encPass encS p).length :=
    budget_finite (encC := encBits) detFlagWord (by
      have := hpdaOp
      space)
  let spec : Turing.QueryMachine.PassMachineSpec (Option (Option Bool)) enc encS start S := {
    qm₀ := M.toQM none
    qm := M.toQM
    nextState := fun a s top => M.next (s, (enc a)[M.query s]?, top)
    flagWord := fun s => detFlagWord (M.pdaOp s)
    acc := M.accept
    flagBound := 3
    hflagBound := by decide
    hflag_len := fun s => detFlagWord_length_le (M.pdaOp s)
    hqm₀_finish := fun _ => rfl
    hend := fun a s top hlive => by
      have hlive' : M.halted s = false := by simpa [DetPushdownQueryMachine.toQM] using hlive
      rw [QueryMachine.Simulation.streamState_passNext_length]
      simp [QueryMachine.Simulation.passEnd, QueryMachine.read, DetPushdownQueryMachine.toQM,
        hlive']
    hpassNext := QueryMachine.Simulation.passNext_inSpace (M' := M.toQM none) hquery
    hpassEnd := fun top =>
      QueryMachine.Simulation.passEnd_inSpace (M' := M.toQM top) (hnext top) hhalted
    hflag
    hpassFinish := QueryMachine.Simulation.passFinish_inSpace (M' := M.toQM none)
      (haccept.of_enc_eq fun _ => rfl)
    hstart }
  obtain ⟨C⟩ := Turing.QueryMachine.compile_pushdownPassTMs spec hlog cS
  let : Finite C.SI := C.finiteI
  let : ∀ t, Finite (C.SP t) := C.finiteP
  let : Finite C.SF := C.finiteF
  exact ⟨{
    k := C.k, SI := C.SI, SP := C.SP, SF := C.SF
    finiteI := inferInstance
    finiteP := fun _ => inferInstance
    finiteF := inferInstance
    I := C.I, P := C.P, F := C.F, C := C.C
    boundary := fun s fl =>
      passTapes C.V C.C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) fl
    boundary_flag := fun _ _ => by simp [passTapes]
    c := C.c
    initial_spec := fun a => C.initial_spec a (hS a (start a) [] (M.reachable_init _ _))
    pass_spec := fun a s st hr hlive fl hfl =>
      let s' := M.next (s, (enc a)[M.query s]?, st.head?)
      have hstep : M.step (enc a) s st = (s', detPdaApply (M.pdaOp s') st) := by
        simp only [DetPushdownQueryMachine.step, hlive, Bool.false_eq_true, ↓reduceIte, s']
      C.pass_spec a s st.head? (hS a s st hr)
        (hS a s' _ (by simpa [hstep] using M.reachable_step hr)) hlive fl hfl
    final_spec := fun a s st hr fl hfl => C.final_spec a s (hS a s st hr) fl hfl }⟩

/-- Compile a halting, space-bounded `DetPushdownQueryMachine` into a deterministic native
`Turing.AuxPDA` deciding the same language `A` in work space `O(S a)`. -/
theorem exists_detAuxPDA_decidesInSpace {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} (M : DetPushdownQueryMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hnext : ∀ top : Option (Option Bool),
      ComputableInSpaceWithOutput (fun p : σ × Option Bool => M.next (p.1, p.2, top))
        (encProd encS (encSilentOption encBool)) encS
        fun p => (encProd encS (encSilentOption encBool) p).length)
    (hpdaOp : ComputableInSpaceWithOutput M.pdaOp encS (encFinite DetPdaOp) fun s =>
      (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (start : α → σ) (S : α → ℕ) (hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a)
    (hstart : ComputableInSpaceWithOutput start enc encS S)
    (hinit : ∀ a, M.pdaOp (start a) = .stay)
    (hsize : ∃ c, ∀ a s st, M.Reachable (enc a) (start a) s st → (encS s).length ≤ c * S a)
    {A : Set α}
    (hrun : ∀ a, ∃ N,
      (∀ i < N, M.ValidStep (enc a) (M.run (enc a) i (start a) []).1
        (M.run (enc a) i (start a) []).2) ∧
      M.halted (M.run (enc a) N (start a) []).1 = true ∧
      (a ∈ A ↔ M.accept (M.run (enc a) N (start a) []).1 = true)) :
    ∃ (k : ℕ) (StackSym State : Type) (_ : Finite StackSym) (_ : Finite State)
      (P : AuxPDA k Bool StackSym State) (C : ℕ),
      P.IsDeterministic ∧ P.DecidesInSpace enc A fun a => C * S a := by
  obtain ⟨R⟩ := exists_detPdaRoutines M hquery hnext hpdaOp haccept start S hlog hstart hsize
  let : Finite R.SI := R.finiteI
  let : ∀ t, Finite (R.SP t) := R.finiteP
  let : Finite R.SF := R.finiteF
  have hdet := detPdaMachine_isDeterministic R.I R.P R.F R.C
  refine ⟨R.k, Option Bool, DetPdaState R.SI R.SP R.SF, inferInstance, inferInstance,
    detPdaMachine R.I R.P R.F R.C, R.k * (2 * R.c + 5), hdet, fun a => ?_, fun a => ?_⟩
  · obtain ⟨N, hvp, hhalt, hacc⟩ := hrun a
    obtain ⟨q, hqH, hqSp, hqOut⟩ := detPdaRoutines_exists_haltingPath R a N (hinit a) hvp hhalt
    have hsp := hdet.runsInSpace_of_haltingPath q hqH
    have haccP := hdet.accepts_iff_of_haltingPath q hqH
    have hS1 : 1 ≤ S a := (Nat.le_add_left _ _).trans (hlog a)
    have hle : R.k * (2 * max (R.c * S a) 2 + 1) ≤ R.k * (2 * R.c + 5) * S a := by
      have hm : 2 * max (R.c * S a) 2 + 1 ≤ (2 * R.c + 5) * S a := by
        rcases le_total (R.c * S a) 2 with h | h
        · rw [max_eq_right h]
          nlinarith
        · rw [max_eq_left h]
          nlinarith
      calc R.k * (2 * max (R.c * S a) 2 + 1) ≤ R.k * ((2 * R.c + 5) * S a) :=
            Nat.mul_le_mul_left _ hm
        _ = R.k * (2 * R.c + 5) * S a := by ring
    refine ⟨hsp.mono (hqSp.trans hle), hacc.trans ?_⟩
    rw [haccP, hqOut]
    simp
  · obtain ⟨N, hvp, hhalt, -⟩ := hrun a
    obtain ⟨q, hqH, -, -⟩ := detPdaRoutines_exists_haltingPath R a N (hinit a) hvp hhalt
    exact ⟨q.time, hdet.runsInTime_of_haltingPath q hqH⟩

end Cslib.Complexity
