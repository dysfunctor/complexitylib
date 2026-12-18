/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-! # Nondeterministic verifier, machine boundary, and explicit-time `NTIME` round-trip tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.NondeterministicVerifiers

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Stuck, coin, looping, fork, twice, and emit-loop machine boundaries -/

private def stuck : MultiTapeNTM 0 Bool Unit where
  q₀ := ()
  Tr _ _ _ _ := False

private theorem time_stuck {input : List Bool} (p : stuck.ComputationPath input) : p.time = 0 := by
  by_contra h
  have hpos : 0 < p.length := Nat.pos_of_ne_zero h
  have hstep := p.step ⟨0, hpos⟩
  rw [show p.toRunPath (Fin.castSucc ⟨0, hpos⟩) = stuck.initCfg input from p.head_eq] at hstep
  simp [MultiTapeNTM.Step, stuck] at hstep

private theorem runsInTime_stuck (input : List Bool) : stuck.RunsInTime input 1 :=
  fun p hp => absurd (time_stuck p) (by omega)

private theorem not_accepts_stuck (input : List Bool) : ¬stuck.Accepts input := by
  rw [MultiTapeNTM.accepts_iff_exists_time_eq (runsInTime_stuck input)]
  rintro ⟨p, hp, -⟩; simp [time_stuck p] at hp

private def coin : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ bit := .step
    { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

private def coinFinal (bit : Bool) (input : List Bool) : Cfg 0 Bool Unit input :=
  ⟨none, 1, fun _ _ => none, fun _ => 0, [bit]⟩

private theorem stepCoins_coin (bit : Bool) (input : List Bool) :
    coin.stepCoins [bit] (coin.toNTM.initCfg input) = coinFinal bit input := by
  simp only [MultiTapePTM.stepCoins, List.foldl_cons, List.foldl_nil]
  rw [MultiTapeTM.step_of_state rfl]
  apply Cfg.ext_zero_tapes <;>
    simp [MultiTapeMachine.toTM, MultiTapeMachine.Action.emptyOracleEquiv, MultiTapePTM.withCoin,
      coin, Action.apply, MultiTapePTM.toNTM, coinFinal]

private theorem exists_path_coin (bit : Bool) (input : List Bool) :
    ∃ p : coin.toNTM.ComputationPath input, p.time = 1 ∧ p.last.Halted ∧ p.last.output = [bit] := by
  obtain ⟨p, hhead, hlen, hlast⟩ :=
    (coin.exists_runPath_toNTM_iff (c := coin.toNTM.initCfg input) (n := 1)).mpr ⟨[bit], rfl, rfl⟩
  have hfinal : (⟨p, hhead⟩ : coin.toNTM.ComputationPath input).last = coinFinal bit input :=
    hlast.trans (stepCoins_coin bit input)
  exact ⟨⟨p, hhead⟩, hlen, by rw [hfinal]; rfl, by rw [hfinal]; rfl⟩

private theorem runsInTime_coin (input : List Bool) : coin.toNTM.RunsInTime input 1 := by
  intro p hp
  have hlt : 1 < p.length + 1 := Nat.lt_succ_of_le hp
  have hstep : coin.toNTM.Step (p.toRunPath (Fin.castSucc ⟨0, hp⟩))
      (p.toRunPath (Fin.succ ⟨0, hp⟩)) := p.step ⟨0, hp⟩
  have hhead : p.toRunPath (Fin.castSucc ⟨0, hp⟩) = coin.toNTM.initCfg input := p.head_eq
  rw [hhead] at hstep
  obtain ⟨bit, hbit⟩ := (coin.step_toNTM_iff).mp hstep
  have hone : p.toRunPath ⟨1, hlt⟩ = coinFinal bit input :=
    hbit.symm.trans (stepCoins_coin bit input)
  have hhalt : (p.toRunPath ⟨1, hlt⟩).Halted := by rw [hone]; rfl
  exact (MultiTapeNTM.RunPath.last_eq_of_halted p.toRunPath _ hhalt) ▸ hhalt

private def loop : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := none, state := some () }

private theorem state_runFrom_loop (input : List Bool) (t : ℕ) :
    (loop.runFrom (loop.initCfg input) t).state = some () := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
      MultiTapeTM.step_of_state ih]
    simp [loop, Action.apply]

private def acceptAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }

private def stuckAction : Action 0 Bool Bool :=
  { inputTape := 0, workTapes := Fin.elim0, output := none, state := some true }

private def fork : MultiTapeNTM 0 Bool Bool where
  q₀ := false
  Tr q _ _ action := q = false ∧ (action = acceptAction ∨ action = stuckAction)

private theorem runsInTime_fork (input : List Bool) : fork.RunsInTime input 2 := by
  intro p hp
  have hlen : 1 < p.length := hp
  have h₀ := p.step ⟨0, by omega⟩
  have h₁ := p.step ⟨1, hlen⟩
  rw [show p.toRunPath (Fin.castSucc ⟨0, by omega⟩) = fork.initCfg input from p.head_eq] at h₀
  rw [← show p.toRunPath (Fin.succ ⟨0, by omega⟩) = p.toRunPath (Fin.castSucc ⟨1, hlen⟩) from
    congrArg p.toRunPath (Fin.ext rfl)] at h₁
  obtain ⟨action, ⟨-, haction⟩, hnext⟩ := h₀
  rcases haction with rfl | rfl
  · have hhalt : (p.toRunPath (Fin.succ ⟨0, by omega⟩)).Halted := by rw [hnext]; rfl
    exact (MultiTapeNTM.RunPath.last_eq_of_halted p.toRunPath _ hhalt) ▸ hhalt
  · rw [hnext] at h₁; simp [MultiTapeNTM.Step, fork, stuckAction] at h₁

private def twice : MultiTapeTM 0 Bool (Fin 2) :=
  MultiTapeTM.ofTr 0 fun q _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some true,
      state := if q = 0 then some 1 else none }

private theorem runFrom_twice (input : List Bool) :
    twice.runFrom (twice.initCfg input) 2 =
      ⟨none, 1, fun _ _ => none, fun _ => 0, [true, true]⟩ := by
  change twice.step (twice.step (twice.initCfg input)) = _
  rw [MultiTapeTM.step_of_state (cfg := twice.initCfg input) (q := 0) rfl,
    MultiTapeTM.step_of_state (q := 1) (by simp [twice, Action.apply])]
  apply Cfg.ext_zero_tapes <;> simp [twice, Action.apply]

private theorem runsInTime_twice (input : List Bool) : twice.toMultiTapeNTM.RunsInTime input 2 :=
  MultiTapeTM.runsInTime_of_halted (by rw [runFrom_twice])

private def emitLoop : MultiTapeTM 0 Bool Bool :=
  MultiTapeTM.ofTr false fun q _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := if q then none else some true,
      state := some true }

private theorem isSome_state_runFrom_emitLoop (input : List Bool) (t : ℕ) :
    (emitLoop.runFrom (emitLoop.initCfg input) t).state.isSome := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ih
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
      MultiTapeTM.step_of_state hq]
    simp [emitLoop, Action.apply]

/-- Stuck, looping, fork, `[true, true]`, and running-`[true]` acceptance/time-bound boundaries. -/
example (input w : List Bool) (t : ℕ) :
    stuck.DecidesInTime encBits ∅ (fun _ => 1) ∧
    ¬(stuck.initCfg [] : Cfg 0 Bool Unit []).Halted ∧
    ¬loop.toMultiTapeNTM.RunsInTime input t ∧
    fork.Accepts input ∧
    ¬fork.RunsInTime input 1 ∧
    fork.RunsInTime input 2 ∧
    ¬twice.toMultiTapeNTM.Accepts input ∧
    stuck.checkChoices encBits ([], w) = false ∧
    twice.toMultiTapeNTM.checkChoices encBits ([], w) = false ∧
    emitLoop.toMultiTapeNTM.choiceTable.runClosedCoins w input ≠ [true] := by
  refine ⟨fun a => ⟨runsInTime_stuck a, by simpa using not_accepts_stuck a⟩, by simp [stuck],
    ?_, ?_, ?_, runsInTime_fork input, ?_, ?_, ?_, ?_⟩
  · intro h
    have hhalt := h (MultiTapeNTM.ComputationPath.ofDeterministic loop input t) le_rfl
    rw [MultiTapeTM.computationPath_last_eq_runFrom] at hhalt
    have htime : (MultiTapeNTM.ComputationPath.ofDeterministic loop input t).time = t := rfl
    rw [htime, Cfg.Halted, state_runFrom_loop] at hhalt
    exact Option.some_ne_none _ hhalt
  · have hstep : fork.Step (fork.initCfg input) (acceptAction.apply (fork.initCfg input)) :=
      ⟨acceptAction, ⟨rfl, .inl rfl⟩, rfl⟩
    refine ⟨⟨(RelSeries.singleton _ _).cons (fork.initCfg input) hstep, rfl⟩, ?_, ?_⟩ <;>
      simp [acceptAction]
  · have hstep : fork.Step (fork.initCfg input) (stuckAction.apply (fork.initCfg input)) :=
      ⟨stuckAction, ⟨rfl, .inr rfl⟩, rfl⟩
    intro h
    have := h ⟨(RelSeries.singleton _ _).cons (fork.initCfg input) hstep, rfl⟩
      (by simp [MultiTapeNTM.ComputationPath.time, MultiTapeNTM.RunPath.time])
    simp [Cfg.Halted, stuckAction] at this
  · rw [MultiTapeNTM.accepts_iff_exists_time_eq (runsInTime_twice input)]
    rintro ⟨p, hp, hout⟩
    have hlast := MultiTapeTM.computationPath_last_eq_runFrom p
    rw [show p.time = 2 from hp, runFrom_twice] at hlast
    simp [hlast] at hout
  · rw [MultiTapeNTM.checkChoices, decide_eq_false_iff_not]
    exact fun h => not_accepts_stuck [] (MultiTapeNTM.accepts_of_runClosedCoins_choiceTable h)
  · rw [MultiTapeNTM.checkChoices, decide_eq_false_iff_not]
    change ¬twice.toMultiTapeNTM.choiceTable.runClosedCoins w [] = [true]
    intro h
    have hacc := MultiTapeNTM.accepts_of_runClosedCoins_choiceTable h
    rw [MultiTapeNTM.accepts_iff_exists_time_eq (runsInTime_twice [])] at hacc
    obtain ⟨p, hp, hout⟩ := hacc
    have hlast := MultiTapeTM.computationPath_last_eq_runFrom p
    rw [show p.time = 2 from hp, runFrom_twice] at hlast
    simp [hlast] at hout
  · intro h
    obtain ⟨p, hhalt, -⟩ := MultiTapeNTM.accepts_of_runClosedCoins_choiceTable h
    have hlast := MultiTapeTM.computationPath_last_eq_runFrom p
    have hsome := isSome_state_runFrom_emitLoop input p.time
    rw [← hlast, show p.last.state = none from hhalt] at hsome
    exact absurd hsome (by simp)

/-! ### Guess-and-verify, `checkChoices` certificates, and `fun_prop` -/

private theorem polyTime_headD :
    ComputableInPolyTime (fun x : List Bool × List Bool => x.2.headD false)
      (encProd encBits encBits) encBool :=
  (ComputableInPolyTime.headD (encA := encBool) false).comp
    (ComputableInPolyTime.snd encBits encBits)

private theorem decides_coin : coin.toNTM.DecidesInTime encBits Set.univ fun _ => 1 :=
  fun a => ⟨runsInTime_coin a, by
    simp only [Set.mem_univ, true_iff]
    obtain ⟨p, -, hhalt, hout⟩ := exists_path_coin true a
    exact ⟨p, hhalt, hout⟩⟩

/-- Exact certificate-length sensitivity (`p = 1` accepts, `p = 0` rejects), padded coin
certificates, rejecting coin branch, and `checkChoices` `fun_prop` composition. -/
example {k : ℕ} {State α : Type} [Finite State] (ntm : MultiTapeNTM k Bool State)
    (enc : α ↪ List Bool) (extra : ℕ) :
    (∃ (k : ℕ) (S : Type) (_ : Finite S) (m : MultiTapePTM k Bool S), m.toNTM.Accepts []) ∧
    (∃ (k : ℕ) (S : Type) (_ : Finite S) (m : MultiTapePTM k Bool S), ¬m.toNTM.Accepts []) ∧
    (∃ w : List Bool, w.length = Nat.card (Action 0 Bool Unit) + extra ∧
      coin.toNTM.checkChoices encBits ([], w) = true) ∧
    (∃ coins : List Bool, coin.toNTM.checkChoices encBits ([], coins) = false) ∧
    ComputableInPolyTime
      (fun x : (α × List Bool) × Bool => if x.2 then ntm.checkChoices enc x.1 else false)
      (encProd (encProd enc encBits) encBool) encBool := by
  refine ⟨?_, ?_,
    (decides_coin.mem_iff_exists_checkChoices (a := []) (by simp)).mp (Set.mem_univ _),
    ?_, by fun_prop⟩
  · obtain ⟨k, S, hf, m, _, _, hdec, -⟩ :=
      exists_decidesInTime_of_verifier (enc := encBits) (p := 1) (A := Set.univ) polyTime_headD
        fun _ => ⟨fun _ => ⟨[true], by simp, rfl⟩, fun _ => trivial⟩
    exact ⟨k, S, hf, m, ((hdec []).2).mp trivial⟩
  · obtain ⟨k, S, hf, m, _, _, hdec, -⟩ :=
      exists_decidesInTime_of_verifier (enc := encBits) (p := 0) (A := ∅) polyTime_headD
        fun _ => by simp
    exact ⟨k, S, hf, m, fun h => ((hdec []).2).mpr h⟩
  · obtain ⟨p, -, hhalt, hout⟩ := exists_path_coin false []
    obtain ⟨coins, -, hcoins⟩ := MultiTapeNTM.ChoiceTable.exists_coins_runPath p.toRunPath
    have hsim :
        MultiTapeNTM.ChoiceTable.simCfg p.last = MultiTapeNTM.ChoiceTable.haltCfg p.last := by
      simp only [MultiTapeNTM.ChoiceTable.simCfg, show p.last.state = none from hhalt]
    refine ⟨coins, ?_⟩
    rw [MultiTapeNTM.checkChoices, decide_eq_false_iff_not]
    change ¬coin.toNTM.choiceTable.runClosedCoins coins [] = [true]
    rw [MultiTapePTM.runClosedCoins, MultiTapePTM.tapes_runClosedConfigFromCoins,
      ← MultiTapePTM.initCfg_toNTM, MultiTapeNTM.ChoiceTable.initCfg_choiceTable, ← p.head_eq,
      hcoins, hsim]
    simp [MultiTapeNTM.ChoiceTable.haltCfg, hout]

/-! ### Explicit-time verifier round-trip at linear time -/

private theorem computableInO_linear_unary (c : ℕ) :
    ComputableInOWithOutput (fun x : List Bool => c * x.length + c) encBits encUnary
      (fun x => x.length) (fun x => x.length) := by
  induction c with
  | zero => simpa using ComputableInOWithOutput.const (encIn := encBits) (encMid := encUnary) 0
  | succ c ih =>
    have hstep := ComputableInOWithOutput.lengthUnary.append
      (ComputableInOWithOutput.const (encIn := encBits) (encMid := encUnary) 1)
      (g := fun x : List Bool => x.length + 1) (encOut := encUnary)
      fun x => by simp [encUnary_apply, List.replicate_add]
    have h := ih.append hstep (g := fun x : List Bool => (c + 1) * x.length + (c + 1))
      (encOut := encUnary) fun x => by
        simp only [encUnary_apply, ← List.replicate_add]; congr 1; ring
    exact h.mono 3 (fun x => by simp only [encBits_apply]; omega)
      (fun x => by simp only [encBits_apply]; omega)

/-- Explicit-time verifier characterization round-trips at linear time and embeds linear `DTIME`. -/
example {A B : Set (List Bool)} (hA : A ∈ DTIME encBits fun n => n)
    (hB : B ∈ NTIME encBits fun n => n) :
    A ∈ NTIME encBits (fun n => n) ∧ B ∈ NTIME encBits (fun n => n) := by
  constructor
  · have hV :=
      (computableInO_indicator_of_mem_DTIME hA).comp (ComputableInOWithOutput.fst encBits encBits)
    have h := setOf_exists_mem_NTIME (ℓ := fun _ => 0) (t := fun n => n) (C := 6)
      (ComputableInOWithOutput.const (encIn := encBits) (encMid := encUnary) 0) hV fun x w hw => by
        simp only [List.length_eq_zero_iff] at hw; subst hw
        simp only [encBits_apply, encProd_apply, List.length_append, length_delimit,
          List.length_nil]
        omega
    have hset : {x : List Bool | ∃ w : List Bool, w.length = 0 ∧
        (indicator A ∘ Prod.fst) (x, w) = true} = A := by ext x; simp [indicator]
    rwa [hset] at h
  · obtain ⟨V, c, hV, hmem⟩ := exists_verifier_of_mem_NTIME hB
    have h := setOf_exists_mem_NTIME (ℓ := fun x : List Bool => c * x.length + c)
      (t := fun n => n) (C := c + 4) (computableInO_linear_unary c) hV fun x w hw => by
        simp only [encBits_apply, encProd_apply, List.length_append, length_delimit, hw]; nlinarith
    have hset : {x : List Bool | ∃ w : List Bool, w.length = c * x.length + c ∧
        V (x, w) = true} = B := by ext x; exact (hmem x _ le_rfl).symm
    rwa [hset] at h

end CslibFrontierTests.NondeterministicVerifiers
