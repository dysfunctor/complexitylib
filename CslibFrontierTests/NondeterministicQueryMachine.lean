/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner, Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.BranchReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.CallReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.DeterministicCall
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Foundations.Data.BitString.WordsOfLength

/-! # Nondeterministic query machine compiler and first-halting prefix tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.NondeterministicQueryMachine

open Turing Turing.MultiTapeTM

/-! ### Looping recognizers, input-dependent starts, and occurrence-sensitive replay -/

private def firstBit : NondeterministicQueryMachine (Fin 3) where
  init := 0
  query _ := 0
  next p := if p.1 = 0 ∧ p.2.1 = some true then 1 else 2
  halted q := q == 1
  accept q := q == 1

private theorem firstBit_run_ne_one (choices : List Bool) : firstBit.run [false] choices ≠ 1 := by
  have h (choices : List Bool) : firstBit.replay [false] choices 2 = 2 := by
    induction choices with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases choices with
  | nil => decide
  | cons _ choices =>
    change firstBit.replay [false] choices 2 ≠ 1
    rw [h]; decide

/-- Looping recognizer: accepts `[true]`, loops on `[false]` (no abstract clock), and still
compiles in logarithmic space. -/
example (t : ℕ) :
    firstBit.Accepts [true] ∧
    ¬firstBit.Accepts [false] ∧
    ¬firstBit.HaltsWithin [false] t ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM k Bool State) (c : ℕ),
      ntm.RecognizesInSpace encBits {input | firstBit.Accepts input}
        fun input => c * (Nat.log2 input.length + 1) :=
  ⟨⟨[false], rfl, rfl⟩,
    fun ⟨choices, hhalt, _⟩ => firstBit_run_ne_one choices (beq_iff_eq.mp hhalt),
    fun h =>
      firstBit_run_ne_one _ (beq_iff_eq.mp (h (List.replicate t false) List.length_replicate)),
    firstBit.exists_recognizesInSpace (enc := encBits) (encS := encFinite (Fin 3))
      (ComputableInSpaceWithOutput.of_finite _) (ComputableInSpaceWithOutput.of_finite _)
      (ComputableInSpaceWithOutput.of_finite _) (ComputableInSpaceWithOutput.of_finite _)
      (fun _ => firstBit.init) (A := {input | firstBit.Accepts input}) (fun _ => Iff.rfl)
      (fun input : List Bool => Nat.log2 input.length + 1) (fun _ => le_rfl)
      (ComputableInSpaceWithOutput.budget_const _)
      ⟨Nat.card (Fin 3), fun input choices =>
        (length_encFinite_lt (firstBit.run input choices)).le.trans
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩⟩

private def ownBit : NondeterministicQueryMachine Bool where
  init := false
  query _ := 0
  next p := p.1
  halted q := q
  accept q := q

private theorem ownBit_replay_false (choices : List Bool) :
    ownBit.replay (encBool false) choices false = false := by
  induction choices with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Input-dependent start state recognizes `{true}` in constant space and splits replays cleanly at
the finalizer boundary. -/
example :
    (ownBit.withInit true).Accepts (encBool true) ∧
    ¬(ownBit.withInit false).Accepts (encBool false) ∧
    (∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : MultiTapeNTM k Bool State) (c : ℕ),
      ntm.RecognizesInSpace encBool {true} fun _ => c * 1) ∧
    (∃ (R : NondeterministicQueryMachine.Routines ownBit id encBool (fun _ => 1)) (n : ℕ),
      let initial := R.machine.initCfg (encBool true)
      let boundary := wordsCfg (encBool true)
        (some (.finish R.F.q₀ : NondeterministicQueryMachine.Native.State R.SI R.SP R.SF))
        (R.boundary true false) []
      NondeterministicQueryMachine.Native.replayChoices R.I R.P R.F R.C initial
        (List.replicate n 0) = some ([], boundary) ∧
      ∀ (indices : List ℕ) (bits : List Bool)
        (final : Cfg R.k Bool (NondeterministicQueryMachine.Native.State R.SI R.SP R.SF)
          (encBool true)),
        final.Halted →
        NondeterministicQueryMachine.Native.replayChoices R.I R.P R.F R.C initial indices =
          some (bits, final) →
        ∃ rest, indices = List.replicate n 0 ++ rest ∧
          NondeterministicQueryMachine.Native.replayChoices R.I R.P R.F R.C boundary rest =
            some (bits, final)) := by
  refine ⟨⟨[], rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨choices, hhalt, -⟩
    rw [NondeterministicQueryMachine.run_withInit, ownBit_replay_false] at hhalt
    exact Bool.false_ne_true hhalt
  · refine ownBit.exists_recognizesInSpace (enc := encBool) (encS := encBool)
      (ComputableInSpaceWithOutput.of_finite _) (ComputableInSpaceWithOutput.of_finite _)
      (ComputableInSpaceWithOutput.of_finite _) (ComputableInSpaceWithOutput.of_finite _)
      id (A := {true}) (fun b => ?_) (fun _ => 1) (fun _ => by simp)
      ((ComputableInSpaceWithOutput.of_finite id).mono_le fun _ => by simp)
      ⟨1, fun _ _ => by simp⟩
    cases b
    · refine ⟨fun h => absurd h (by decide), fun ⟨choices, hhalt, _⟩ => ?_⟩
      change ownBit.replay (encBool false) choices false = true at hhalt
      rw [ownBit_replay_false] at hhalt; exact absurd hhalt Bool.false_ne_true
    · exact ⟨fun _ => ⟨[], rfl, rfl⟩, fun _ => rfl⟩
  · obtain ⟨R⟩ := ownBit.exists_routines (enc := encBool) (encS := encBool)
      (ComputableInSpaceWithOutput.of_finite _) (ComputableInSpaceWithOutput.of_finite _)
      (ComputableInSpaceWithOutput.of_finite _) (ComputableInSpaceWithOutput.of_finite _)
      id (fun _ => 1) (fun _ => by simp)
      ((ComputableInSpaceWithOutput.of_finite id).mono_le fun _ => by simp)
      ⟨1, fun _ _ => by simp⟩
    obtain ⟨n, hprefix, hfactor⟩ := R.init_replay true
    exact ⟨R, n, hprefix, fun indices bits final hhalt hr =>
      (hfactor indices bits final hhalt).mp hr⟩

private def twoPass : NondeterministicQueryMachine (Fin 3) where
  init := 0
  query _ := 0
  next p := if p.1 = 0 then 1 else 2
  halted q := q == 2
  accept q := q == 2

open NondeterministicQueryMachine in
/-- Occurrence-sensitive native replay: unique traces per choice pair, no post-halt padding,
empty-choice `acceptCount = 1` for `ownBit`, and `acceptCount = 4` for `twoPass`. -/
example (R1 : Routines firstBit (fun _ => 0) encBits (fun a => Nat.log2 a.length + 1))
    (R2 : Routines twoPass (fun _ => 0) encBits (fun a => Nat.log2 a.length + 1))
    (R0 : Routines ownBit id encBool (fun _ => 1))
    (input : List Bool) (b c : Bool)
    {indices : List ℕ} {final : Cfg R1.k Bool (Native.State R1.SI R1.SP R1.SF) [true]}
    (hr : Native.replayChoices R1.I R1.P R1.F R1.C (R1.machine.initCfg [true]) indices =
      some ([false, true], final))
    {fuel : ℕ} (hclock : R2.machine.RunsInTime input fuel) :
    (∃! idx, ∃ fin, Native.replayChoices R2.I R2.P R2.F R2.C
      (R2.machine.initCfg input) idx = some ([b, c], fin) ∧ fin.Halted) ∧
    ¬final.Halted ∧
    (∃ f0, (Native.countingMachine R0.I R0.P R0.F R0.C).acceptCount f0
      (R0.machine.initCfg (encBool true)) = 1) ∧
    (Native.countingMachine R2.I R2.P R2.F R2.C).acceptCount fuel
      (R2.machine.initCfg input) = 4 := by
  refine ⟨(R2.existsUnique_replay_iff input [b, c]).mpr ⟨rfl, fun n hn => by
      have hn' : n < 2 := hn
      interval_cases n <;> rfl⟩,
    fun hhalt => Bool.noConfusion ((R1.replay_correct [true] hr hhalt).1.2 1 (by decide)),
    ?_, ?_⟩
  · have hhalt : (ownBit.withInit true).HaltsWithin (encBool true) 0 := fun choices hlength => by
      obtain rfl := List.length_eq_zero_iff.mp hlength
      rfl
    obtain ⟨f0, hc0⟩ := R0.exists_runsInTime true hhalt
    refine ⟨f0, (R0.acceptCount_eq_one_iff true hc0).mpr ?_⟩
    have hnil := fun bits => ownBit.firstHalting_iff_nil_of_halted (encBool true) bits true rfl
    exact ⟨[], ⟨(hnil []).mpr rfl, rfl⟩, fun bits h => (hnil bits).mp h.1⟩
  · have hatTwo (bits : List Bool) (h : bits.length = 2) : twoPass.replay input bits 0 = 2 := by
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp h
      rfl
    have hlive (bits : List Bool) (h : bits.length < 2) :
        twoPass.halted (twoPass.replay input bits 0) = false := by
      cases bits with
      | nil => rfl
      | cons _ tail =>
        have hlen : tail.length = 0 := by
          simp only [List.length_cons] at h
          omega
        obtain rfl := List.length_eq_zero_iff.mp hlen
        rfl
    have hset :
        {bits : List Bool | twoPass.FirstHalting input bits 0 ∧
          twoPass.accept (twoPass.replay input bits 0) = true} =
        {bits : List Bool | bits.length = 2} := by
      ext bits
      simp only [Set.mem_ofPred_eq, FirstHalting]
      constructor
      · rintro ⟨⟨hh, hp⟩, _⟩
        have hlo : 2 ≤ bits.length := by
          by_contra! h
          rw [hlive bits h] at hh
          cases hh
        have hhi : bits.length ≤ 2 := by
          by_contra! h
          have hs := hp 2 h
          rw [hatTwo _ (List.length_take_of_le hlo)] at hs
          cases hs
        exact le_antisymm hhi hlo
      · intro h
        rw [hatTwo bits h]
        refine ⟨⟨rfl, fun n hn => hlive _ ?_⟩, rfl⟩
        rw [List.length_take_of_le hn.le, ← h]
        exact hn
    have hcount := R2.acceptCount_eq_encard_firstHalting input hclock
    rw [encBits_apply, hset, Cslib.BitString.encard_setOf_length_eq] at hcount
    exact_mod_cast hcount

/-! ### First-halting prefixes and deterministic call rejection -/

private def chooseVerdict : NondeterministicQueryMachine (Option Bool) where
  init := none
  query _ := 0
  next := fun ⟨_, _, choice⟩ => some choice
  halted := Option.isSome
  accept := (·.getD false)

private def readVerdict : QueryMachine (Option Bool) where
  init := none
  query _ := 0
  next := fun (_, read) => some (read.getD true)
  halted := Option.isSome
  emit _ := []
  finish _ := []

/-- Unique first-halting prefix strips padding, initially halted starts need empty choices, and
`withRejectingChoice` rejects true selectors. -/
example :
    (∃ first : List Bool, first = [true] ∧ chooseVerdict.replay [] first none = some true) ∧
    (∃ choices : List Bool, choices = [] ∧
      (chooseVerdict.withInit (some true)).accept
        ((chooseVerdict.withInit (some true)).run [] choices) = true) ∧
    (let M := readVerdict.withRejectingChoice
     M.FirstHalting [false] [false] (some none) ∧
     (M.replay [false] [false] (some none)).join = some false ∧
     ¬(M.FirstHalting [false] [true] (some none) ∧
       (M.replay [false] [true] (some none)).isSome)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨first, ⟨_, _, hstate⟩, huniq⟩ :=
      chooseVerdict.existsUnique_firstHalting_prefix [] (s := none) (choices := [true, false]) rfl
    have hone : [true] <+: [true, false] ∧ chooseVerdict.FirstHalting [] [true] none ∧
        chooseVerdict.replay [] [true] none = chooseVerdict.replay [] [true, false] none :=
      ⟨⟨[false], rfl⟩, ⟨rfl, fun n hn => by obtain rfl := Nat.lt_one_iff.mp hn; rfl⟩, rfl⟩
    exact ⟨first, (huniq _ hone).symm, hstate⟩
  · have haccept : (chooseVerdict.withInit (some true)).Accepts [] := ⟨[false], rfl, rfl⟩
    obtain ⟨choices, hfirst, hv⟩ :=
      ((chooseVerdict.withInit (some true)).accepts_iff_exists_firstHalting []).mp haccept
    refine ⟨choices, ?_, hv⟩
    by_contra hne
    exact Bool.noConfusion (hfirst.2 0 (List.length_pos_iff.mpr hne))
  · have hbefore (i : ℕ) (hi : i < 1) :
        readVerdict.halted (readVerdict.runFrom [false] none i) = false := by
      obtain rfl := Nat.lt_one_iff.mp hi; rfl
    have hcanon := readVerdict.withRejectingChoice_firstHalting_iff [false] none 1 hbefore rfl
    refine ⟨((hcanon [false]).mpr rfl).1, ?_, fun h => by simpa using (hcanon [true]).mp h⟩
    change (readVerdict.withRejectingChoice.replay [false] (List.replicate 1 false)
      (some none)).join = some false
    rw [readVerdict.withRejectingChoice_replay_false]; rfl

end CslibFrontierTests.NondeterministicQueryMachine
