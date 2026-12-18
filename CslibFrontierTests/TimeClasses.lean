/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Classes.FunctionTime
import CslibFrontier.Computability.Complexity.Classes.Hierarchy
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Polynomial
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Translational
import CslibFrontier.Computability.Complexity.Classes.SharpP.Time
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Slowdown
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WindowedSpeedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import Mathlib.Tactic.FinCases

/-! Concrete function-time, terminal-path-counting, time-hierarchy, time-space, and translational
hierarchy tests. -/

set_option linter.privateModule false

namespace CslibFrontierTests.TimeClasses

section FunctionAndCountingTime

open Cslib.Complexity _root_.Turing _root_.Turing.MultiTapeTM

example : (id : List Bool → List Bool) ∈ FTIME encBits encBits (fun n => n + 1) :=
  FTIME.of_computableInTimeAndSpace (s := fun _ => 0) computableInTimeAndSpace_id

example : (fun _ : List Bool => 2) ∈ FTIME encBits encNat (fun _ => 1) := by
  obtain ⟨c, h⟩ := computableInTimeAndSpace_of_const (encIn := encBits) (encOut := encNat) 2
  refine ⟨0, c, fun _ => 0, ?_⟩
  simpa only [Nat.zero_mul, Nat.zero_add, Function.const_def] using h

private def stop (bit : Bool) : MultiTapeMachine.Action 0 Bool Unit Empty :=
  .step { inputTape := 0, workTapes := Fin.elim0, output := some bit, state := none }
    Empty.elim Empty.elim

private def singleton (bit : Bool) : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ := [stop bit]

private def double : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ := [stop true, stop true]

private def stuck : MultiTapeCTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ := []

private theorem singleton_halts (bit : Bool) (input : List Bool) :
    (singleton bit).HaltsWithin 1 (Cfg.init (singleton bit).initial input) := by
  apply MultiTapeCTM.HaltsWithin.step (by exact List.cons_ne_nil _ _)
  intro index; fin_cases index; exact .halt rfl

private theorem double_halts (input : List Bool) :
    double.HaltsWithin 1 (Cfg.init double.initial input) := by
  apply MultiTapeCTM.HaltsWithin.step (by exact List.cons_ne_nil _ _)
  intro index; fin_cases index <;> exact .halt rfl

private theorem singleton_count (bit : Bool) (input : List Bool) :
    (singleton bit).acceptCount 1 (Cfg.init (singleton bit).initial input) =
      if bit then 1 else 0 := by
  change (singleton bit).branchCount (· == [true]) _ _ = _
  rw [(singleton_halts bit input).branchCount_eq_countP,
    MultiTapeCTM.runList_succ _ _ 0 () rfl]
  cases bit <;>
    simp [MultiTapeCTM.actions, singleton, stop, MultiTapeMachine.Action.emptyOracleEquiv,
      Turing.Action.apply, Cfg.init]

private theorem double_count (input : List Bool) :
    double.acceptCount 1 (Cfg.init double.initial input) = 2 := by
  change double.branchCount (· == [true]) _ _ = 2
  rw [(double_halts input).branchCount_eq_countP,
    MultiTapeCTM.runList_succ _ _ 0 () rfl]
  simp [MultiTapeCTM.actions, double, stop, MultiTapeMachine.Action.emptyOracleEquiv,
    Turing.Action.apply, Cfg.init]

example (t : ℕ → ℕ) :
    (fun _ : List Bool => 0) ∈ SharpTIME encBits t ∧
    (fun _ : List Bool => 1) ∈ SharpTIME encBits t ∧
    (fun _ : List Bool => 2) ∈ SharpTIME encBits t := by
  refine ⟨⟨0, 1, 0, Unit, inferInstance, singleton false, fun _ _ _ => List.cons_ne_nil _ _,
      fun input => ⟨by simpa only [Nat.zero_mul, Nat.zero_add] using singleton_halts false _,
        by simpa only [Nat.zero_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] using
          singleton_count false _⟩⟩,
    ⟨0, 1, 0, Unit, inferInstance, singleton true, fun _ _ _ => List.cons_ne_nil _ _,
      fun input => ⟨by simpa only [Nat.zero_mul, Nat.zero_add] using singleton_halts true _,
        by simpa only [Nat.zero_mul, Nat.zero_add, ↓reduceIte] using singleton_count true _⟩⟩,
    ⟨0, 1, 0, Unit, inferInstance, double, fun _ _ _ => List.cons_ne_nil _ _,
      fun input => ⟨by simpa only [Nat.zero_mul, Nat.zero_add] using double_halts _,
        by simpa only [Nat.zero_mul, Nat.zero_add] using double_count _⟩⟩⟩

example (input : List Bool) :
    double.acceptCount 7 (Cfg.init double.initial input) = 2 ∧
    ¬ stuck.HaltsWithin 7 (Cfg.init stuck.initial input) := by
  refine ⟨?_, fun h => by cases h with | halt hh => cases hh | step hn _ => exact hn rfl⟩
  change double.branchCount (· == [true]) 7 (Cfg.init double.initial input) = 2
  rw [(double_halts input).branchCount_eq (by decide)]
  exact double_count input

end FunctionAndCountingTime

section HierarchyAndReductions

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Filter

example (l : List (List Bool)) :
    frames (delimit [false] ++ delimit []) = [[false], []] ∧
    frames [true, true] = [[true]] ∧
    frames (encList encBits l) = l ∧
    (decodeDesc (undelimit (delimit (eDesc ⟨2, 3, []⟩) ++ [true, false]))).q₀ = 3 :=
  ⟨by rw [frames_delimit_append, ← List.append_nil (delimit []), frames_delimit_append, frames_nil],
   by rw [frames_of_ne_nil (by simp)]; simp [undelimit, dropDelimited],
   (frames_encList encBits l).trans (List.map_id l),
   by rw [decodeDesc_undelimit_delimit_append]⟩

example : decodeDesc [] = ⟨0, 0, []⟩ ∧ decodeDesc [true] = ⟨0, 0, []⟩ ∧
    decodeDesc [false, true, true] = ⟨0, 1, []⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [decodeDesc, descDecoder, Decoder.map, Decoder.pair, Decoder.list, Decoder.unary,
      undelimit, dropDelimited]

example : ComputableInPolyTime (fun w : List Bool => (decodeDesc w, delimit w)) encBits
    (encProd eDesc encBits) := by fun_prop

example : (encNat (2 ^ 5)).length = 6 := by rw [encNat_two_pow]; decide

private def answer (b : Bool) : MultiTapeTM 0 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some b, state := none }

private def unitNum : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => rfl⟩

private theorem runFrom_answer (b : Bool) (x : List Bool) {t : ℕ} (ht : 1 ≤ t) :
    ((answer b).runFrom ((answer b).initCfg x) t).Halted ∧
      ((answer b).runFrom ((answer b).initCfg x) t).output = [b] := by
  have h1 : ((answer b).runFrom ((answer b).initCfg x) 1).state = none ∧
      ((answer b).runFrom ((answer b).initCfg x) 1).output = [b] := by
    change ((answer b).step _).state = none ∧ ((answer b).step _).output = [b]
    rw [MultiTapeTM.step_of_state (q := ()) rfl]
    simp [answer, Action.apply]
  rw [MultiTapeTM.runFrom_eq_of_halt _ _ ht h1.1]
  exact h1

example (b : Bool) (pad : List Bool) :
    diagonal (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad) = !b := by
  obtain ⟨hhalt, hout⟩ := runFrom_answer b (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad)
    (t := 2 ^ (delimit (eDesc (desc unitNum eBit (answer b))) ++ pad).length) Nat.one_le_two_pow
  exact diagonal_desc unitNum (answer b) pad hhalt hout

example : (fun n : ℕ => List.replicate n true) ⁻¹' {x | diagonal x = true} ∈ EXP encUnary := by
  obtain ⟨k, hk⟩ := mem_EXP_iff.mp setOf_diagonal_mem_EXP
  refine mem_EXP_iff.mpr ⟨k + 1, preimage_mem_DTIME (C := 2) hk
    ((ComputableInOWithOutput.of_linear (.of_eq fun _ => rfl))) fun n => ?_⟩
  simp only [encUnary_apply, encBits_apply, List.length_replicate]
  have h₁ : n < 2 ^ n ^ (k + 1) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by omega) n))
  have h₂ : 2 ^ n ^ k ≤ 2 ^ n ^ (k + 1) + 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases k with _ | k <;> simp
    · exact (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hn (Nat.le_succ k))).trans
        (Nat.le_add_right _ _)
  omega

example : iterSqrtLog 0 1024 = 11 ∧ iterSqrtLog 1 1024 = 4 ∧ iterSqrtLog 2 1024 = 3 := by
  have h0 : iterSqrtLog 0 1024 = 11 := by
    rw [iterSqrtLog_zero, show 1024 = 2 ^ 10 by norm_num, Nat.log_pow (by norm_num)]
  have h1 : iterSqrtLog 1 1024 = 4 := by
    rw [iterSqrtLog_succ, h0, ← Nat.eq_sqrt.2 (show 3 * 3 ≤ 11 ∧ 11 < 4 * 4 by norm_num)]
  refine ⟨h0, h1, ?_⟩
  rw [iterSqrtLog_succ, h1, ← Nat.eq_sqrt.2 (show 2 * 2 ≤ 4 ∧ 4 < 3 * 3 by norm_num)]

example : DTIME encBits (fun n => n ^ 2) ⊂ DTIME encBits (fun n => n ^ 2 * (Nat.log 2 n + 1)) ∧
    DTIME encBits (fun n => 2 ^ n) ⊂ DTIME encBits (fun n => 2 ^ n * (Nat.sqrt n + 1)) := by
  refine ⟨DTIME_pow_ssubset_DTIME_of_pow_mul_log_rpow_le (by norm_num) one_pos ?_,
    DTIME_two_pow_ssubset_DTIME_of_two_pow_mul_rpow_le (by norm_num : (0 : ℝ) < 1 / 2)
      (Eventually.of_forall fun n => by
        push_cast
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
        exact ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩)⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.rpow_one]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hlog := Real.log_lt_log hpos hlt
  rw [Real.log_pow] at hlog
  have h2 : Real.log 2 < 1 := Real.log_two_lt_one
  have h0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  push_cast at hlog
  nlinarith

end HierarchyAndReductions

section TimeSpace

open Cslib.Complexity _root_.Turing _root_.Turing.MultiTapeTM

private def oddOnes (word : List Bool) : Bool := word.foldl (fun b x => b ^^ x) false

example : oddOnes [true, false, true, true] = true ∧ oddOnes [true, true] = false := by decide

private theorem oddOnes_mem_TISP : {w | oddOnes w = true} ∈ TISP encBits id fun _ => 0 :=
  setOf_mem_TISP_of_computableInO
    (ComputableInOWithOutput.foldl_bits_finite encBool (fun b x => b ^^ x) false)
    (fun _ => le_rfl) fun _ => le_rfl

example : {w | oddOnes w = true} ∈ SigmaP 2 encBits ∧
    {w | oddOnes w = true} ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ 8) ∧
    ∃ A ∈ DTIME encBits (fun n => (n + 1) ^ 2),
      A ∉ TISP encBits (fun n => n + 1) fun n => n + 1 := by
  have hsig : {w | oddOnes w = true} ∈ SigmaTwoTIME encBits id :=
    NTIME_subset_SigmaTwoTIME (DTIME_subset_NTIME (TISP_subset_DTIME oddOnes_mem_TISP))
  obtain ⟨-, hnot⟩ := DTIME_succ_pow_ssubset_DTIME_succ_pow (a := 1) (b := 2) le_rfl one_lt_two
  obtain ⟨A, hA, hA'⟩ := Set.not_subset.mp hnot
  exact ⟨mem_SigmaP_two_iff_exists_mem_SigmaTwoTIME.mpr
      ⟨1, SigmaTwoTIME_mono (fun n => by simp) hsig⟩,
    TISP_pow_twelve_subset_SigmaTwoTIME
      (TISP_mono (fun n => (Nat.le_succ n).trans (Nat.le_self_pow (by decide) _))
        (fun _ => Nat.zero_le _) oddOnes_mem_TISP),
    ⟨A, hA, fun h => hA' (by simpa using TISP_subset_DTIME h)⟩⟩

example {t' s : ℕ → ℕ} {C : ℕ} (hN : NTIME encBits id ⊆ TISP encBits t' s)
    (ht' : ∀ m, t' m ^ 5 ≤ C * (m + 1) ^ 6) :
    SigmaTwoTIME encBits (fun n => (n + 1) ^ 40) ⊆ NTIME encBits (fun n => (n + 1) ^ 48) :=
  SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow (hN.trans TISP_subset_DTIME) ht' (by omega)
    (by omega) (by omega) (by omega)

end TimeSpace

end CslibFrontierTests.TimeClasses
