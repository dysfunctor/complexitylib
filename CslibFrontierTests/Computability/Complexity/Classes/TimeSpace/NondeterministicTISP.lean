/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.NondeterministicTISP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming

/-!
# Tests and non-vacuity witnesses for `NondeterministicTISP`

Verifies:
1. Concrete non-vacuous language membership across `TISP`, `NTISP`, `coNTISP`, `NTIME`, `NSPACE`,
   `coNSPACE`, and `DSPACE` (via `NTISP_subset_DSPACE_mul_log` and `coNTISP_subset_DSPACE_mul_log`).
2. A genuine 2-branch nondeterministic decider (`guessAndCheckFirstBitNTM`) exercising
   `mem_NTISP_iff` and `NTISP_subset_DSPACE_mul_log` across the `module` boundary.
3. Concrete `k = 3` instantiation of `NTISP_poly_sublinear_ssubset_DSPACE_id` and
   `coNTISP_poly_sublinear_ssubset_DSPACE_id`, together with the explicit strict separation chain
   `TISP ⊆ NTISP ⊂ DSPACE encBits id` and existence of a separating bit-string language.
-/

set_option linter.privateModule false

namespace Cslib.Complexity.NondeterministicTISPTests

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### 1. Concrete non-vacuous parity language in `TISP`, `NTISP`, `coNTISP`, and `DSPACE` -/

private def parityBits (word : List Bool) : Bool :=
  word.foldl (fun b x => b ^^ x) false

private def oddOnesLang : Set (List Bool) :=
  {word | parityBits word = true}

example : [true, false, true, true] ∈ oddOnesLang := by
  simp [oddOnesLang, parityBits]

example : [true, true] ∉ oddOnesLang := by
  simp [oddOnesLang, parityBits]

private theorem oddOnesLang_mem_TISP : oddOnesLang ∈ TISP encBits id (fun _ => 1) :=
  setOf_mem_TISP_of_computableInO
    (ComputableInOWithOutput.foldl_bits_finite encBool (fun b x => b ^^ x) false)
    (fun _ => le_rfl) (fun _ => Nat.zero_le 1)

private theorem oddOnesLang_mem_NTISP : oddOnesLang ∈ NTISP encBits id (fun _ => 1) :=
  TISP_subset_NTISP oddOnesLang_mem_TISP

private theorem oddOnesLang_mem_coNTISP : oddOnesLang ∈ coNTISP encBits id (fun _ => 1) :=
  TISP_subset_coNTISP oddOnesLang_mem_TISP

example : oddOnesLangᶜ ∈ coNTISP encBits id (fun _ => 1) :=
  compl_mem_coNTISP_iff.mpr oddOnesLang_mem_NTISP

example : oddOnesLang ∈ NTIME encBits id :=
  NTISP_subset_NTIME oddOnesLang_mem_NTISP

example : oddOnesLang ∈ NSPACE encBits (fun _ => 1) :=
  NTISP_subset_NSPACE oddOnesLang_mem_NTISP

example : oddOnesLang ∈ coNSPACE encBits (fun _ => 1) :=
  coNTISP_subset_coNSPACE oddOnesLang_mem_coNTISP

example : oddOnesLang ∈
    DSPACE encBits (fun n => (1 + Nat.log2 n + 1) * (Nat.log2 n + 1)) :=
  NTISP_subset_DSPACE_mul_log oddOnesLang_mem_NTISP

example : oddOnesLang ∈
    DSPACE encBits (fun n => (1 + Nat.log2 n + 1) * (Nat.log2 n + 1)) :=
  coNTISP_subset_DSPACE_mul_log oddOnesLang_mem_coNTISP

example : NTISP encBits (fun n => (n + 1) ^ 2) (fun n => (n + 1) ^ 2) =
    NTIME encBits (fun n => (n + 1) ^ 2) :=
  NTISP_self_eq_NTIME

/-! ### 2. Concrete genuine 2-branch nondeterministic decider witness -/

/-- A 0-work-tape nondeterministic machine that guesses a bit `b : Bool` on its first step, halts
immediately, and accepts iff `b = true` and the first input symbol is `some true`. -/
private def guessAndCheckFirstBitNTM : MultiTapeNTM 0 Bool Bool where
  q₀ := true
  Tr q inp _ act :=
    q = true ∧ ∃ b : Bool,
      act = { state := none
              output := some (b && inp.getD false)
              inputTape := .zero
              workTapes := Fin.elim0 }

private def startsWithTrueLang : Set (List Bool) :=
  {w | w.head? = some true}

example : [true, false] ∈ startsWithTrueLang := rfl

example : [false, true] ∉ startsWithTrueLang := by simp [startsWithTrueLang]

private theorem guessAndCheckFirstBitNTM_decides :
    guessAndCheckFirstBitNTM.DecidesInTimeAndSpace encBits startsWithTrueLang
      (fun _ => 1) (fun _ => 0) := by
  intro w
  have htime : guessAndCheckFirstBitNTM.RunsInTime w 1 := by
    refine MultiTapeNTM.runsInTime_one_of_forall_step_initCfg fun c hc => ?_
    simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init, guessAndCheckFirstBitNTM] at hc
    obtain ⟨act, ⟨-, _, rfl⟩, rfl⟩ := hc
    rfl
  have hspace : guessAndCheckFirstBitNTM.RunsInSpace w 0 :=
    htime.runsInSpace.mono (by omega)
  refine ⟨htime, hspace, ?_⟩
  simp only [encBits_apply]
  rw [MultiTapeNTM.accepts_iff_exists_time_eq htime]
  constructor
  · intro hw
    have hhead : (guessAndCheckFirstBitNTM.initCfg w).inputSymbol = some true := by
      cases w with
      | nil => simp [startsWithTrueLang] at hw
      | cons b rest =>
        change (b :: rest).head? = some true at hw
        simp only [List.head?_cons, Option.some.injEq] at hw
        subst hw
        rfl
    let act : Action 0 Bool Bool :=
      { state := none, output := some true, inputTape := .zero, workTapes := Fin.elim0 }
    have hinit_state : (guessAndCheckFirstBitNTM.initCfg w).state = some true := rfl
    have hstep : guessAndCheckFirstBitNTM.Step (guessAndCheckFirstBitNTM.initCfg w)
        (act.apply (guessAndCheckFirstBitNTM.initCfg w)) := by
      rw [MultiTapeNTM.Step, hinit_state]
      refine ⟨act, ⟨rfl, true, ?_⟩, rfl⟩
      rw [hhead]
      rfl
    let p₀ : guessAndCheckFirstBitNTM.ComputationPath w :=
      ⟨RelSeries.singleton _ (guessAndCheckFirstBitNTM.initCfg w), rfl⟩
    obtain ⟨q, hq_time, hq_last⟩ := p₀.exists_snoc hstep
    exact ⟨q, hq_time, by rw [hq_last]; rfl⟩
  · rintro ⟨p, hp_time, hp_out⟩
    have hlen : p.toRunPath.length = 1 := hp_time
    have hstep : guessAndCheckFirstBitNTM.Step (p.toRunPath ⟨0, by omega⟩)
        (p.toRunPath ⟨1, by omega⟩) := p.toRunPath.step ⟨0, by omega⟩
    have hhead_eq : p.toRunPath ⟨0, by omega⟩ = guessAndCheckFirstBitNTM.initCfg w := p.head_eq
    have hlast_eq : p.toRunPath ⟨1, by omega⟩ = p.last := by
      change p.toRunPath ⟨1, _⟩ = p.toRunPath (Fin.last _)
      congr 1
      ext
      simpa using hlen.symm
    rw [hhead_eq, hlast_eq] at hstep
    simp only [MultiTapeNTM.Step, MultiTapeNTM.initCfg, Cfg.init] at hstep
    obtain ⟨act, ⟨-, b, rfl⟩, hlast⟩ := hstep
    rw [hlast] at hp_out
    change [b && (guessAndCheckFirstBitNTM.initCfg w).inputSymbol.getD false] = [true] at hp_out
    have htrue : b = true ∧ (guessAndCheckFirstBitNTM.initCfg w).inputSymbol.getD false = true := by
      simpa [Bool.and_eq_true] using List.head_eq_of_cons_eq hp_out
    cases w with
    | nil =>
      have : (guessAndCheckFirstBitNTM.initCfg []).inputSymbol = none := rfl
      rw [this] at htrue
      simp at htrue
    | cons x xs =>
      have : (guessAndCheckFirstBitNTM.initCfg (x :: xs)).inputSymbol = some x := rfl
      rw [this] at htrue
      simpa [startsWithTrueLang] using htrue.2

private theorem startsWithTrueLang_mem_NTISP :
    startsWithTrueLang ∈ NTISP encBits (fun _ => 1) (fun _ => 0) :=
  mem_NTISP_iff.mpr ⟨0, Bool, inferInstance, guessAndCheckFirstBitNTM, 1, 0,
    guessAndCheckFirstBitNTM_decides.mono (fun _ => by omega) (fun _ => by omega)⟩

example : startsWithTrueLang ∈
    DSPACE encBits (fun n => (0 + Nat.log2 n + 1) * (Nat.log2 1 + 1)) :=
  NTISP_subset_DSPACE_mul_log startsWithTrueLang_mem_NTISP

/-! ### 3. Concrete `k = 3` instantiation of unconditional strict separation `⊂ DSPACE(n)` -/

example :
    NTISP encBits (fun n => (n + 1) ^ 3) (fun n => n / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits id :=
  NTISP_poly_sublinear_ssubset_DSPACE_id 3

example :
    coNTISP encBits (fun n => (n + 1) ^ 3) (fun n => n / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits id :=
  coNTISP_poly_sublinear_ssubset_DSPACE_id 3

/-- Explicit `TISP ⊆ NTISP ⊂ DSPACE(n)` separation chain and existence of a hard language in
`DSPACE encBits id` outside both `NTISP` and `TISP` at `t(n) = (n + 1) ^ 3`,
`s(n) = n / (log₂ n + 1) ^ 2`. -/
example :
    TISP encBits (fun n => (n + 1) ^ 3) (fun n => n / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits id ∧
    ∃ L : Set (List Bool), L ∈ DSPACE encBits id ∧
      L ∉ NTISP encBits (fun n => (n + 1) ^ 3) (fun n => n / (Nat.log2 n + 1) ^ 2) ∧
      L ∉ TISP encBits (fun n => (n + 1) ^ 3) (fun n => n / (Nat.log2 n + 1) ^ 2) := by
  have hstrict := NTISP_poly_sublinear_ssubset_DSPACE_id 3
  have htisp_strict :
      TISP encBits (fun n => (n + 1) ^ 3) (fun n => n / (Nat.log2 n + 1) ^ 2) ⊂
        DSPACE encBits id := TISP_subset_NTISP.trans_ssubset hstrict
  obtain ⟨L, hL_in, hL_not⟩ := Set.exists_of_ssubset hstrict
  exact ⟨htisp_strict, L, hL_in, hL_not, fun hL_tisp => hL_not (TISP_subset_NTISP hL_tisp)⟩

end Cslib.Complexity.NondeterministicTISPTests
