/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.Unambiguous
public import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix.Trace

/-!
# Unambiguous space equals nondeterministic space without constructibility

This module proves `NSPACE(s) = USPACE(s)` for every space bound `s : ℕ → ℕ` satisfying
`∀ n, Nat.log2 n ≤ s n`, without assuming space-constructibility of `s`, for native multi-tape
Turing machines and arbitrary injective binary instance encodings.

Naive lifting of Immerman–Szelepcsényi's nondeterministic radix-doubling search fails inside
`USPACE`, because multiple overflow witnesses at each round multiply accepting occurrence counts
across rounds. Instead, an internal radix-doubling scheduler augments the layered configuration
graph with a 1-bit sink selector (overflow vs accepting) and runs Hoza's Justesen seed scheduler
[Hoza2026NLUL] on each radix round `roundRadix State n j` in overflow mode first. Every failing
branch rejects immediately without advancing the radix, while a unique first-halting choice trace
determines whether the current radix is closed, advancing `B ↦ 4 * B` on overflow and switching to
accept mode at the least closed round `jStar`.

## Main results

* `Cslib.Complexity.mem_USPACE_of_recognizesInSpace`: every possibly non-halting recognizer in
  space `O(s)` yields an all-branches-halting unambiguous decider in `USPACE enc s`.
* `Cslib.Complexity.NSPACE_eq_USPACE`: `NSPACE enc s = USPACE enc s` for all `s ≥ log₂ n`.
* `Cslib.Complexity.compl_mem_USPACE`: closure of `USPACE enc s` under complement.

## Implementation notes

The internal proof is split into five submodules under
`CslibFrontier/Computability/Complexity/Classes/Space/UnambiguousRadix/` (imported privately so
this umbrella preserves a minimal three-theorem public API):

* `Machine`: mode-parameterized layered queries, Hoza seed-scheduler stack, outer radix-doubling
  scheduler `unambiguousRadixScheduler`, clocks, coefficients, and linear-space certificates.
* `GraphSemantics`: mode-parameterized `STCONInstance` semantics, subdivision indexing and
  weighted-callback agreement, and round-`j` bit-length bounds.
* `DoubleCounting`: edge-callback rejecting-choice, retained membership-tally, and dispatched
  round-callback uniqueness, correctness, and bounds.
* `SingleRound`: retained source-round, source-loop, and Justesen seed-scheduler correctness,
  clock, space, and trace-uniqueness specification.
* `Trace`: outer reachability invariant, halting clock, state-length bound, and exact trace
  uniqueness through `leastClosedRound`.

## References

* [W. M. Hoza, *NL = UL*, Theorem 1.1][Hoza2026NLUL]
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*, Theorem 1][Immerman1988]
* [K. Reinhardt and E. Allender, *Making Nondeterminism Unambiguous*][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapeNTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib.Complexity.UnambiguousRadix

/-- **Recognizer-to-unambiguous-decider lifting without space-constructibility:**
Every problem recognized by a (possibly non-halting) native `MultiTapeNTM` within space
`c₁ * s n + c₂`, for any `s` with `∀ n, Nat.log2 n ≤ s n` (constructible or not),
belongs to `USPACE enc s` with an all-branches-halting native `MultiTapeCTM`. -/
theorem mem_USPACE_of_recognizesInSpace
    {α : Type} {enc : α ↪ List Bool} {A : Set α} {s : ℕ → ℕ}
    (hs : ∀ n, Nat.log2 n ≤ s n) {k c₁ c₂ : ℕ} {State : Type} [Finite State]
    {ntm : MultiTapeNTM k Bool State}
    (h : ntm.RecognizesInSpace enc A fun a => c₁ * s (enc a).length + c₂) :
    A ∈ USPACE enc s := by
  classical
  let : Fintype State := Fintype.ofFinite State
  let M := unambiguousRadixScheduler ntm
  let J₀ : α → ℕ := fun a => 4 * (c₁ * s (enc a).length + c₂) + 1
  -- Step 1: bound the least closed round by `J₀ a` and bound all reachable state lengths by `O(S)`.
  have hJ₀ (a : α) :
      Turing.InductiveCounting.Closed ntm (roundRadix State (enc a).length (J₀ a)) (enc a) :=
    (Turing.InductiveCounting.closed_iff_fits (card_lt_roundRadix _ _)).mpr fun _ hv =>
      fits_roundRadix_of_runsInSpace (h a).1 le_rfl hv
  let S : α → ℕ := fun a => s (enc a).length + 1
  obtain ⟨hq, hnext, hhalt, hacc⟩ := unambiguousRadixScheduler_parts_inSpace ntm
  obtain ⟨C, hexact⟩ := unambiguousRadixScheduler_exact_trace ntm
  have hlog : ∀ a, Nat.log2 (enc a).length + 1 ≤ S a := fun a =>
    Nat.add_le_add_right (hs (enc a).length) 1
  have hsize : ∃ c, ∀ a choices,
      (encUnambiguousRadixState ((M.withInit M.init).run (enc a) choices)).length ≤ c * S a := by
    refine ⟨C * (4 * c₁ + 4 * c₂ + 3), fun a choices => ?_⟩
    have hex := hexact (enc a) (hJ₀ a)
    have hjle : leastClosedRound ntm (enc a) (hJ₀ a) ≤ J₀ a :=
      leastClosedRound_le ntm (enc a) (hJ₀ a)
    have hprefix : (encUnambiguousRadixState (M.run (enc a) choices)).length ≤
        C * (leastClosedRound ntm (enc a) (hJ₀ a) + Nat.log2 (enc a).length + 1) :=
      hex.length_run_le choices
    have hlogA : Nat.log2 (enc a).length ≤ s (enc a).length := hs (enc a).length
    have hsum : leastClosedRound ntm (enc a) (hJ₀ a) + Nat.log2 (enc a).length + 1 ≤
        (4 * c₁ + 4 * c₂ + 3) * S a := by
      dsimp only [J₀, S] at hjle ⊢
      have h1 : 4 * (c₁ * s (enc a).length + c₂) + 1 + s (enc a).length + 1 ≤
          (4 * c₁ + 4 * c₂ + 3) * (s (enc a).length + 1) := by
        nlinarith
      omega
    exact hprefix.trans (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hsum)
  -- Step 2: compile `unambiguousRadixScheduler ntm` into a native counting machine `CTM`.
  obtain ⟨R⟩ : Nonempty (NondeterministicQueryMachine.Routines M (fun _ => M.init) enc S) :=
    M.exists_routines hq hnext hhalt hacc (fun _ => M.init) S hlog (budget_const M.init) hsize
  let : Finite R.SF := R.finiteF
  let f : α → ℕ := fun a => if a ∈ A then 1 else 0
  let : Finite R.SI := R.finiteI
  let : ∀ b, Finite (R.SP b) := R.finiteP
  let CTM := NondeterministicQueryMachine.Native.countingMachine R.I R.P R.F R.C
  let L := R.k * (2 * R.c + 1)
  refine ⟨R.k, _, inferInstance, CTM, L, L, f, fun a => ?_,
    fun a => by by_cases ha : a ∈ A <;> simp [f, ha],
    fun a => by by_cases ha : a ∈ A <;> simp [f, ha]⟩
  -- Step 3: transfer space, halting, and exact `{0, 1}` accepting-trace count to `CTM`.
  have hex := hexact (enc a) (hJ₀ a)
  have hmachine : CTM.toNTM = R.machine :=
    NondeterministicQueryMachine.Native.toNTM_countingMachine R.I R.P R.F R.C
  have hcfg : Cfg.init CTM.initial (enc a) = R.machine.initCfg (enc a) :=
    congrArg (·.initCfg (enc a)) hmachine
  have hspace : CTM.toNTM.RunsInSpace (enc a) (L * s (enc a).length + L) := by
    rw [hmachine, ← Nat.mul_add_one]
    have hSpos : 1 ≤ S a := Nat.succ_le_succ (Nat.zero_le _)
    exact (R.runsInSpace a).mono (calc
      R.k * (2 * (R.c * S a) + 1) ≤ R.k * ((2 * R.c + 1) * S a) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ = L * S a := by ring)
  obtain ⟨_, hT⟩ := hex.exists_haltsWithin
  obtain ⟨clock, hclock⟩ := R.exists_runsInTime a hT
  refine ⟨hspace, clock, ?_, ?_⟩
  · rw [hcfg]
    exact NondeterministicQueryMachine.Native.countingMachine_haltsWithin R.I R.P R.F R.C hclock
  · rw [hcfg, ← Nat.cast_inj (R := ℕ∞), R.acceptCount_eq_encard_firstHalting a hclock]
    by_cases ha : a ∈ A
    · have haccW : ntm.Accepts (enc a) := (h a).2.mp ha
      obtain ⟨bits, hbits, hunique⟩ := hex.existsUnique_accepting_trace haccW
      have hset : {trace : List Bool |
          M.FirstHalting (enc a) trace M.init ∧
          M.accept (M.replay (enc a) trace M.init) = true} = {bits} := by
        ext trace
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ht => hunique trace ht, fun ht => ht ▸ hbits⟩
      rw [hset, Set.encard_singleton]
      simp [f, ha]
    · have hnaccW : ¬ ntm.Accepts (enc a) := fun haccW => ha ((h a).2.mpr haccW)
      have hset : {trace : List Bool |
          M.FirstHalting (enc a) trace M.init ∧
          M.accept (M.replay (enc a) trace M.init) = true} = ∅ := by
        ext trace
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hf htr
        exact absurd (htr.symm.trans (hex.reject_of_not_accepts hnaccW trace hf)) (by decide)
      rw [hset, Set.encard_empty]
      simp [f, ha]

/-- **`NSPACE(s) = USPACE(s)` without space-constructibility**, for every bound `s` with
`∀ n, Nat.log2 n ≤ s n`, native multi-tape machines, and arbitrary injective binary encodings. -/
theorem NSPACE_eq_USPACE {α : Type} (enc : α ↪ List Bool) {s : ℕ → ℕ}
    (hs : ∀ n, Nat.log2 n ≤ s n) :
    NSPACE enc s = USPACE enc s := by
  refine le_antisymm ?_ USPACE_subset_NSPACE
  rintro A ⟨k, State, hfin, ntm, c₁, c₂, hdec⟩
  exact mem_USPACE_of_recognizesInSpace hs hdec.recognizesInSpace

/-- **Complement closure of unambiguous space (`USPACE(s) = coUSPACE(s)`)** for every bound `s`
with `∀ n, Nat.log2 n ≤ s n`. -/
theorem compl_mem_USPACE {α : Type} {enc : α ↪ List Bool} {A : Set α} {s : ℕ → ℕ}
    (hs : ∀ n, Nat.log2 n ≤ s n) (hA : A ∈ USPACE enc s) :
    Aᶜ ∈ USPACE enc s :=
  (NSPACE_eq_USPACE enc hs) ▸ compl_mem_NSPACE hs (USPACE_subset_NSPACE hA)

end Cslib.Complexity
