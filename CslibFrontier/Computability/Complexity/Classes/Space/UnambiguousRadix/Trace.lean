/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space.UnambiguousRadix.SingleRound
import CslibFrontier.Tactic.EncLen

/-!
# Outer radix-doubling scheduler invariant, clock, space, and trace uniqueness

This module lifts the single-round specification
(`Cslib.Complexity.UnambiguousRadix.modeSeedScheduler_single_round`) to the full outer
radix-doubling scheduler `unambiguousRadixScheduler ntm`:

1. **Halting:** on any input `w` admitting a closed radix round `j₀`, every branch halts within
   `radixClock k State w.length jStar` steps, where `jStar = leastClosedRound ntm w hclosed` is the
   least closed round.
2. **State-length invariant:** every reachable state belongs to the inductive invariant
   `UnambiguousRadixInv` (bootstrap counter, overflow round `j ≤ jStar`, accept round `jStar`,
   rejected, or accepted), keeping its encoded length within
   `radixStateCoeff k State * (jStar + Nat.log2 w.length + 1)`.
3. **Unambiguous accepting trace:** if `ntm.Accepts w`, there is a unique first-halting choice
   trace reaching `acceptRadixState`; otherwise no first-halting trace accepts.

## Main definitions

* `Cslib.Complexity.UnambiguousRadix.leastClosedRound`: the least closed radix round `jStar` for
  input `w`, together with `leastClosedRound_le`.
* `Cslib.Complexity.UnambiguousRadix.ExactTraceSpec`: named specification structure bundling
  halting, linear state-length bound, unique accepting trace, and sound rejection.

## Main results

* `Cslib.Complexity.UnambiguousRadix.unambiguousRadixScheduler_exact_trace`: provides a uniform
  constant `C` such that `ExactTraceSpec ntm C w (leastClosedRound ntm w hclosed)` holds for every
  input `w` with a closed radix round.

## Implementation notes

The outer reachability invariant `UnambiguousRadixInv` is formulated as a 5-constructor `inductive`
predicate (`boot`, `overflow`, `accept`, `rejected`, `accepted`) rather than a nested disjunction,
making case analysis in the step, space-bound, and acceptance proofs direct and readable.
-/

public section

namespace Cslib.Complexity.UnambiguousRadix

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapeNTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open _root_.Turing.DoubleCounting Cslib.Code.JustesenFamily

section Trace

variable {k : ℕ} {State : Type} [Fintype State]

/-! ### Outer state constructors and single-step lemmas -/

private def bootRadixState (i : ℕ) : UnambiguousRadixState :=
  ⟨i, 0, .overflow, ⟨0, 0, []⟩, .inr none, false, false, false⟩

private def wrapRadixRound (k n B : ℕ) (mode : TargetMode)
    (s : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) : UnambiguousRadixState :=
  ⟨n, B, mode, radixFieldContext k B, s, true, false, false⟩

private noncomputable abbrev enterRoundState
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    UnambiguousRadixState :=
  enterRadixRound ntm w.length (roundRadix State w.length j) mode

private theorem modeSeedSchedulerFor_step_eq
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode)
    (s₁ s₂ : STCON.SeedSearchSetup) (field : FieldContext) :
    (modeSeedSchedulerFor ntm mode s₁ field).step =
      (modeSeedSchedulerFor ntm mode s₂ field).step := by
  have h := STCON.SeedSchedulerMachine.machine_withInit s₁ s₂ (modeSeedSchedulerScan ntm mode)
    (fun req => STCON.justesenSourceLoopEntryOfRequest req field) SourceRoundLoop.reply
  exact (NondeterministicQueryMachine.step_withInit _ _).symm.trans
    (congrArg NondeterministicQueryMachine.step h)

private theorem unambiguousRadixScheduler_step_boot_lt
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {i : ℕ} (hi : i < w.length) (choice : Bool) :
    (unambiguousRadixScheduler ntm).step w (bootRadixState i) choice =
      if choice then rejectRadixState else bootRadixState (i + 1) := by
  cases choice <;>
    simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
      unambiguousRadixScheduler, bootRadixState, List.getElem?_eq_getElem hi]

private theorem unambiguousRadixScheduler_step_boot_end
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (choice : Bool) :
    (unambiguousRadixScheduler ntm).step w (bootRadixState w.length) choice =
      if choice then rejectRadixState
      else enterRoundState ntm w 0 .overflow := by
  dsimp only [enterRoundState]
  rw [roundRadix_zero]
  cases choice <;>
    simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
      unambiguousRadixScheduler, bootRadixState]

private theorem modeSeedSchedulerFor_halted_dummy
    (ntm : MultiTapeNTM k Bool State) (mode : TargetMode) (setup : STCON.SeedSearchSetup)
    (field : FieldContext)
    (s : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) :
    (modeSeedSchedulerFor ntm mode dummySetup field).halted s =
      (modeSeedSchedulerFor ntm mode setup field).halted s := by
  obtain ⟨-, hhalted, -⟩ := STCON.SeedSchedulerMachine.observations_eq dummySetup setup
    (modeSeedSchedulerScan ntm mode)
    (fun req => STCON.justesenSourceLoopEntryOfRequest req field)
    (fun req => STCON.justesenSourceLoopEntryOfRequest req field)
    SourceRoundLoop.reply
  exact congrFun hhalted s

private theorem unambiguousRadixScheduler_step_wrap_live
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (B : ℕ) (mode : TargetMode)
    (setup : STCON.SeedSearchSetup)
    (s : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) (choice : Bool)
    (hlive : (modeSeedSchedulerFor ntm mode setup (radixFieldContext k B)).halted s = false) :
    (unambiguousRadixScheduler ntm).step w (wrapRadixRound k w.length B mode s) choice =
      wrapRadixRound k w.length B mode
        ((modeSeedSchedulerFor ntm mode setup (radixFieldContext k B)).step w s choice) := by
  have hlive' := (modeSeedSchedulerFor_halted_dummy ntm mode setup (radixFieldContext k B) s).trans
    hlive
  rw [← modeSeedSchedulerFor_step_eq ntm mode dummySetup setup (radixFieldContext k B)]
  simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
    unambiguousRadixScheduler, wrapRadixRound, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
    hlive']
  cases mode <;> rfl

private noncomputable def radixRoundResume
    (ntm : MultiTapeNTM k Bool State) (n B : ℕ) (mode : TargetMode)
    (ans : STCON.SeedSchedulerMachine.Answer) : UnambiguousRadixState :=
  match mode with
  | .overflow =>
    if ans.reachable then enterRadixRound ntm n (4 * B) .overflow
    else enterRadixRound ntm n B .accept
  | .accept => if ans.reachable then acceptRadixState else rejectRadixState

private theorem unambiguousRadixScheduler_step_wrap_halted
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (B : ℕ) (mode : TargetMode)
    (setup : STCON.SeedSearchSetup)
    (s : STCON.SeedSchedulerMachine.State STCON.JustesenSourceLoopState) (choice : Bool)
    (hhalt : (modeSeedSchedulerFor ntm mode setup (radixFieldContext k B)).halted s = true) :
    (unambiguousRadixScheduler ntm).step w (wrapRadixRound k w.length B mode s) choice =
      if choice then rejectRadixState
      else (STCON.SeedSchedulerMachine.reply s).join.elim rejectRadixState
        (radixRoundResume ntm w.length B mode) := by
  have hhalt' := (modeSeedSchedulerFor_halted_dummy ntm mode setup (radixFieldContext k B) s).trans
    hhalt
  simp only [NondeterministicQueryMachine.step, unambiguousRadixScheduler, wrapRadixRound,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, hhalt']
  cases choice
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (STCON.SeedSchedulerMachine.reply s).join with
    | none => rfl
    | some ans => cases mode <;> rfl
  · simp

private theorem reply_join_isSome {α : Type} {s : STCON.SeedSchedulerMachine.State α}
    {ans : STCON.SeedSchedulerMachine.Answer}
    (h : (STCON.SeedSchedulerMachine.reply s).join = some ans) :
    (STCON.SeedSchedulerMachine.reply s).isSome = true := by
  cases hrep : STCON.SeedSchedulerMachine.reply s with
  | none => simp [hrep] at h
  | some _ => rfl

private theorem modeSeedScheduler_reply_of_halted
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (choices : List Bool) (ans : STCON.SeedSchedulerMachine.Answer)
    (hreply : (STCON.SeedSchedulerMachine.reply
      ((roundSeedScheduler ntm w j mode).run w choices)).join = some ans) :
    ans.reachable = true ↔ modeRoundInstance ntm w j mode ∈ STCON := by
  let B := roundRadix State w.length j
  let setup := radixSeedSearchSetup ntm w.length B
  let inner := roundSeedScheduler ntm w j mode
  have hhalted : inner.halted (inner.run w choices) = true := by
    have hr := reply_join_isSome (s := inner.run w choices) hreply
    cases hs : inner.run w choices with
    | inl _ => simp [hs, STCON.SeedSchedulerMachine.reply] at hr
    | inr _ => exact STCON.SeedSchedulerMachine.machine_halted setup _ _ _ _
  obtain ⟨prefixBits, ⟨_, hfirst, hsame⟩, _⟩ := inner.existsUnique_firstHalting_prefix w hhalted
  obtain ⟨answer, bits, hreach, _, hbitsReply, hunique⟩ :=
    (modeSeedScheduler_single_round ntm w j mode).exists_unique_answer
  have hprefReply :
      (STCON.SeedSchedulerMachine.reply (inner.run w prefixBits)).join = some ans := by
    rwa [NondeterministicQueryMachine.run, hsame]
  obtain rfl : prefixBits = bits := hunique prefixBits hfirst (reply_join_isSome hprefReply)
  rw [hbitsReply] at hprefReply
  obtain rfl : answer = ans := Option.some.inj hprefReply
  exact hreach

private theorem modeSeedScheduler_readReply_unique
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode) :
    ∃ (answer : STCON.SeedSchedulerMachine.Answer) (callBits : List Bool),
      (answer.reachable = true ↔ modeRoundInstance ntm w j mode ∈ STCON) ∧
      ∀ bits ans rest,
        (roundSeedScheduler ntm w j mode).readReply
          (fun s => (STCON.SeedSchedulerMachine.reply s).join) w
          (roundSeedScheduler ntm w j mode).init bits = some (ans, rest) ↔
        bits = callBits ++ false :: rest ∧ ans = answer := by
  let inner := roundSeedScheduler ntm w j mode
  obtain ⟨answer, callBits, hreach, hfirst, hrep, hunique⟩ :=
    (modeSeedScheduler_single_round ntm w j mode).exists_unique_answer
  refine ⟨answer, callBits, hreach, fun bits ans rest => ?_⟩
  rw [inner.readReply_iff]
  constructor
  · rintro ⟨cb, rfl, hf, hr⟩
    have hcb : cb = callBits := hunique cb hf (reply_join_isSome hr)
    rw [hcb] at hr ⊢
    have hr' : (STCON.SeedSchedulerMachine.reply (inner.run w callBits)).join = some ans := hr
    rw [hrep] at hr'
    exact ⟨rfl, (Option.some.inj hr').symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨callBits, rfl, hfirst, by
      rw [← NondeterministicQueryMachine.run, hrep]
      rfl⟩

private theorem encUnambiguousRadixState_length_le_of_round
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {j jStar : ℕ} (hj : j ≤ jStar)
    (mode : TargetMode) (choices : List Bool) :
    (encUnambiguousRadixState
      (wrapRadixRound k w.length (roundRadix State w.length j) mode
        ((roundSeedScheduler ntm w j mode).run w choices))).length ≤
      radixStateCoeff k State * (jStar + Nat.log2 w.length + 1) := by
  let B := roundRadix State w.length j
  let s := (roundSeedScheduler ntm w j mode).run w choices
  let b := jStar + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have hble : j + Nat.log2 w.length + 1 ≤ b := by omega
  have hcomp := length_radix_components ntm w j
  have hSched := (modeSeedScheduler_single_round ntm w j mode).length_run_le choices
  have hBlen' : (encNat B).length ≤ cN k State * b :=
    hcomp.radix_le.trans (Nat.mul_le_mul_left _ hble)
  have hwlen' : (encNat w.length).length ≤ cN k State * b :=
    hcomp.inputLength_le.trans (Nat.mul_le_mul_left _ hble)
  have hField' : (encFieldContext (radixFieldContext k B)).length ≤ cField k State * b :=
    hcomp.field_le.trans (Nat.mul_le_mul_left _ hble)
  have hSched' : (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState s).length ≤
      cSched k State * b :=
    hSched.trans (Nat.mul_le_mul_left _ hble)
  have hlen : (encUnambiguousRadixState (wrapRadixRound k w.length B mode s)).length ≤
      2 * (encNat w.length).length + 2 * (encNat B).length +
        2 * (encFieldContext (radixFieldContext k B)).length +
        2 * (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState s).length +
        24 := by
    enc_len [encUnambiguousRadixState_apply, encUnambiguousRadixStateFields, wrapRadixRound,
      length_encTargetMode]
  change (encUnambiguousRadixState (wrapRadixRound k w.length B mode s)).length ≤
    radixStateCoeff k State * b
  dsimp only [radixStateCoeff]
  nlinarith only [hlen, hwlen', hBlen', hField', hSched', hb]

private theorem unambiguousRadixScheduler_replay_wrap_step
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (callBits rest : List Bool) (selector : Bool)
    (hfirst : (roundSeedScheduler ntm w j mode).FirstHalting w callBits
      (roundSeedScheduler ntm w j mode).init) :
    (unambiguousRadixScheduler ntm).replay w (callBits ++ selector :: rest)
        (enterRoundState ntm w j mode) =
      (unambiguousRadixScheduler ntm).replay w rest
        (if selector then rejectRadixState
        else (STCON.SeedSchedulerMachine.reply
          ((roundSeedScheduler ntm w j mode).run w callBits)).join.elim
          rejectRadixState (radixRoundResume ntm w.length (roundRadix State w.length j) mode)) := by
  let M := unambiguousRadixScheduler ntm
  let B := roundRadix State w.length j
  let setup := radixSeedSearchSetup ntm w.length B
  let inner := roundSeedScheduler ntm w j mode
  change M.replay w (callBits ++ selector :: rest) (wrapRadixRound k w.length B mode inner.init) = _
  rw [M.replay_append,
    M.replay_map_of_live w inner (wrapRadixRound k w.length B mode)
      (fun s bit hl => unambiguousRadixScheduler_step_wrap_live ntm w B mode setup s bit hl)
      callBits inner.init hfirst.2,
    M.replay_cons,
    unambiguousRadixScheduler_step_wrap_halted ntm w B mode setup _ selector hfirst.1]
  rfl

/-! ### Outer halting clock bounds -/

private theorem unambiguousRadixScheduler_haltsWithin_accept
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (jStar : ℕ) (bits : List Bool)
    (hlen : radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1 ≤ bits.length) :
    (unambiguousRadixScheduler ntm).halted ((unambiguousRadixScheduler ntm).replay w bits
      (enterRoundState ntm w jStar .accept)) = true := by
  let M := unambiguousRadixScheduler ntm
  let B := roundRadix State w.length jStar
  let inner := roundSeedScheduler ntm w jStar .accept
  have hclock := (modeSeedScheduler_single_round ntm w jStar .accept).haltsWithin
  have hbitsLen : radixSeedSchedulerClock k B + 1 ≤ bits.length := hlen
  obtain ⟨callBits, selector, rest, rfl, _, hfirst⟩ :=
    NondeterministicQueryMachine.exists_firstHalting_prefix_with_next inner w bits inner.init
      (radixSeedSchedulerClock k B) hclock hbitsLen
  rw [unambiguousRadixScheduler_replay_wrap_step ntm w jStar .accept callBits rest selector hfirst]
  cases selector
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (STCON.SeedSchedulerMachine.reply (inner.run w callBits)).join with
    | none =>
      rw [M.replay_of_halted w (by rfl)]
      rfl
    | some ans =>
      cases hans : ans.reachable
      · simp only [Option.elim_some, radixRoundResume, hans, Bool.false_eq_true, ↓reduceIte]
        rw [M.replay_of_halted w (by rfl)]
        rfl
      · simp only [Option.elim_some, radixRoundResume, hans, ↓reduceIte]
        rw [M.replay_of_halted w (by rfl)]
        rfl
  · rw [M.replay_of_halted w (by rfl)]
    rfl

private theorem unambiguousRadixScheduler_haltsWithin_overflow
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w) :
    ∀ m j, jStar - j = m → j ≤ jStar → ∀ bits : List Bool,
      (∑ i ∈ Finset.Ico j (jStar + 1),
          (radixSeedSchedulerClock k (roundRadix State w.length i) + 1)) +
        (radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1) ≤ bits.length →
      (unambiguousRadixScheduler ntm).halted ((unambiguousRadixScheduler ntm).replay w bits
        (enterRoundState ntm w j .overflow)) = true := by
  let M := unambiguousRadixScheduler ntm
  -- Single overflow-round reduction: split off the inner halting prefix and delegate to `hcont`.
  have hstep (j : ℕ) (bits : List Bool) (T : ℕ)
      (hlen : radixSeedSchedulerClock k (roundRadix State w.length j) + 1 + T ≤ bits.length)
      (hcont : ∀ (ans : STCON.SeedSchedulerMachine.Answer) (rest : List Bool),
        (ans.reachable = true ↔
          ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w) →
        T ≤ rest.length →
        M.halted (M.replay w rest
          (radixRoundResume ntm w.length (roundRadix State w.length j) .overflow ans)) = true) :
      M.halted (M.replay w bits (enterRoundState ntm w j .overflow)) = true := by
    let B := roundRadix State w.length j
    let inner := roundSeedScheduler ntm w j .overflow
    have hclock := (modeSeedScheduler_single_round ntm w j .overflow).haltsWithin
    have hbitsLen : radixSeedSchedulerClock k B + 1 ≤ bits.length := by
      dsimp only [B]
      omega
    obtain ⟨callBits, selector, rest, rfl, hclen, hfirst⟩ :=
      NondeterministicQueryMachine.exists_firstHalting_prefix_with_next inner w bits inner.init
        (radixSeedSchedulerClock k B) hclock hbitsLen
    rw [unambiguousRadixScheduler_replay_wrap_step ntm w j .overflow callBits rest selector hfirst]
    cases selector
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrep : (STCON.SeedSchedulerMachine.reply (inner.run w callBits)).join with
      | none =>
        rw [M.replay_of_halted w (by rfl)]
        rfl
      | some ans =>
        have hreach := (modeSeedScheduler_reply_of_halted ntm w j .overflow callBits ans
          hrep).trans (modeConfigurationInstance_mem_overflow_iff ntm B w _)
        simp only [Option.elim_some]
        simp only [List.length_append, List.length_cons] at hlen
        have hrestLen : T ≤ rest.length := by
          dsimp only [B] at hclen
          omega
        exact hcont ans rest hreach hrestLen
    · rw [M.replay_of_halted w (by rfl)]
      rfl
  -- Induct on the remaining number of overflow rounds `m = jStar - j`.
  intro m
  induction m with
  | zero =>
    intro j hm hj bits hlen
    have hjEq : j = jStar := by omega
    subst j
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at hlen
    refine hstep jStar bits _ hlen fun ans rest hreach hrest => ?_
    have hfalse : ans.reachable = false :=
      Bool.eq_false_iff.mpr fun ht => hreach.mp ht hclosedStar
    simp only [radixRoundResume, hfalse, Bool.false_eq_true, ↓reduceIte]
    exact unambiguousRadixScheduler_haltsWithin_accept ntm w jStar rest hrest
  | succ m ih =>
    intro j hm hj bits hlen
    have hjlt : j < jStar := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < jStar + 1)] at hlen
    refine hstep j bits
      ((∑ r ∈ Finset.Ico (j + 1) (jStar + 1),
          (radixSeedSchedulerClock k (roundRadix State w.length r) + 1)) +
        (radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1))
      (by omega) fun ans rest hreach hrest => ?_
    have htrue : ans.reachable = true := hreach.mpr (hnotClosed j hjlt)
    simp only [radixRoundResume, htrue, ↓reduceIte]
    rw [← roundRadix_succ]
    exact ih (j + 1) (by omega) (by omega) rest hrest

private theorem unambiguousRadixScheduler_haltsWithin
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w) :
    (unambiguousRadixScheduler ntm).HaltsWithin w (radixClock k State w.length jStar) := by
  let M := unambiguousRadixScheduler ntm
  have hHaltBoot : ∀ m i, w.length - i = m → i ≤ w.length → ∀ bits : List Bool,
      (w.length + 1 - i) +
        (∑ r ∈ Finset.range (jStar + 1),
          (radixSeedSchedulerClock k (roundRadix State w.length r) + 1)) +
        (radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1) ≤ bits.length →
      M.halted (M.replay w bits (bootRadixState i)) = true := by
    intro m
    induction m with
    | zero =>
      intro i hm hi bits hlen
      obtain rfl : i = w.length := by omega
      cases bits with
      | nil => simp at hlen
      | cons b rest =>
        rw [M.replay_cons, unambiguousRadixScheduler_step_boot_end ntm w b]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [List.length_cons] at hlen
          have hIco : Finset.Ico 0 (jStar + 1) = Finset.range (jStar + 1) :=
            Nat.Ico_zero_eq_range _
          have hrestLen :
              (∑ r ∈ Finset.Ico 0 (jStar + 1),
                  (radixSeedSchedulerClock k (roundRadix State w.length r) + 1)) +
                (radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1) ≤
                rest.length := by
            rw [hIco]
            omega
          exact unambiguousRadixScheduler_haltsWithin_overflow ntm w hclosedStar hnotClosed
            jStar 0 (Nat.sub_zero _) (Nat.zero_le _) rest hrestLen
        · rw [M.replay_of_halted w (by rfl)]
          rfl
    | succ m ih =>
      intro i hm hi bits hlen
      cases bits with
      | nil => simp at hlen
      | cons b rest =>
        rw [M.replay_cons, unambiguousRadixScheduler_step_boot_lt ntm w (by omega) b]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [List.length_cons] at hlen
          exact ih (i + 1) (by omega) (by omega) rest (by omega)
        · rw [M.replay_of_halted w (by rfl)]
          rfl
  intro bits hlen
  have hbootLen :
      (w.length + 1 - 0) +
        (∑ r ∈ Finset.range (jStar + 1),
          (radixSeedSchedulerClock k (roundRadix State w.length r) + 1)) +
        (radixSeedSchedulerClock k (roundRadix State w.length jStar) + 1) ≤ bits.length := by
    simp only [radixClock] at hlen
    omega
  exact hHaltBoot w.length 0 (Nat.sub_zero _) (Nat.zero_le _) bits hbootLen

/-! ### Reachable-state invariant and encoded length bound -/

/-- Reachability invariant characterizing all states of `unambiguousRadixScheduler ntm` reachable
on input `w` when `jStar` is the least closed radix round. -/
private inductive UnambiguousRadixInv
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (jStar : ℕ) :
    UnambiguousRadixState → Prop where
  /-- Input-length bootstrap scan at index `i ≤ w.length`. -/
  | boot {i : ℕ} (hi : i ≤ w.length) :
      UnambiguousRadixInv ntm w jStar (bootRadixState i)
  /-- Active overflow-mode seed-search round `j ≤ jStar`. -/
  | overflow {j : ℕ} (hj : j ≤ jStar) (cs : List Bool) :
      UnambiguousRadixInv ntm w jStar
        (wrapRadixRound k w.length (roundRadix State w.length j) .overflow
          ((roundSeedScheduler ntm w j .overflow).run w cs))
  /-- Active accept-mode seed-search round at the least closed round `jStar`. -/
  | accept (cs : List Bool) :
      UnambiguousRadixInv ntm w jStar
        (wrapRadixRound k w.length (roundRadix State w.length jStar) .accept
          ((roundSeedScheduler ntm w jStar .accept).run w cs))
  /-- Terminal rejecting state. -/
  | rejected :
      UnambiguousRadixInv ntm w jStar rejectRadixState
  /-- Terminal accepting state. -/
  | accepted :
      UnambiguousRadixInv ntm w jStar acceptRadixState

private theorem unambiguousRadixScheduler_inv_wrap_step
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (j : ℕ) (hj : j ≤ jStar) (mode : TargetMode) (hmode : mode = .accept → j = jStar)
    (cs : List Bool) (choice : Bool) :
    UnambiguousRadixInv ntm w jStar
      ((unambiguousRadixScheduler ntm).step w
        (wrapRadixRound k w.length (roundRadix State w.length j) mode
          ((roundSeedScheduler ntm w j mode).run w cs))
        choice) := by
  let B := roundRadix State w.length j
  let setup := radixSeedSearchSetup ntm w.length B
  let inner := roundSeedScheduler ntm w j mode
  cases hh : inner.halted (inner.run w cs)
  · -- Inner scheduler still live: step forward inside the same round and mode.
    have hlive : (unambiguousRadixScheduler ntm).step w
        (wrapRadixRound k w.length B mode (inner.run w cs)) choice =
        wrapRadixRound k w.length B mode (inner.run w (cs ++ [choice])) := by
      rw [unambiguousRadixScheduler_step_wrap_live ntm w B mode setup _ choice hh,
        NondeterministicQueryMachine.run_append]
      rfl
    rw [hlive]
    cases mode
    · exact .overflow hj (cs ++ [choice])
    · obtain rfl := hmode rfl
      exact .accept (cs ++ [choice])
  · -- Inner scheduler halted: inspect the selector bit, reply, and mode transition.
    rw [unambiguousRadixScheduler_step_wrap_halted ntm w B mode setup _ choice hh]
    cases choice
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hrep : (STCON.SeedSchedulerMachine.reply (inner.run w cs)).join with
      | none => exact .rejected
      | some ans =>
        cases mode
        · have hreach := (modeSeedScheduler_reply_of_halted ntm w j .overflow cs ans
            hrep).trans (modeConfigurationInstance_mem_overflow_iff ntm B w _)
          cases hans : ans.reachable
          · have hcl : Turing.InductiveCounting.Closed ntm B w := by
              by_contra hn
              exact absurd (hans.symm.trans (hreach.mpr hn)) (by decide)
            have hjEq : j = jStar := by
              rcases Nat.lt_or_eq_of_le hj with hlt | rfl
              · exact absurd hcl (hnotClosed j hlt)
              · rfl
            subst hjEq
            simp only [Option.elim_some, radixRoundResume, hans, Bool.false_eq_true, ↓reduceIte]
            exact .accept []
          · have hjlt : j < jStar := by
              rcases Nat.lt_or_eq_of_le hj with hlt | rfl
              · exact hlt
              · exact absurd hclosedStar (hreach.mp hans)
            simp only [Option.elim_some, radixRoundResume, hans, ↓reduceIte]
            change UnambiguousRadixInv ntm w jStar
              (enterRadixRound ntm w.length (4 * roundRadix State w.length j) .overflow)
            rw [← roundRadix_succ]
            exact .overflow (by omega) []
        · cases hans : ans.reachable
          · simp only [Option.elim_some, radixRoundResume, hans, Bool.false_eq_true, ↓reduceIte]
            exact .rejected
          · simp only [Option.elim_some, radixRoundResume, hans, ↓reduceIte]
            exact .accepted
    · exact .rejected

private theorem unambiguousRadixScheduler_inv_run
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (choices : List Bool) :
    UnambiguousRadixInv ntm w jStar ((unambiguousRadixScheduler ntm).run w choices) := by
  let M := unambiguousRadixScheduler ntm
  have hstep (st : UnambiguousRadixState) (h : UnambiguousRadixInv ntm w jStar st) (choice : Bool) :
      UnambiguousRadixInv ntm w jStar (M.step w st choice) := by
    cases h with
    | @boot i hi =>
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · rw [unambiguousRadixScheduler_step_boot_lt ntm w hlt choice]
        cases choice
        · exact .boot (by omega)
        · exact .rejected
      · rw [unambiguousRadixScheduler_step_boot_end ntm w choice]
        cases choice
        · exact .overflow (Nat.zero_le _) []
        · exact .rejected
    | @overflow j hj cs =>
      exact unambiguousRadixScheduler_inv_wrap_step ntm w hclosedStar hnotClosed j hj .overflow
        (fun h => by cases h) cs choice
    | accept cs =>
      exact unambiguousRadixScheduler_inv_wrap_step ntm w hclosedStar hnotClosed jStar le_rfl
        .accept (fun _ => rfl) cs choice
    | rejected =>
      rw [M.step_of_halted w (by rfl)]
      exact .rejected
    | accepted =>
      rw [M.step_of_halted w (by rfl)]
      exact .accepted
  induction choices using List.reverseRecOn with
  | nil => exact .boot (Nat.zero_le _)
  | append_singleton cs bit ih =>
    rw [M.run_append]
    exact hstep _ ih bit

private theorem unambiguousRadixScheduler_length_run_le
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (choices : List Bool) :
    (encUnambiguousRadixState ((unambiguousRadixScheduler ntm).run w choices)).length ≤
      radixStateCoeff k State * (jStar + Nat.log2 w.length + 1) := by
  let b := jStar + Nat.log2 w.length + 1
  have hb : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  have h0 : (encNat 0).length = 0 := rfl
  have hf0 : (encFieldContext ⟨0, 0, []⟩).length = 2 := by
    simp [encFieldContext_apply, encFieldContextFields]
  let cNone :=
    (STCON.SeedSchedulerMachine.encState STCON.encJustesenSourceLoopState (.inr none)).length
  have hterm {st : UnambiguousRadixState}
      (h1 : (encUnambiguousRadixState st).length ≤ 2 * cNone + 32) :
      (encUnambiguousRadixState st).length ≤ radixStateCoeff k State * b := by
    dsimp only [radixStateCoeff, cNone] at h1 ⊢
    nlinarith only [h1, hb]
  -- Dispatch by the five reachable-state cases of `UnambiguousRadixInv`.
  suffices ∀ st, UnambiguousRadixInv ntm w jStar st →
      (encUnambiguousRadixState st).length ≤ radixStateCoeff k State * b from
    this _ (unambiguousRadixScheduler_inv_run ntm w hclosedStar hnotClosed choices)
  intro st hinv
  cases hinv with
  | @boot i hi =>
    have hilen : (encNat i).length ≤ cN k State * b := by
      have hw := (length_radix_components ntm w 0).inputLength_le
      have hle : 0 + Nat.log2 w.length + 1 ≤ b := by omega
      exact (length_encNat_mono hi).trans (hw.trans (Nat.mul_le_mul_left _ hle))
    have h1 : (encUnambiguousRadixState (bootRadixState i)).length ≤
        2 * (encNat i).length + 2 * cNone + 32 := by
      enc_len [encUnambiguousRadixState_apply, encUnambiguousRadixStateFields, bootRadixState,
        h0, hf0, cNone, length_encTargetMode]
    change (encUnambiguousRadixState (bootRadixState i)).length ≤ radixStateCoeff k State * b
    dsimp only [radixStateCoeff, cNone] at h1 ⊢
    nlinarith only [h1, hilen, hb]
  | @overflow j hj cs =>
    exact encUnambiguousRadixState_length_le_of_round ntm w hj .overflow cs
  | accept cs =>
    exact encUnambiguousRadixState_length_le_of_round ntm w le_rfl .accept cs
  | rejected =>
    refine hterm ?_
    enc_len [encUnambiguousRadixState_apply, encUnambiguousRadixStateFields,
      rejectRadixState, h0, hf0, cNone, length_encTargetMode]
  | accepted =>
    refine hterm ?_
    enc_len [encUnambiguousRadixState_apply, encUnambiguousRadixStateFields,
      acceptRadixState, h0, hf0, cNone, length_encTargetMode]

/-! ### Accepting-trace characterization and uniqueness -/

private theorem unambiguousRadixScheduler_wrap_call_iff
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) (j : ℕ) (mode : TargetMode)
    (bits : List Bool) :
    ((unambiguousRadixScheduler ntm).FirstHalting w bits (enterRoundState ntm w j mode) ∧
      (unambiguousRadixScheduler ntm).replay w bits (enterRoundState ntm w j mode) =
        acceptRadixState) ↔
    ∃ ans rest,
      (roundSeedScheduler ntm w j mode).readReply
        (fun s => (STCON.SeedSchedulerMachine.reply s).join) w
        (roundSeedScheduler ntm w j mode).init bits = some (ans, rest) ∧
      (unambiguousRadixScheduler ntm).FirstHalting w rest
        (radixRoundResume ntm w.length (roundRadix State w.length j) mode ans) ∧
      (unambiguousRadixScheduler ntm).replay w rest
        (radixRoundResume ntm w.length (roundRadix State w.length j) mode ans) =
        acceptRadixState := by
  let M := unambiguousRadixScheduler ntm
  let B := roundRadix State w.length j
  let inner := roundSeedScheduler ntm w j mode
  have hne : rejectRadixState ≠ acceptRadixState :=
    fun h => Bool.noConfusion (congrArg UnambiguousRadixState.accepted h)
  exact M.successful_call_iff inner w (wrapRadixRound k w.length B mode)
    (fun s => (STCON.SeedSchedulerMachine.reply s).join)
    (radixRoundResume ntm w.length B mode)
    rejectRadixState acceptRadixState rfl hne (fun _ => rfl)
    (fun s bit hl => unambiguousRadixScheduler_step_wrap_live ntm w B mode _ s bit hl)
    (fun s bit hh => unambiguousRadixScheduler_step_wrap_halted ntm w B mode _ s bit hh)
    inner.init bits

private theorem unambiguousRadixScheduler_acceptRound_trace
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w) :
    (ntm.Accepts w → ∃! bits,
      (unambiguousRadixScheduler ntm).FirstHalting w bits (enterRoundState ntm w jStar .accept) ∧
      (unambiguousRadixScheduler ntm).replay w bits (enterRoundState ntm w jStar .accept) =
        acceptRadixState) ∧
    (¬ ntm.Accepts w → ∀ bits,
      (unambiguousRadixScheduler ntm).FirstHalting w bits (enterRoundState ntm w jStar .accept) →
      (unambiguousRadixScheduler ntm).replay w bits (enterRoundState ntm w jStar .accept) ≠
        acceptRadixState) := by
  let M := unambiguousRadixScheduler ntm
  let B := roundRadix State w.length jStar
  obtain ⟨answer, callBits, hreachSTCON, hinnerIff⟩ :=
    modeSeedScheduler_readReply_unique ntm w jStar .accept
  have hreach : answer.reachable = true ↔ ntm.Accepts w :=
    hreachSTCON.trans (modeConfigurationInstance_mem_accept_iff ntm B w _ hclosedStar)
  have hne : rejectRadixState ≠ acceptRadixState :=
    fun h => Bool.noConfusion (congrArg UnambiguousRadixState.accepted h)
  constructor
  · intro hacc
    have hansT : answer.reachable = true := hreach.mpr hacc
    refine ⟨callBits ++ [false], ?_, ?_⟩
    · dsimp only
      rw [unambiguousRadixScheduler_wrap_call_iff]
      refine ⟨answer, [], (hinnerIff _ _ _).mpr ⟨rfl, rfl⟩, ?_, ?_⟩
      · simp only [radixRoundResume, hansT, ↓reduceIte]
        exact (M.firstHalting_iff_nil_of_halted w [] acceptRadixState rfl).mpr rfl
      · simp only [radixRoundResume, hansT, ↓reduceIte, NondeterministicQueryMachine.replay_nil]
    · intro other hother
      rw [unambiguousRadixScheduler_wrap_call_iff] at hother
      obtain ⟨ans, rest, hread, hf, _⟩ := hother
      obtain ⟨rfl, hEq⟩ := (hinnerIff other ans rest).mp hread
      rw [hEq] at hf
      simp only [radixRoundResume, hansT, ↓reduceIte] at hf
      obtain rfl : rest = [] :=
        (M.firstHalting_iff_nil_of_halted w rest acceptRadixState rfl).mp hf
      rfl
  · intro hnacc bits hf hfin
    obtain ⟨ans, rest, hread, _, hfin'⟩ :=
      (unambiguousRadixScheduler_wrap_call_iff ntm w jStar .accept bits).mp ⟨hf, hfin⟩
    obtain ⟨_, hEq⟩ := (hinnerIff bits ans rest).mp hread
    rw [hEq] at hfin'
    have hansF : answer.reachable = false := Bool.eq_false_iff.mpr fun ht => hnacc (hreach.mp ht)
    simp only [radixRoundResume, hansF, Bool.false_eq_true, ↓reduceIte,
      (unambiguousRadixScheduler ntm).replay_of_halted w (s := rejectRadixState) rfl] at hfin'
    exact hne hfin'

private theorem unambiguousRadixScheduler_overflowRound_trace
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {jStar : ℕ}
    (hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w)
    (hnotClosed : ∀ j < jStar,
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w) :
    ∀ m j, jStar - j = m → j ≤ jStar →
      ∃ pref : List Bool, ∀ bits : List Bool,
        ((unambiguousRadixScheduler ntm).FirstHalting w bits (enterRoundState ntm w j .overflow) ∧
          (unambiguousRadixScheduler ntm).replay w bits (enterRoundState ntm w j .overflow) =
            acceptRadixState) ↔
        ∃ rest, bits = pref ++ rest ∧
          (unambiguousRadixScheduler ntm).FirstHalting w rest
            (enterRoundState ntm w jStar .accept) ∧
          (unambiguousRadixScheduler ntm).replay w rest (enterRoundState ntm w jStar .accept) =
            acceptRadixState := by
  intro m
  induction m with
  | zero =>
    -- Final overflow round `j = jStar`: no overflow occurs, switching deterministically to accept.
    intro j hm hj
    have hjEq : j = jStar := by omega
    subst j
    let B := roundRadix State w.length jStar
    obtain ⟨answer, callBits, hreachSTCON, hinnerIff⟩ :=
      modeSeedScheduler_readReply_unique ntm w jStar .overflow
    have hfalse : answer.reachable = false :=
      Bool.eq_false_iff.mpr fun ht =>
        ((modeConfigurationInstance_mem_overflow_iff ntm B w _).mp (hreachSTCON.mp ht)) hclosedStar
    refine ⟨callBits ++ [false], fun bits => ?_⟩
    rw [unambiguousRadixScheduler_wrap_call_iff]
    constructor
    · rintro ⟨ans, rest, hread, hf, hfin⟩
      obtain ⟨rfl, hEq⟩ := (hinnerIff bits ans rest).mp hread
      rw [hEq] at hf hfin
      simp only [radixRoundResume, hfalse, Bool.false_eq_true, ↓reduceIte] at hf hfin
      exact ⟨rest, by simp [List.append_assoc], hf, hfin⟩
    · rintro ⟨rest, rfl, hf, hfin⟩
      refine ⟨answer, rest, (hinnerIff _ _ _).mpr ⟨by simp [List.append_assoc], rfl⟩,
        by simpa [radixRoundResume, hfalse] using hf,
        by simpa [radixRoundResume, hfalse] using hfin⟩
  | succ m ih =>
    -- Earlier overflow round `j < jStar`: overflow triggers `B ↦ 4 * B` with a unique prefix.
    intro j hm hj
    have hjlt : j < jStar := by omega
    obtain ⟨prefNext, hnext⟩ := ih (j + 1) (by omega) (by omega)
    let B := roundRadix State w.length j
    obtain ⟨answer, callBits, hreachSTCON, hinnerIff⟩ :=
      modeSeedScheduler_readReply_unique ntm w j .overflow
    have htrue : answer.reachable = true :=
      hreachSTCON.mpr ((modeConfigurationInstance_mem_overflow_iff ntm B w _).mpr
        (hnotClosed j hjlt))
    have h4B : 4 * roundRadix State w.length j = roundRadix State w.length (j + 1) :=
      (roundRadix_succ w.length j).symm
    refine ⟨callBits ++ false :: prefNext, fun bits => ?_⟩
    rw [unambiguousRadixScheduler_wrap_call_iff]
    constructor
    · rintro ⟨ans, rest, hread, hf, hfin⟩
      obtain ⟨rfl, hEq⟩ := (hinnerIff bits ans rest).mp hread
      rw [hEq] at hf hfin
      simp only [radixRoundResume, htrue, ↓reduceIte, h4B] at hf hfin
      obtain ⟨tail, rfl, htf, htfin⟩ := (hnext rest).mp ⟨hf, hfin⟩
      exact ⟨tail, by simp [List.append_assoc], htf, htfin⟩
    · rintro ⟨tail, rfl, htf, htfin⟩
      have hstep := (hnext (prefNext ++ tail)).mpr ⟨tail, rfl, htf, htfin⟩
      refine ⟨answer, prefNext ++ tail,
        (hinnerIff _ _ _).mpr ⟨by simp [List.append_assoc], rfl⟩,
        by simpa [radixRoundResume, htrue, h4B] using hstep.1,
        by simpa [radixRoundResume, htrue, h4B] using hstep.2⟩

private theorem unambiguousRadixScheduler_boot_trace
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) :
    ∀ m i, w.length - i = m → i ≤ w.length →
      ∃ pref : List Bool, ∀ bits : List Bool,
        ((unambiguousRadixScheduler ntm).FirstHalting w bits (bootRadixState i) ∧
          (unambiguousRadixScheduler ntm).replay w bits (bootRadixState i) = acceptRadixState) ↔
        ∃ rest, bits = pref ++ rest ∧
          (unambiguousRadixScheduler ntm).FirstHalting w rest (enterRoundState ntm w 0 .overflow) ∧
          (unambiguousRadixScheduler ntm).replay w rest (enterRoundState ntm w 0 .overflow) =
            acceptRadixState := by
  let M := unambiguousRadixScheduler ntm
  intro m
  induction m with
  | zero =>
    intro i hm hi
    obtain rfl : i = w.length := by omega
    refine ⟨[false], fun bits => ?_⟩
    cases bits with
    | nil => simp [unambiguousRadixScheduler, bootRadixState, acceptRadixState]
    | cons b rest =>
      rw [M.firstHalting_cons_iff, M.replay_cons, unambiguousRadixScheduler_step_boot_end ntm w b]
      cases b
      · simp [M, unambiguousRadixScheduler, bootRadixState]
      · simp only [ite_true]
        rw [M.replay_of_halted w (s := rejectRadixState) rfl]
        simp [rejectRadixState, acceptRadixState]
  | succ m ih =>
    intro i hm hi
    obtain ⟨prefNext, hnext⟩ := ih (i + 1) (by omega) (by omega)
    refine ⟨false :: prefNext, fun bits => ?_⟩
    cases bits with
    | nil => simp [unambiguousRadixScheduler, bootRadixState, acceptRadixState]
    | cons b rest =>
      rw [M.firstHalting_cons_iff, M.replay_cons,
        unambiguousRadixScheduler_step_boot_lt ntm w (by omega) b]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte,
          show M.halted (bootRadixState i) = false from rfl, true_and]
        rw [hnext rest]
        simp [List.cons_append]
      · simp only [ite_true]
        rw [M.replay_of_halted w (s := rejectRadixState) rfl]
        simp [rejectRadixState, acceptRadixState]

/-! ### Least closed round and exact outer trace specification -/

/-- The least radix round `j` at which `ntm`'s configuration graph on input `w` is closed. -/
@[expose] noncomputable def leastClosedRound
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {j₀ : ℕ}
    (hclosed : Turing.InductiveCounting.Closed ntm (roundRadix State w.length j₀) w) : ℕ :=
  @Nat.find (fun j => Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (Classical.decPred _) ⟨j₀, hclosed⟩

private theorem leastClosedRound_spec
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {j₀ : ℕ}
    (hclosed : Turing.InductiveCounting.Closed ntm (roundRadix State w.length j₀) w) :
    Turing.InductiveCounting.Closed ntm
      (roundRadix State w.length (leastClosedRound ntm w hclosed)) w :=
  @Nat.find_spec (fun j => Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (Classical.decPred _) ⟨j₀, hclosed⟩

private theorem leastClosedRound_min
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {j₀ : ℕ}
    (hclosed : Turing.InductiveCounting.Closed ntm (roundRadix State w.length j₀) w)
    {j : ℕ} (hj : j < leastClosedRound ntm w hclosed) :
    ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w :=
  @Nat.find_min (fun j => Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (Classical.decPred _) ⟨j₀, hclosed⟩ j hj

/-- `leastClosedRound ntm w hclosed` is bounded above by any witness round `j₀`. -/
theorem leastClosedRound_le
    (ntm : MultiTapeNTM k Bool State) (w : List Bool) {j₀ : ℕ}
    (hclosed : Turing.InductiveCounting.Closed ntm (roundRadix State w.length j₀) w) :
    leastClosedRound ntm w hclosed ≤ j₀ :=
  @Nat.find_min' (fun j => Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w)
    (Classical.decPred _) ⟨j₀, hclosed⟩ j₀ hclosed

/-- Complete outer-scheduler trace specification on input `w` with least closed round `jStar` and
linear state-length coefficient `C`. -/
structure ExactTraceSpec
    (ntm : MultiTapeNTM k Bool State) (C : ℕ) (w : List Bool) (jStar : ℕ) : Prop where
  /-- Every choice branch halts within some finite clock bound `T`. -/
  exists_haltsWithin :
    ∃ T, (unambiguousRadixScheduler ntm).HaltsWithin w T
  /-- Every reachable encoded state has length at most `C * (jStar + Nat.log2 w.length + 1)`. -/
  length_run_le :
    ∀ choices,
      (encUnambiguousRadixState ((unambiguousRadixScheduler ntm).run w choices)).length ≤
        C * (jStar + Nat.log2 w.length + 1)
  /-- If `ntm.Accepts w`, there is a unique first-halting accepting choice trace. -/
  existsUnique_accepting_trace :
    ntm.Accepts w → ∃! bits,
      (unambiguousRadixScheduler ntm).FirstHalting w bits (unambiguousRadixScheduler ntm).init ∧
      (unambiguousRadixScheduler ntm).accept ((unambiguousRadixScheduler ntm).run w bits) = true
  /-- If `¬ ntm.Accepts w`, every first-halting choice trace rejects. -/
  reject_of_not_accepts :
    ¬ ntm.Accepts w → ∀ bits,
      (unambiguousRadixScheduler ntm).FirstHalting w bits (unambiguousRadixScheduler ntm).init →
      (unambiguousRadixScheduler ntm).accept ((unambiguousRadixScheduler ntm).run w bits) = false

/-- Exact trace specification for `unambiguousRadixScheduler ntm`: a uniform constant `C` bounds
state lengths across every input `w` admitting a closed radix round, while guaranteeing halting
and unambiguous acceptance. -/
theorem unambiguousRadixScheduler_exact_trace (ntm : MultiTapeNTM k Bool State) :
    ∃ C, ∀ (w : List Bool) {j₀ : ℕ}
      (hclosed : Turing.InductiveCounting.Closed ntm (roundRadix State w.length j₀) w),
      ExactTraceSpec ntm C w (leastClosedRound ntm w hclosed) := by
  refine ⟨radixStateCoeff k State, fun w j₀ hclosed => ?_⟩
  let jStar := leastClosedRound ntm w hclosed
  let M := unambiguousRadixScheduler ntm
  have hclosedStar : Turing.InductiveCounting.Closed ntm (roundRadix State w.length jStar) w :=
    leastClosedRound_spec ntm w hclosed
  have hnotClosed (j : ℕ) (hj : j < jStar) :
      ¬ Turing.InductiveCounting.Closed ntm (roundRadix State w.length j) w :=
    leastClosedRound_min ntm w hclosed hj
  -- Characterize accepting states via the reachability invariant.
  have hAcceptOfInv (st : UnambiguousRadixState)
      (hinv : UnambiguousRadixInv ntm w jStar st) (ha : M.accept st = true) :
      st = acceptRadixState := by
    cases hinv with
    | accepted => rfl
    | _ => cases ha
  have hAcceptEq (choices : List Bool) :
      M.accept (M.run w choices) = true ↔ M.run w choices = acceptRadixState := by
    constructor
    · exact hAcceptOfInv _ (unambiguousRadixScheduler_inv_run ntm w hclosedStar hnotClosed choices)
    · intro heq
      rw [heq]
      rfl
  -- Concatenate the unique prefixes from bootstrap and overflow rounds into the accept round.
  obtain ⟨prefBoot, hboot⟩ := unambiguousRadixScheduler_boot_trace ntm w w.length 0
    (Nat.sub_zero _) (Nat.zero_le _)
  obtain ⟨prefOv, hov⟩ := unambiguousRadixScheduler_overflowRound_trace ntm w hclosedStar
    hnotClosed jStar 0 (Nat.sub_zero _) (Nat.zero_le _)
  have hAcceptRound := unambiguousRadixScheduler_acceptRound_trace ntm w hclosedStar
  have hTotalIff (bits : List Bool) :
      (M.FirstHalting w bits M.init ∧ M.accept (M.run w bits) = true) ↔
      ∃ rest, bits = (prefBoot ++ prefOv) ++ rest ∧
        M.FirstHalting w rest (enterRoundState ntm w jStar .accept) ∧
        M.replay w rest (enterRoundState ntm w jStar .accept) = acceptRadixState := by
    rw [hAcceptEq bits]
    change (M.FirstHalting w bits (bootRadixState 0) ∧
      M.replay w bits (bootRadixState 0) = acceptRadixState) ↔ _
    rw [hboot bits]
    constructor
    · rintro ⟨mid, rfl, hm⟩
      obtain ⟨rest, rfl, hr⟩ := (hov mid).mp hm
      exact ⟨rest, by simp [List.append_assoc], hr⟩
    · rintro ⟨rest, rfl, hr⟩
      exact ⟨prefOv ++ rest, by simp [List.append_assoc], (hov _).mpr ⟨rest, rfl, hr⟩⟩
  refine ⟨⟨radixClock k State w.length jStar,
      unambiguousRadixScheduler_haltsWithin ntm w hclosedStar hnotClosed⟩,
    unambiguousRadixScheduler_length_run_le ntm w hclosedStar hnotClosed, ?_, ?_⟩
  · intro hacc
    obtain ⟨tail, htail, hunique⟩ := hAcceptRound.1 hacc
    refine ⟨(prefBoot ++ prefOv) ++ tail, (hTotalIff _).mpr ⟨tail, rfl, htail⟩, ?_⟩
    intro other hother
    obtain ⟨rest, rfl, hrest⟩ := (hTotalIff other).mp hother
    rw [hunique rest hrest]
  · intro hnacc bits hf
    refine Bool.eq_false_iff.mpr fun htr => ?_
    obtain ⟨rest, _, hrf, hrfin⟩ := (hTotalIff bits).mp ⟨hf, htr⟩
    exact hAcceptRound.2 hnacc rest hrf hrfin

end Trace

end Cslib.Complexity.UnambiguousRadix
