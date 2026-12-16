/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RegisterTransitions
public import CslibFrontier.Computability.WordRAM.Randomized.Defs

/-!
# Counting binary public RAM paths from clocked trace slots

A public binary choice is the existing native instruction `rand dst src` with the
checked upper bound one. Interpreting the native oracle program in the list monad
retains both bit occurrences. The public trace reserves a choice bit and a claimed
load word at every tick, forcing unused fields and the entire halted suffix to zero.

## Main definitions

* `paths`: the native clocked binary paths, listed with multiplicity.
* `select`, `localTick`: one native tick, resp. one register tick, for a given choice bit.
* `checkSlot`, `replay`: check one trace slot, resp. a fixed-length trace, against memory.

## Main results

* `select_outcomes`: the two choice bits enumerate the binary outcomes of `stepRand`.
* `checkSlot_eq`: a slot is accepted precisely with the forced load word.
* `sum_slots`, `sum_replay`: weighted sums over slots equal weighted sums over native paths.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

variable {B : Basis} {r : ℕ}

/-- Interpret exactly the binary native sample requests as two ordered nondeterministic
outcomes. A request of any other arity has no path in the binary public model. -/
@[expose] def answers : (k : ℕ) → List (Fin (k + 1))
  | 1 => [0, 1]
  | _ => []

/-- A fair request has two ordered occurrences in the native binary trace. -/
@[simp] theorem answers_one : answers 1 = [0, 1] := rfl

/-- Native clocked paths with multiplicity, including repeated terminal configurations. -/
@[expose] def paths (w : ℕ) (p : Program B r) (t : ℕ) (cfg : RandCfg r) : List (RandCfg r) :=
  OracleComp.interpret (spec := unifSpec) answers (runRand w p t cfg)

private def request (p : Program B r) (pc : ℕ) : Option (Fin r × Fin r) :=
  match p[pc]? with
  | some (.rand dst src) => some (dst, src)
  | _ => none

private def single {α : Type*} (b : Bool) (a : α) : Option α := if b then none else some a

private def sample {α : Type*} (w k : ℕ) (b : Bool) (next : ℕ → α) (fault : α) : Option α :=
  if Fits w k then (if k = 1 then some (next b.toNat) else none) else single b fault

/-- Select one native tick. On every tick without an issued bit request, including
absorbing halted or faulted configurations, only the zero choice bit is legal. -/
def select (w : ℕ) (p : Program B r) (cfg : RandCfg r) (b : Bool) : Option (RandCfg r) :=
  match cfg with
  | .running s =>
    match request p s.pc with
    | some (dst, src) => sample w (s.data.regs src) b
        (fun k => .running ⟨s.pc + 1, s.data.set dst k⟩) .faulted
    | none => single b (.ofOutcome s.data (step w p s))
  | c => single b c

private theorem single_outcomes {α : Type*} (a : α) :
    (single false a).toList ++ (single true a).toList = [a] := rfl

private theorem sample_outcomes {α : Type} (w k : ℕ) (next : ℕ → α) (fault : α) :
    (sample w k false next fault).toList ++ (sample w k true next fault).toList =
      if Fits w k then (answers k).map (fun i => next i.val) else [fault] := by
  by_cases hf : Fits w k
  · by_cases hk : k = 1
    · subst k; simp [sample, hf, answers]
    · cases k with
      | zero => simp [sample, hf, answers]
      | succ k => cases k <;> simp_all [sample, answers]
  · simp [sample, hf, single_outcomes]

/-- On a running configuration, a binary request keeps both bits, while every other
instruction admits only the zero bit, taking the ordinary native step. -/
theorem select_running (w : ℕ) (p : Program B r) (s : State r) (b : Bool) :
    select w p (.running s) b =
      match p[s.pc]? with
      | some (.rand dst src) =>
        if Fits w (s.data.regs src) then
          if s.data.regs src = 1 then some (.running ⟨s.pc + 1, s.data.set dst b.toNat⟩)
          else none
        else if b then none else some .faulted
      | _ => if b then none else some (.ofOutcome s.data (step w p s)) := by
  cases h : p[s.pc]? with
  | none => simp [select, request, h, single]
  | some ins => cases ins <;> simp [select, request, h, single, sample]

/-- An absorbing configuration admits only the zero bit and stays put. -/
theorem select_terminal (w : ℕ) (p : Program B r) (c : RandCfg r) (h : ∀ s, c ≠ .running s)
    (b : Bool) : select w p c b = if b then none else some c := by
  cases c with
  | running s => exact (h s rfl).elim
  | halted | faulted => rfl

/-- The two slots enumerate the actual native single-instruction paths, with the same
multiplicity as interpreting `stepRand` on binary requests. -/
theorem select_outcomes (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    (select w p cfg false).toList ++ (select w p cfg true).toList =
      OracleComp.interpret (spec := unifSpec) answers (stepRand w p cfg) := by
  cases cfg with
  | halted | faulted => rfl
  | running s =>
    cases hi : p[s.pc]? with
    | none => simp [select, request, hi, single_outcomes, stepRand]
    | some ins =>
      cases ins with
      | op | jump | branch | halt => simp [select, request, hi, single_outcomes, stepRand]
      | rand dst src =>
        simp only [select, request, hi, sample_outcomes, stepRand]
        by_cases h : Fits w (s.data.regs src)
        · simp [h, ProbComp.unifFin]
        · simp [h]

/-- A successful selected native step preserves boundedness. -/
theorem select_bounded (w : ℕ) (p : Program B r) (cfg : RandCfg r) (b : Bool)
    (hs : cfg.Bounded w) (out : RandCfg r) (ho : select w p cfg b = some out) : out.Bounded w := by
  apply stepRand_bounded hs (p := p)
  cases cfg with
  | halted v d =>
    cases b <;> simp_all [select, single, stepRand]
  | faulted =>
    cases b <;> simp_all [select, single, stepRand]
  | running s =>
    cases hi : p[s.pc]? with
    | none => cases b <;> simp_all [select, request, single, stepRand]
    | some ins =>
      cases ins with
      | op | jump | branch | halt =>
        cases b <;> simp_all [select, request, single, stepRand]
      | rand dst src =>
        by_cases hfit : Fits w (s.data.regs src)
        · rw [stepRand_rand_of_fits hi hfit]
          by_cases hk : s.data.regs src = 1
          · have he : RandCfg.running ⟨s.pc + 1, s.data.set dst b.toNat⟩ = out := by
              simpa only [select, request, hi, sample, ite_eq_left hfit, ite_eq_left hk,
                Option.some.injEq] using ho
            subst out
            have hbit : b.toNat < s.data.regs src + 1 := by rw [hk]; cases b <;> decide
            exact OracleComp.mem_supportWith_bind_iff.mpr
              ⟨⟨b.toNat, hbit⟩, ProbComp.mem_support_unifFin .., by simp⟩
          · simp [select, request, hi, sample, hfit, hk] at ho
        · rw [stepRand_rand_of_not_fits hi hfit]
          cases b <;> simp_all [select, request, single, sample]

/-- A local register/control transition on a guessed read and guessed bit, still
independent of mutable memory. Native checked arithmetic governs all ordinary ticks. -/
def localTick (w : ℕ) (p : Program B r) (s : Registers r) (q : ℕ) (b : Bool) : Option (Result r) :=
  match request p s.pc with
  | some (dst, src) => sample w (s.regs src) b
      (fun k => .next ⟨s.pc + 1, Function.update s.regs dst k⟩) .fault
  | none => single b (tick w p s q)

/-- Expose the native binary request for the current PC. For all other instructions
exactly one choice bit is legal. -/
theorem localTick_fetch (w : ℕ) (p : Program B r) (s : Registers r) (q : ℕ) (b : Bool) :
    localTick w p s q b =
      match p[s.pc]? with
      | some (.rand dst src) =>
        if Fits w (s.regs src) then
          if s.regs src = 1 then some (.next ⟨s.pc + 1, Function.update s.regs dst b.toNat⟩)
          else none
        else if b then none else some .fault
      | _ => if b then none else some (tick w p s q) := by
  cases h : p[s.pc]? with
  | none => simp [localTick, request, h, single]
  | some ins => cases ins <;> simp [localTick, request, h, single, sample]

private def restoreCfg (s : Registers r) (old new : ℕ → ℕ) (z : Result r) : RandCfg r :=
  .ofOutcome (s.attach old).data (restore new z)

private theorem restore_local (w : ℕ) (p : Program B r) (s : Registers r) (m : ℕ → ℕ) (b : Bool) :
    (localTick w p s (readWord p s m) b).map (restoreCfg s m (memoryAfter p s m)) =
      select w p (.running (s.attach m)) b := by
  have hpc : (s.attach m).pc = s.pc := rfl
  cases hr : request p s.pc with
  | none =>
    cases b <;> simp only [localTick, select, hpc, hr, single, Bool.false_eq_true, ↓reduceIte,
      Option.map_none, Option.map_some, restoreCfg, tick_correct]
  | some pair =>
    obtain ⟨dst, src⟩ := pair
    have hmem : memoryAfter p s m = m := by
      unfold request at hr
      split at hr
      · rename_i he; simp [memoryAfter, he]
      · contradiction
    have hreg : (s.attach m).data.regs src = s.regs src := rfl
    simp only [localTick, select, hpc, hr, hreg, sample, hmem]
    split_ifs <;> cases b <;> rfl

/-- A fixed trace slot consists of a nondeterministic bit and a word-sized read claim. -/
abbrev Slot (w : ℕ) := Bool × Fin (2 ^ w)

/-- A successful local tick with a word-sized claim preserves register bounds.
Loads may use any in-range claim at this stage. -/
theorem localTick_bounded (w : ℕ) (p : Program B r) (s : Registers r) (x : Slot w)
    (hs : ∀ i, Fits w (s.regs i)) (t : Registers r)
    (ht : localTick w p s x.2.val x.1 = some (.next t)) : ∀ i, Fits w (t.regs i) := by
  cases hr : request p s.pc with
  | some pair =>
    obtain ⟨dst, src⟩ := pair
    simp only [localTick, hr, sample, single] at ht
    split_ifs at ht with hf hk <;> cases ht
    intro i
    by_cases hi : i = dst
    · subst i
      have hb : x.1.toNat ≤ s.regs src := hk ▸ Bool.toNat_le x.1
      simpa using (show Fits w x.1.toNat from lt_of_le_of_lt hb hf)
    · simpa [Function.update_of_ne hi] using hs i
  | none =>
    cases hb : x.1 <;> simp only [localTick, hr, single, hb, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq, Option.some.injEq] at ht
    cases hn : step w p (s.attach fun _ => x.2.val) <;> simp only [tick, hn, forget,
      reduceCtorEq, Result.next.injEq] at ht
    subst t
    exact (Next.bounded hn ⟨hs, fun _ => x.2.isLt⟩).1

/-- The unique load claim needed by the current native configuration, zero in an
absorbing configuration or at a non-load. -/
@[expose] def expected (p : Program B r) : RandCfg r → ℕ
  | .running s => readWord p ⟨s.pc, s.data.regs⟩ s.data.mem
  | _ => 0

private theorem expected_fits (w : ℕ) (p : Program B r) (c : RandCfg r) (hc : c.Bounded w) :
    Fits w (expected p c) := by
  cases c with
  | running s =>
    exact readWord_fits w p _ _ hc.2
  | halted | faulted => exact Nat.two_pow_pos w

/-- Verify both fields in a slot using the local register transition and replay of its
chronological probes. Ordinary accesses update the native memory for the next slot. -/
def checkSlot (w : ℕ) (p : Program B r) (cfg : RandCfg r) (x : Slot w) : Option (RandCfg r) :=
  match cfg with
  | .running st =>
    let s : Registers r := ⟨st.pc, st.data.regs⟩
    let q := x.2.val
    (if (loadAddress p s).isSome ∨ q = 0 then Probe.replayMemory (probes p s q) st.data.mem
      else none).bind (fun m => (localTick w p s q x.1).map (restoreCfg s st.data.mem m))
  | c => if x.2.val = 0 then single x.1 c else none

/-- Evaluate a continuation after a locally chosen running tick. Its native state
has the updated memory on continuation, the old data at halt, or a fault. -/
theorem checkSlot_running (w : ℕ) (p : Program B r) (s : Registers r) (m : ℕ → ℕ) (x : Slot w) :
    checkSlot w p (.running (s.attach m)) x =
      (if (loadAddress p s).isSome ∨ x.2.val = 0 then Probe.replayMemory (probes p s x.2.val) m
        else none).bind fun m' => (localTick w p s x.2.val x.1).map fun z =>
          RandCfg.ofOutcome (s.attach m).data (restore m' z) := by
  cases s; rfl

/-- Absorbing native configurations allow precisely an all-zero padded slot. -/
theorem checkSlot_terminal (w : ℕ) (p : Program B r) (c : RandCfg r)
    (h : ∀ s, c ≠ .running s) (x : Slot w) :
    checkSlot w p c x = if x = (false, 0) then some c else none := by
  obtain ⟨b, q⟩ := x
  cases c with
  | running s => exact (h s rfl).elim
  | halted | faulted => cases b <;> simp [checkSlot, single]

/-- Replay forces precisely the true load word while preserving both alternatives of
a genuine binary request. -/
theorem checkSlot_eq (w : ℕ) (p : Program B r) (c : RandCfg r) (x : Slot w) :
    checkSlot w p c x = if x.2.val = expected p c then select w p c x.1 else none := by
  cases c with
  | halted | faulted => rfl
  | running st =>
    obtain ⟨pc, regs, mem⟩ := st
    simp only [checkSlot, expected, replay_tick]
    change (if x.2.val = readWord p ⟨pc, regs⟩ mem then some (memoryAfter p ⟨pc, regs⟩ mem)
      else none).bind _ = if x.2.val = readWord p ⟨pc, regs⟩ mem then _ else none
    by_cases h : x.2.val = readWord p ⟨pc, regs⟩ mem
    · simp only [h]
      exact restore_local w p ⟨pc, regs⟩ mem x.1
    · simp only [ite_eq_right h, Option.bind_none]

/-- Replay a fixed-length public trace. Active timeouts remain active, so the caller
can give them weight zero when counting accepting halts. -/
@[expose] def replay (w : ℕ) (p : Program B r) :
    (t : ℕ) → (Fin t → Slot w) → RandCfg r → Option (RandCfg r)
  | 0, _, c => some c
  | n + 1, xs, c => (checkSlot w p c (xs 0)).bind (fun d => replay w p n (Fin.tail xs) d)

/-- Summing the two fields of one slot counts the actual binary native alternatives. -/
theorem sum_slots {M : Type*} [AddCommMonoid M] (w : ℕ) (p : Program B r)
    (c : RandCfg r) (hc : c.Bounded w) (f : RandCfg r → M) :
    ∑ x : Slot w, (checkSlot w p c x).elim 0 f =
      ((OracleComp.interpret (spec := unifSpec) answers (stepRand w p c)).map f).sum := by
  classical
  let q : Fin (2 ^ w) := ⟨expected p c, expected_fits w p c hc⟩
  have h (b : Bool) : ∑ v : Fin (2 ^ w), (checkSlot w p c (b, v)).elim 0 f =
      (select w p c b).elim 0 f := by
    have hpoint (v : Fin (2 ^ w)) : (checkSlot w p c (b, v)).elim 0 f =
        if v = q then (select w p c b).elim 0 f else 0 := by
      rw [checkSlot_eq]
      by_cases hv : v = q
      · subst v; simp [q]
      · have hne : v.val ≠ expected p c := fun he => hv (Fin.ext he)
        simp [hv, hne]
    simp [hpoint]
  rw [Fintype.sum_prod_type, ← select_outcomes]
  simp only [h, Fintype.sum_bool, List.map_append, List.sum_append]
  cases select w p c false <;> cases select w p c true <;> simp [add_comm]

/-- Summing over all bit and load slots gives the exact native binary path sum for
any terminal weight. A branch occurrence is counted even if a later transition erases
its bit and two occurrences reach the identical terminal state. -/
theorem sum_replay {M : Type*} [AddCommMonoid M] (w : ℕ) (p : Program B r) (t : ℕ)
    (c : RandCfg r) (hc : c.Bounded w) (f : RandCfg r → M) :
    ∑ xs : Fin t → Slot w, (replay w p t xs c).elim 0 f = ((paths w p t c).map f).sum := by
  classical
  induction t generalizing c with
  | zero => simp [replay, paths]
  | succ t ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Slot w)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, replay, Fin.cons_zero, Fin.tail_cons]
    have hr (x : Slot w) :
        (∑ xs : Fin t → Slot w,
          ((checkSlot w p c x).bind (fun d => replay w p t xs d)).elim 0 f) =
        (checkSlot w p c x).elim 0 (fun d => ((paths w p t d).map f).sum) := by
      cases hs : checkSlot w p c x with
      | none => simp
      | some d =>
        rw [checkSlot_eq] at hs
        split at hs
        · simpa using ih d (select_bounded w p c x.1 hc d hs)
        · contradiction
    rw [Finset.sum_congr rfl (fun x _ => hr x), sum_slots w p c hc]
    simp [paths, runRand_succ, List.bind_eq_flatMap, List.flatMap_def, List.sum_flatten,
      Function.comp_def]

/-- The fixed trace accounts exactly for paths that halt with word one by the public
clock. Output zero, faults, and active timeouts contribute zero. -/
theorem count_accepting (w : ℕ) (p : Program B r) (t : ℕ) (s : State r) (hs : s.data.Bounded w) :
    let accept : RandCfg r → ℕ := fun c => match c with
      | .halted v _ => if v = 1 then 1 else 0
      | _ => 0
    (∑ xs : Fin t → Slot w, (replay w p t xs (.running s)).elim 0 accept) =
      ((paths w p t (.running s)).map accept).sum :=
  sum_replay w p t (.running s) hs _

private theorem paths_succ (w : ℕ) (p : Program B r) (t : ℕ) (c : RandCfg r) :
    paths w p (t + 1) c = ((select w p c false).toList ++ (select w p c true).toList).flatMap
      (fun d => paths w p t d) := by
  simp only [paths, runRand_succ, OracleComp.interpret_bind, select_outcomes, List.bind_eq_flatMap]

-- The bit is immediately overwritten: the two native path occurrences still both accept.
example :
    let p : Program .exact 2 := [.rand 0 1, .op (.const 0 1), .halt 0]
    let s : State 2 := ⟨0, fun _ => 1, fun _ => 0⟩
    ((paths 1 p 3 (.running s)).map (fun c => match c with
      | .halted v _ => v
      | _ => 0)).sum = 2 := by
  change ((paths 1 _ (((0 + 1) + 1) + 1) _).map _).sum = 2
  rw [paths_succ]
  simp only [paths_succ]
  simp [select, request, sample, single, Fits, Op.eval, step, Data.set, Data.put,
    RandCfg.ofOutcome, paths]

end Cslib.WordRAM.RegisterTrace.BinaryChoice
