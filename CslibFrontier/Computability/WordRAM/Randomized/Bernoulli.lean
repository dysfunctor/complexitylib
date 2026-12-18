/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.SupportEval

/-!
# A word RAM with indexed Bernoulli trials

An original extension for real-valued input probabilities. A tag on a random instruction
changes its source operand from an inclusive upper bound to an index into a read-only
family of biases. Each tagged instruction draws a fresh bit, costs one machine step and
gives no other access to the bias. An edge trial can use the index of an adjacency slot,
with bias zero on padding. The table is an external input to the semantics.

This extension assumes a hardware operation beyond uniform integer sampling.
The ordinary RealizesRand rules sample bounded uniform integers. Here a register
indexes an exact real bias, as required by the simulation primitive. The slice-based
OracleProgram charges for request and reply words and writes a reply to memory.
This register operation returns a bit directly in one tick. Only the untagged
fragment is identified with the ordinary machine at the same clock.

## Main definitions

* `Code` tags the random instructions that read a bias by index.
* `step` and `eval` describe a single transition and the distribution at a fixed clock.

## Main results

* `eval_bounded_init` preserves the input word bound at every clock.
* `eval_untagged` recovers the ordinary randomized word RAM for every clock.
* `eval_trial` and `eval_uniform` identify the two one-step sampling laws.
-/

public section

namespace Cslib.WordRAM.Bernoulli

open scoped unitInterval

variable {B : Basis} {r : ℕ}

/-- A tag selects a Bernoulli draw for a random instruction.
Tags on other instructions have no effect. -/
structure Code (B : Basis) (r : ℕ) where
  /-- Flat instruction list with ordinary branch targets. -/
  program : Program B r
  /-- Program counters of the indexed coin instructions. -/
  tagged : Finset ℕ

/-- Execute one extended instruction. A zero-width word cannot store a general bit. -/
@[expose] def step (w : ℕ) (p : Code B r) (cfg : RandCfg r) :
    ProbOracleComp (fun _ : ℕ => Bool) (RandCfg r) :=
  match cfg with
  | .running s =>
    match p.program[s.pc]? with
    | some (.rand dst src) =>
      if s.pc ∈ p.tagged then
        if 0 < w ∧ Fits w (s.data.regs src) then do
          let b ← ProbOracleComp.query (spec := fun _ : ℕ => Bool) (s.data.regs src)
          pure (.running ⟨s.pc + 1, s.data.set dst b.toNat⟩)
        else pure .faulted
      else ProbOracleComp.sample (stepRand w p.program (.running s))
    | _ => ProbOracleComp.sample (stepRand w p.program (.running s))
  | c => pure c

/-- Distribution after T instructions with independent trials at the given biases. -/
@[expose] noncomputable def eval (bias : ℕ → I) (w : ℕ) (p : Code B r) (T : ℕ) (s : State r) :
    PMF (RandCfg r) :=
  OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle (fun i => Probability.PMF.coin (bias i)))
    (OracleComp.iterate T (step w p) (.running s))

private theorem step_bounded {w : ℕ} {p : Code B r} {c c' : RandCfg r}
    (hc : c.Bounded w) (h : c' ∈ (step w p c).support) : c'.Bounded w := by
  have base (h' : c' ∈ (ProbOracleComp.sample (spec := fun _ : ℕ => Bool)
      (stepRand w p.program c)).support) : c'.Bounded w := by
    rw [ProbOracleComp.support_sample, ProbComp.support_eval] at h'
    exact stepRand_bounded hc h'
  cases c with
  | running s =>
    simp only [step] at h
    split at h
    · split at h
      · split at h
        · rename_i hw
          obtain ⟨bit, _, he⟩ := OracleComp.mem_supportWith_bind_iff.mp h
          cases OracleComp.eq_of_mem_supportWith_pure he
          exact hc.set ((fits_one hw.1.ne').of_le (by cases bit <;> decide))
        · cases OracleComp.eq_of_mem_supportWith_pure h
          trivial
      · exact base h
    · exact base h
  | _ => exact (OracleComp.eq_of_mem_supportWith_pure h).symm ▸ hc

/-- Fitting inputs keep all registers and memory words in range at every clock,
including immediately after an indexed bit draw. -/
theorem eval_bounded_init {bias : ℕ → I} {w T : ℕ} {p : Code B r}
    {input : List ℕ} {c : RandCfg r} (hi : InputFits w input)
    (hc : c ∈ (eval bias w p T (.init input)).support) : c.Bounded w :=
  OracleComp.iterate_invariant (possible := fun _ => Set.univ)
    (step := step w p) (count := T) (initial := .running (.init input))
    (fun _ s => s.Bounded w) (Data.Bounded.init hi)
    (fun _ _ _ hs _ hstep => step_bounded hs hstep) c
    (OracleComp.mem_support_of_mem_support_evalWith hc)

private theorem step_untagged (w : ℕ) (p : Program B r) (cfg : RandCfg r) :
    step w ⟨p, ∅⟩ cfg = ProbOracleComp.sample (stepRand w p cfg) := by
  cases cfg with
  | running s =>
    simp only [step]
    split <;> simp
  | _ => rfl

/-- Empty tags recover the ordinary randomized machine with the same clock and output. -/
theorem eval_untagged (bias : ℕ → I) (w : ℕ) (p : Program B r) (T : ℕ) (s : State r) :
    eval bias w ⟨p, ∅⟩ T s = evalRand w p T s := by
  have h (cfg : RandCfg r) : OracleComp.iterate T (step w ⟨p, ∅⟩) cfg =
      ProbOracleComp.sample (runRand w p T cfg) := by
    induction T generalizing cfg with
    | zero => simp
    | succ T ih =>
      rw [OracleComp.iterate_succ_bind, step_untagged, runRand_succ, ProbOracleComp.sample_bind]
      exact congrArg _ (funext ih)
  rw [eval, h, ProbOracleComp.evalWith_sumHandler_unifOracle_sample, evalRand]

/-- One tagged step has exactly the pushforward of the addressed Bernoulli law.
Only the destination register and the program counter change. -/
theorem eval_trial (bias : ℕ → I) {w : ℕ} {p : Code B r} {s : State r} {dst src : Fin r}
    (hp : p.program[s.pc]? = some (.rand dst src)) (ht : s.pc ∈ p.tagged)
    (hw : 0 < w) (hf : Fits w (s.data.regs src)) :
    eval bias w p 1 s = (Probability.PMF.coin (bias (s.data.regs src))).map fun b =>
      RandCfg.running ⟨s.pc + 1, s.data.set dst b.toNat⟩ := by
  simp only [eval, OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind, step, hp, ht,
    hw, hf, and_self, ↓reduceIte, OracleComp.evalWith_bind,
    ProbOracleComp.evalWith_sumHandler_query, OracleComp.evalWith_pure]
  rfl

/-- An ordinary random instruction samples uniformly over the entire inclusive range
of its source, even when other instructions in the program are tagged. -/
theorem eval_uniform (bias : ℕ → I) {w : ℕ} {p : Code B r} {s : State r} {dst src : Fin r}
    (hp : p.program[s.pc]? = some (.rand dst src)) (ht : s.pc ∉ p.tagged)
    (hf : Fits w (s.data.regs src)) :
    eval bias w p 1 s = (Probability.PMF.uniformOfFintype (Fin (s.data.regs src + 1))).map fun i =>
      RandCfg.running ⟨s.pc + 1, s.data.set dst i.val⟩ := by
  simp only [eval, OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind, step, hp, ht,
    ↓reduceIte, stepRand_rand_of_fits hp hf,
    ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_bind,
    ProbComp.eval_unifFin, ProbComp.eval_pure]
  rfl

-- Slot zero fits even at width zero, but the result bit requires one bit of storage.
private example :
    let p : Code .standard 1 := ⟨[.rand 0 0], {0}⟩
    step 0 p (.running (.init [])) = pure .faulted ∧
      step 1 p (.running (.init [])) =
        (do
          let bit ← ProbOracleComp.query (spec := fun _ : ℕ => Bool) 0
          pure (.running ⟨1, (Data.init []).set 0 bit.toNat⟩)) := by
  exact ⟨rfl, rfl⟩

end Cslib.WordRAM.Bernoulli
