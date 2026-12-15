/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Resolve
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform

/-!
# The native law of a framed Boolean call

The fixed template supplies literals, caller reads, and ordered binary choices
before the deterministic Boolean block consumes the resulting frame.
-/

public section

namespace Cslib.WordRAM

open Cslib.Probability RegisterTrace.BinaryChoice

private theorem bool_toNat_injective : Function.Injective Bool.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- A mixed frame containing an encoded entry fixes its length and every input word.
Consequently the entry depends only on the installed memory, even if several choices
give the same frame. -/
theorem GuessFrame.installed_spec {α : Type*} (enc : α ↪ List Bool) (r : ℕ)
    (pins : List GuessFrame.Pin) (m : ℕ → ℕ) (start : ℕ)
    (entry : (Fin (GuessFrame.choiceCount pins) → Fin 2) → α)
    (hwords : ∀ bits, GuessFrame.wordsOfPins pins (List.ofFn bits) m =
      (enc (entry bits)).map Bool.toNat) :
    let frame (bits : Fin (GuessFrame.choiceCount pins) → Fin 2) :=
      ScratchInput.installPrefix m
        ((Data.init (GuessFrame.wordsOfPins pins (List.ofFn bits) m) : Data r).mem)
        start (pins.length + 1)
    (∀ bits, (enc (entry bits)).length = pins.length) ∧
    (∀ bits j, j ≤ pins.length → frame bits (start + j) =
      (Data.init ((enc (entry bits)).map Bool.toNat) : Data r).mem j) ∧
    Function.FactorsThrough entry frame := by
  intro frame
  have hn (bits) : (enc (entry bits)).length = pins.length := by
    simpa only [GuessFrame.length_wordsOfPins, List.length_map] using
      (congrArg List.length (hwords bits)).symm
  have read (bits) (j : ℕ) (hj : j ≤ pins.length) : frame bits (start + j) =
      (Data.init ((enc (entry bits)).map Bool.toNat) : Data r).mem j := by
    dsimp only [frame]
    rw [ScratchInput.installPrefix_read (Nat.lt_succ_of_le hj), hwords]
  refine ⟨hn, read, ?_⟩
  intro a b heq
  apply enc.injective
  apply List.ext_getElem
  · rw [hn, hn]
  · intro j ha hb
    have h := congrFun heq (start + (j + 1))
    rw [read a (j + 1) (ha.trans_eq (hn a)), read b (j + 1) (hb.trans_eq (hn b)),
      Data.init_mem_succ, Data.init_mem_succ,
      ← List.getElem_eq_getD (h := by simpa only [List.length_map] using ha),
      ← List.getElem_eq_getD (h := by simpa only [List.length_map] using hb),
      List.getElem_map, List.getElem_map] at h
    exact bool_toNat_injective h

/-- A framed Boolean evaluator can follow a mixed literal, memory-read and guess template.
The composed evaluator preserves the caller's external memory and consumes exactly the
fresh binary requests of the template in order. -/
theorem exists_mixedFrameBool_path {α : Type*} (enc : α ↪ List Bool) (accepts : α → Bool)
    (hCall : ∃ (r : ℕ) (code : ℕ → ℕ → Code .exact r) (out : Fin r) (T S : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧ (∀ n, n + 1 ≤ S n) ∧
      (∀ start n, (code start n).size = (code 0 0).size) ∧
      ∀ (a : α) w start (x : Data r),
        let input := (enc a).map Bool.toNat
        let n := (enc a).length
        Fits w (start + S n) →
        (∀ j ≤ n, x.mem (start + j) = (Data.init input : Data r).mem j) →
        ∃ y, ExecWithin w (code start n) x y (T n) ∧ y.regs out = (accepts a).toNat ∧
          ∀ j, j < start ∨ start + S n ≤ j → y.mem j = x.mem j) :
    ∃ (r : ℕ) (code : List GuessFrame.Pin → ℕ → Code .exact (r + 4)) (out : Fin (r + 4))
        (T S : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded S ∧ (∀ n, n + 1 ≤ S n) ∧
      (∀ pins start, (code pins start).size ≤ 4 * pins.length + (code [] 0).size) ∧
      ∀ (pins : List GuessFrame.Pin)
        (entry : (Fin (GuessFrame.choiceCount pins) → Fin 2) → α)
        (w start : ℕ) (x : Data (r + 4)),
        let n := pins.length
        Fits w (start + S n) →
        (∀ p, GuessFrame.Pin.read p ∈ pins → p < start) →
        (∀ bits, GuessFrame.wordsOfPins pins (List.ofFn bits) x.mem =
          (enc (entry bits)).map Bool.toNat) →
        ExecRandLaw w (code pins start) x
          (fun y => ∀ j, j < start ∨ start + S n ≤ j → y.mem j = x.mem j)
          (T n) (GuessFrame.choiceCount pins) (fun y => decide (y.regs out = 1))
          ((PMF.uniformOfFintype (Fin (GuessFrame.choiceCount pins) → Fin 2)).map
            fun bits => accepts (entry bits)) ∧
        AtDepth (GuessFrame.choiceCount pins) (codeComp w (code pins start) x) := by
  classical
  obtain ⟨r, evaluate, out, T, S, hT, hS, hSmin, hSize, hevaluate⟩ := hCall
  let evalBank : Fin r → Fin (r + 4) := Fin.castAdd 4
  let guessBank : Fin 4 → Fin (r + 4) := Fin.natAdd r
  let code (pins : List GuessFrame.Pin) (start : ℕ) : Code .exact (r + 4) :=
    (Code.op (.const (guessBank GuessFrame.base) start)).seq
      (((GuessFrame.program pins).rename guessBank).seq
        ((evaluate start pins.length).rename evalBank))
  refine ⟨r, code, evalBank out, fun n => 4 * n + 6 + T n, S, by fun_prop, hS, hSmin, ?_, ?_⟩
  · intro pins start
    have hread : GuessFrame.readCount pins ≤ pins.length := List.length_filter_le _ _
    simp only [code, Code.size_rename, Code.seq, Program.Code.size,
      GuessFrame.size_program, hSize, List.length_nil]
    omega
  intro pins entry w start x n hfit hread hwords
  let Bits := Fin (GuessFrame.choiceCount pins) → Fin 2
  let frame (bits : Bits) := ScratchInput.installPrefix x.mem
    ((Data.init (GuessFrame.wordsOfPins pins (List.ofFn bits) x.mem) : Data 4).mem)
    start (n + 1)
  let ν := PMF.uniformOfFintype Bits
  obtain ⟨hn, hframe, hentry⟩ := GuessFrame.installed_spec enc r pins x.mem start entry hwords
  obtain ⟨accept, hfactor⟩ := (Function.factorsThrough_iff _).mp (hentry.comp_left accepts)
  have haccept (b : Bits) : accept (frame b) = accepts (entry b) := congrFun hfactor.symm b
  have hstart := hfit.of_le (Nat.le_add_right start (S n))
  let z := x.set (guessBank GuessFrame.base) start
  have hz : ExecWithin (B := .exact) w (.op (.const (guessBank GuessFrame.base) start)) x z 1 :=
    ExecWithin.const hstart
  have hzMem : (z.comap guessBank).mem = x.mem := rfl
  have hzBase : (z.comap guessBank).regs GuessFrame.base = start := by simp [z]
  have hWriterFit : Fits w ((z.comap guessBank).regs GuessFrame.base + pins.length + 1) := by
    rw [hzBase]
    exact hfit.of_le (by have := hSmin n; dsimp [n] at *; omega)
  have hguess := GuessFrame.program_frame_law pins (z.comap guessBank) hWriterFit
    (fun p hp => hstart.of_le (hread p hp).le)
    (fun p hp => Or.inl (hzBase ▸ hread p hp))
  have hDepthGuess : AtDepth (GuessFrame.choiceCount pins)
      (codeComp w ((GuessFrame.program pins).rename guessBank) z) := by
    obtain ⟨p, hp, _, _, _⟩ := hguess
    have hp' := hp.rename (x := z) (Fin.natAdd_injective 4 r)
    rw [hp'.codeComp_eq]
    exact (GuessFrame.program_atDepth pins (z.comap guessBank) hWriterFit hp).map _
  have hguess' : ExecRandLaw w ((GuessFrame.program pins).rename guessBank) z
      (fun y => y.mem ∈ (ν.map frame).support)
      (3 * n + GuessFrame.readCount pins + 5) (GuessFrame.choiceCount pins)
      (·.mem) (ν.map frame) := by
    rw [hzMem, hzBase, GuessFrame.choiceLaw_eq_uniform, PMF.map_comp] at hguess
    let h := hguess.withSupport.rename (Fin.natAdd_injective 4 r)
    refine h.mono (fun y ⟨u, hu, hy⟩ => ?_) le_rfl le_rfl
    rw [hy]
    change u.mem ∈ (ν.map frame).support
    exact hu.2
  have htail (y : Data (r + 4)) (hy : y.mem ∈ (ν.map frame).support) :
      ExecRandLaw w ((evaluate start n).rename evalBank) y
        (fun q => ∀ j, j < start ∨ start + S n ≤ j → q.mem j = x.mem j)
        (T n) 0 (fun q => decide (q.regs (evalBank out) = 1)) (PMF.pure (accept y.mem)) := by
    obtain ⟨bits, _, hmem⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have hRun : ∃ v, ExecWithin w (evaluate start n) (y.comap evalBank) v (T n) ∧
        v.regs out = (accepts (entry bits)).toNat ∧
        ∀ j, j < start ∨ start + S n ≤ j → v.mem j = y.mem j := by
      obtain ⟨v, hv, hout, hkeep⟩ := hevaluate (entry bits) w start (y.comap evalBank)
        (by rw [hn]; exact hfit) (fun j hj => by
          rw [hn] at hj
          change y.mem (start + j) = _
          rw [← hmem]
          exact hframe bits j hj)
      exact ⟨v, by simpa only [hn] using hv, hout, by simpa only [hn, Data.comap_mem] using hkeep⟩
    obtain ⟨q, hq, hspec, _⟩ := ExecWithin.rename_post (Fin.castAdd_injective r 4) hRun
    have hout : q.regs (evalBank out) = (accepts (entry bits)).toNat := hspec.1
    refine (ExecRandLaw.of_execWithin hq ?_).congr_law (congrArg PMF.pure ?_)
    · intro j hj
      have hkeep : q.mem j = y.mem j := hspec.2 j hj
      rw [hkeep, ← hmem]
      exact ScratchInput.installPrefix_outside (by have := hSmin n; omega)
    · rw [hout, ← hmem, haccept]
      cases accepts (entry bits) <;> rfl
  have hpush : (ν.map frame).bind (fun m => PMF.pure (accept m)) =
      ν.map (fun bits => accepts (entry bits)) := by
    rw [PMF.bind_map]
    exact congrArg ν.map hfactor.symm
  have hseq := (hguess'.seq htail).congr_law hpush
  have htotal := ExecRandLaw.seq_det hz hseq
  refine ⟨htotal.mono (fun _ h => h) ?_ (by simp), ?_⟩
  · dsimp [n] at *
    have hreadCount : GuessFrame.readCount pins ≤ pins.length := List.length_filter_le _ _
    omega
  have hDepthSeq := hguess'.atDepth_seq hDepthGuess fun y hy =>
    ⟨htail y hy, (htail y hy).atDepth_zero⟩
  obtain ⟨p, hp, _, _, _⟩ := hseq
  obtain ⟨ticks, _, hSetup⟩ := hz
  rw [hp.codeComp_eq] at hDepthSeq
  change AtDepth _ (codeComp w (.seq (.op (.const (guessBank GuessFrame.base) start))
    (((GuessFrame.program pins).rename guessBank).seq ((evaluate start n).rename evalBank))) x)
  rw [(hSetup.seqRand hp).codeComp_eq]
  simpa only [Nat.add_zero] using hDepthSeq.map (fun a => (a.1, ticks + a.2))

end Cslib.WordRAM

end
