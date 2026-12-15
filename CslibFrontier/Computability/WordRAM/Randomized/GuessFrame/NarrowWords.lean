/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import all CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Guess packed words narrower than the machine word

The fixed packed-word loop reads its digit count from a register. With any digit count up
to the machine word width it stores a uniform array of words of that many digits.
-/

public section

namespace Cslib.WordRAM.GuessFrame.PackedWords

open Cslib.Probability RegisterTrace.BinaryChoice

private theorem narrowStep_exec {w d : ℕ} (q : State) (b : Bool) (hd : d ≤ w)
    (hi : q.index < d) (hv : q.value < 2 ^ q.index) :
    Exec w stepBit ((q.data d).set digit b.toNat) ((appendBit q b).data d) 4 := by
  exact (stepBit_exec q b hi hv).mono_width (by decide) hd

private theorem narrowBody_exec {w d : ℕ} (q : State) (hd : d ≤ w)
    (h₁ : Fits w 1) (hi : q.index < d) (hv : q.value < 2 ^ q.index) :
    ExecRand w bitBody (q.data d) ((fun b => ((appendBit q b).data d, 5)) <$> fairBit) := by
  exact bitBody_exec_of_step q h₁ fun b => narrowStep_exec q b hd hi hv

private theorem narrowLoop_exec {w d : ℕ} (k : ℕ) (q : State) (hd : d ≤ w) (h₁ : Fits w 1)
    (hw : q.index + k = d) (hv : q.value < 2 ^ q.index) :
    ExecRand w bitLoop (q.data d)
      ((fun bits => ((takeBits q bits).data d, 7 * k + 2)) <$> repeated fairBit k) := by
  exact bitLoop_exec_of_body k q hw hv fun a => narrowBody_exec a hd h₁

private theorem narrowReset_exec {w : ℕ} (d : ℕ) (q : State) :
    Exec w reset (q.data d) ((resetState q).data d) 2 := by
  refine WP.Exact.exec ?_
  wram_exec [reset, State.data]
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private theorem narrowWritten_exec {w : ℕ} (d : ℕ) (q : State) (hp : 0 < q.remaining)
    (hc : Fits w (q.cursor + 1)) (hr : Fits w q.remaining) :
    Exec w put (q.data d) ((written q).data d) 3 := by
  have hsub := hr.of_le (Nat.sub_le q.remaining 1)
  refine WP.Exact.exec ?_
  wram_exec [put, State.data, hc, hsub, (by omega : 1 ≤ q.remaining)]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private theorem narrowWord_exec {w d : ℕ} (q : State) (hd : d ≤ w) (h₁ : Fits w 1)
    (hp : 0 < q.remaining) (hcap : Fits w (q.cursor + q.remaining)) :
    ExecRand w wordBody (q.data d)
      ((fun bits => ((wordState q bits).data d, 7 * d + 7)) <$> repeated fairBit d) := by
  have hc : Fits w (q.cursor + 1) := hcap.of_le (by omega)
  have hr : Fits w q.remaining := hcap.of_le (by omega)
  let next (x : Data 8) : ProbComp (Data 8 × ℕ) := pure ((written (asState x)).data d, 3)
  have hinner := narrowLoop_exec (w := w) d (resetState q) hd h₁
    (by simp [resetState]) (by simp [resetState])
  have hseq := ExecRand.seq (m₂ := next) hinner (by
    intro a ha
    obtain ⟨bits, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ha
    simp only [next, asState_data]
    exact (narrowWritten_exec d (takeBits (resetState q) bits) hp hc hr).execRand)
  have hrun := (narrowReset_exec d q).seqRand hseq
  unfold wordBody
  convert hrun using 1
  simp only [next, ← bind_pure_comp, bind_assoc, pure_bind, asState_data, wordState]
  apply congrArg (fun k => repeated fairBit d >>= k)
  funext bits
  congr 2
  omega

private theorem narrowWords_exec {w d : ℕ} (count : ℕ) (q : State) (hd : d ≤ w)
    (h₁ : Fits w 1) (hc : q.remaining = count) (hcap : Fits w (q.cursor + count)) :
    ExecRand w code (q.data d)
      ((fun bits => ((wordsState q bits).data d, (7 * d + 9) * count + 2)) <$>
        repeated (repeated fairBit d) count) := by
  exact wordsLoop_exec_of_body count q hc hcap fun a => narrowWord_exec a hd h₁

/-- With a digit count of at most the machine word width, the generator has exactly one fair
draw for every digit and its final memory is the uniform pushforward over all arrays of
words of that many digits. -/
theorem exec_width (w d base n : ℕ) (mem : ℕ → ℕ) (hd : d ≤ w) (h₁ : Fits w 1)
    (hfit : Fits w (base + n)) :
    ExecRandLaw w code (initial d base n mem)
      (fun y => ∀ j, j < base ∨ base + n ≤ j → y.mem j = mem j)
      (ticks d n) (d * n) (·.mem)
      ((PMF.uniformOfFintype (Fin n → BitString d)).map (install mem base)) ∧
    AtDepth (d * n) (codeComp w code (initial d base n mem)) := by
  apply law_of_draw
  exact narrowWords_exec n ⟨base, n, 0, 0, mem⟩ hd h₁ rfl hfit

/-- The same generator in any injected register bank, as one uniform draw followed by a
function of the drawn array. Registers outside the bank are kept. -/
theorem exec_width_at {r : ℕ} (w d base n : ℕ) (bank : Fin 8 ↪ Fin r) (x : Data r)
    (hd : d ≤ w) (h₁ : Fits w 1) (hfit : Fits w (base + n))
    (hx : x.comap bank = initial d base n x.mem) :
    ∃ (draw : ProbComp (Fin n → BitString d)) (state : (Fin n → BitString d) → Data r),
      ExecRand w (code.rename bank) x ((fun bits => (state bits, ticks d n)) <$> draw) ∧
      AtDepth (d * n) draw ∧ draw.eval = PMF.uniformOfFintype (Fin n → BitString d) ∧
      ∀ bits, (state bits).mem = install x.mem base bits ∧
        ∀ i, (∀ j, bank j ≠ i) → (state bits).regs i = x.regs i := by
  let q : State := ⟨base, n, 0, 0, x.mem⟩
  have hDraw : ExecRand w code (q.data d)
      ((fun bits => ((wordsState q bits).data d, ticks d n)) <$>
        repeated (repeated fairBit d) n) := narrowWords_exec n q hd h₁ rfl hfit
  have hStart : x.comap bank = q.data d := hx
  have hRenamed := (hStart.symm ▸ hDraw).rename bank.injective
  have hw : AtDepth d (repeated fairBit d) := by
    simpa only [Nat.one_mul] using repeated_depth fairBit_depth d
  refine ⟨repeated (repeated fairBit d) n, fun bits => ((wordsState q bits).data d).extend bank x,
    ?_, repeated_depth hw n, repeated_eval (repeated_eval fairBit_eval d) n, fun bits => ⟨?_, ?_⟩⟩
  · simpa only [Functor.map_map, Function.comp_def] using hRenamed
  · exact wordsState_mem q bits
  · exact fun i hi => Data.extend_regs_of_forall_ne _ _ _ hi

end Cslib.WordRAM.GuessFrame.PackedWords

end
