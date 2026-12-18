/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import all CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import CslibFrontier.Languages.Probabilistic.Vector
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

/-- The same generator in any injected register bank, as one uniform draw followed by a
function of the drawn array. Registers outside the bank are kept. -/
theorem exec_width_at {r : ℕ} (w d base n : ℕ) (bank : Fin 8 ↪ Fin r) (x : Data r)
    (hd : d ≤ w) (hfit : Fits w (base + n))
    (hx : x.comap bank = initial d base n x.mem) :
    ∃ (draw : ProbComp (Fin n → BitString d)) (state : (Fin n → BitString d) → Data r),
      ExecRand w (code.rename bank) x ((fun bits => (state bits, ticks d n)) <$> draw) ∧
      AtDepth (d * n) draw ∧ draw.eval = PMF.uniformOfFintype (Fin n → BitString d) ∧
      ∀ bits, (state bits).mem = install x.mem base bits ∧
        ∀ i, (∀ j, bank j ≠ i) → (state bits).regs i = x.regs i := by
  let q : State := ⟨base, n, 0, 0, x.mem⟩
  have hDraw : ExecRand w code (q.data d)
      ((fun bits => ((wordsState q bits).data d, ticks d n)) <$>
        OracleComp.replicateFin n (orderedBits d)) :=
    wordsLoop_exec n q hd rfl hfit
  have hStart : x.comap bank = q.data d := hx
  have hRenamed := (hStart.symm ▸ hDraw).rename bank.injective
  refine ⟨OracleComp.replicateFin n (orderedBits d),
    fun bits => ((wordsState q bits).data d).extend bank x,
    ?_, replicateFin_depth (orderedBits_depth d) n, replicateFin_eval (orderedBits_eval d) n,
    fun bits => ⟨?_, ?_⟩⟩
  · simpa only [Functor.map_map, Function.comp_def] using hRenamed
  · exact wordsState_mem q bits
  · exact fun i hi => Data.extend_regs_of_forall_ne _ _ _ hi

end Cslib.WordRAM.GuessFrame.PackedWords

end
