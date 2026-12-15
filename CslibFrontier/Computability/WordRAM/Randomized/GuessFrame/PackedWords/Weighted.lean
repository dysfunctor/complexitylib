/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords.Checked
public import CslibFrontier.Computability.WordRAM.Trace.BinaryContinuationCount

/-!
# Native weighted continuations of packed word guesses

An independently clocked randomized suffix can assign its own integer completed
count to each physically stored array. The combined unweighted native count is
the sum over all such arrays.
-/

public section

namespace Cslib.WordRAM.GuessFrame.PackedWords

open Cslib.Probability RegisterTrace.BinaryChoice

/-- The native packed writer followed by a randomized continuation counts each array
with the continuation's exact multiplicity. The common protected region is framed. -/
theorem weighted_completed_count {r : ℕ} (verify : Code .exact r) (out : Fin r)
    (w base n T clock : ℕ) (x : Data r) (weight : (Fin n → BitString w) → ℕ)
    (preserve : ℕ → Prop) (hfit : Fits w (base + n)) (h1 : Fits w 1) (hx : x.Bounded w)
    (hpreserve : ∀ j, preserve j → j < base ∨ base + n ≤ j) (ht : ticks w n + T + 1 ≤ clock)
    (hcheck : ∀ bits, let init : Data r := ⟨x.regs, install x.mem base bits⟩
      ∃ (R : ℕ) (law : PMF Bool),
        ExecRandLaw w verify init (fun y => ∀ j, preserve j → y.mem j = init.mem j)
          T R (fun y => decide (y.regs out = 1)) law ∧
        AtDepth R (codeComp w verify init) ∧ law true = (weight bits : ENNReal) / 2 ^ R) :
    (∃ run, ExecRand w (checked verify) (checkedInput w base n x) run ∧
      ∀ z ∈ run.support, (∀ j, preserve j → z.1.mem j = x.mem j) ∧ z.2 ≤ ticks w n + T) ∧
    (∑ slots : Fin clock → Slot w,
      (replay w ((checked verify).program (checkedOut out)) clock slots
        (.running ⟨0, checkedInput w base n x⟩)).elim 0 (fun c => c.accepts.toNat)) =
      ∑ bits, weight bits := by
  let Bits := Fin n → BitString w
  let frame := install (w := w) (n := n) x.mem base
  let recover := Function.invFun frame
  let verifyBank : Fin r → Fin (r + 8) := Fin.castAdd 8
  obtain ⟨hGuess, hd⟩ := exec w base n x.mem hfit
  obtain ⟨hUniform, hDepth⟩ :=
    hGuess.rename_high_mem hd (install_injective x.mem base) x.regs
  let Q (y : Data (r + 8)) := ∀ j, preserve j → y.mem j = x.mem j
  have hTail (y : Data (r + 8)) (hy : y.comap verifyBank = ⟨x.regs, frame (recover y.mem)⟩) :
      ∃ (R : ℕ) (law : PMF Bool),
        ExecRandLaw w (verify.rename verifyBank) y Q T R
          (fun z => decide (z.regs (checkedOut out) = 1)) law ∧
        AtDepth R (codeComp w (verify.rename verifyBank) y) ∧
        law true = (weight (recover y.mem) : ENNReal) / 2 ^ R := by
    obtain ⟨R, law, hLocal, hd, hw⟩ := hcheck (recover y.mem)
    rw [← hy] at hLocal hd
    refine ⟨R, law, ?_, hLocal.atDepth_rename (Fin.castAdd_injective r 8) hd, hw⟩
    · have h := hLocal.rename (Fin.castAdd_injective r 8)
      refine h.mono ?_ le_rfl le_rfl
      rintro z ⟨a, ha, hz⟩ j hj
      rw [hz]
      refine (ha j hj).trans ?_
      rw [hy]
      exact install_outside _ _ _ (hpreserve j hj)
  have hcard : Fintype.card Bits = 2 ^ (w * n) := by
    simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
  exact hUniform.seq_uniform_count _ (checkedOut out) weight hDepth hcard hTail
    (checkedInput_bounded x hx hfit h1) ht

end Cslib.WordRAM.GuessFrame.PackedWords

end
