/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Probability.PMF.Map

/-!
# Complete native public paths for packed certificate guesses

A deterministic verifier reads the guessed interval in a separate register bank. Its contract
covers every raw array, so invalid certificates still finish with the prescribed reject bit.
The public path count includes only canonical deterministic and padding slots.
-/

public section

namespace Cslib.WordRAM.GuessFrame.PackedWords

open Cslib.Probability RegisterTrace.BinaryChoice

/-- Guess the packed array, then invoke the verifier in its own reserved registers. -/
@[expose] def checked {r : ℕ} (verify : Code .exact r) : Code .exact (r + 8) :=
  .seq (code.rename (Fin.natAdd r)) (verify.rename (Fin.castAdd 8))

/-- Initialize the guess writer and leave the verifier's registers as supplied by the caller. -/
@[expose] def checkedInput {r : ℕ} (w base n : ℕ) (x : Data r) : Data (r + 8) :=
  ⟨fun i => Fin.addCases x.regs (initial w base n x.mem).regs i, x.mem⟩

/-- Native register index for the original verifier's result. -/
abbrev checkedOut {r : ℕ} (out : Fin r) : Fin (r + 8) := Fin.castAdd 8 out

/-- The compiled prefix has constant size at all array dimensions. -/
theorem checked_size {r : ℕ} (verify : Code .exact r) :
    (checked verify).size = 16 + verify.size := by
  simp only [checked, Code.seq, Program.Code.size, Code.size_rename, code_size]

/-- The native guess writer and verifier both fit when their initial register banks do. -/
theorem checkedInput_bounded {r w base n : ℕ} (x : Data r) (hx : x.Bounded w)
    (hfit : Fits w (base + n)) (h₁ : Fits w 1) : (checkedInput w base n x).Bounded w := by
  refine ⟨fun i => ?_, hx.2⟩
  refine Fin.addCases (motive := fun j => Fits w ((checkedInput w base n x).regs j)) ?_ ?_ i
  · intro j
    simpa only [checkedInput, Fin.addCases_left] using hx.1 j
  · intro j
    simpa only [checkedInput, Fin.addCases_right] using initial_fits w base n x.mem hfit h₁ j

/-- Every guessed array is followed by a completing deterministic run. The terminal result
is the acceptance predicate evaluated on precisely that array. -/
theorem checked_exec {r : ℕ} (verify : Code .exact r) (out : Fin r) (w base n T : ℕ)
    (x : Data r) (accept : (Fin n → BitString w) → Bool) (preserve : ℕ → Prop)
    (hfit : Fits w (base + n)) (hpreserve : ∀ j, preserve j → j < base ∨ base + n ≤ j)
    (hcheck : ∀ bits, ∃ y, ExecWithin w verify ⟨x.regs, install x.mem base bits⟩ y T ∧
      y.regs out = (accept bits).toNat ∧
      ∀ j, preserve j → y.mem j = install x.mem base bits j) :
    ExecRandLaw w (checked verify) (checkedInput w base n x)
      (fun y => y.regs (checkedOut out) ≤ 1 ∧ ∀ j, preserve j → y.mem j = x.mem j)
      (ticks w n + T) (w * n) (fun y => decide (y.regs (checkedOut out) = 1))
      ((PMF.uniformOfFintype (Fin n → BitString w)).map accept) ∧
    AtDepth (w * n) (codeComp w (checked verify) (checkedInput w base n x)) := by
  let frame := install (w := w) (n := n) x.mem base
  let recover := Function.invFun frame
  let verifyBank : Fin r → Fin (r + 8) := Fin.castAdd 8
  obtain ⟨hguess, hd⟩ := exec w base n x.mem hfit
  obtain ⟨hdraw, hGuessDepth⟩ :=
    hguess.rename_high_mem hd (install_injective x.mem base) x.regs
  let Q (y : Data (r + 8)) :=
    y.regs (checkedOut out) ≤ 1 ∧ ∀ j, preserve j → y.mem j = x.mem j
  let obs (y : Data (r + 8)) := decide (y.regs (checkedOut out) = 1)
  have htail (y : Data (r + 8)) (hy : y.comap verifyBank = ⟨x.regs, frame (recover y.mem)⟩) :
      ExecRandLaw w (verify.rename verifyBank) y Q T 0 obs (PMF.pure (accept (recover y.mem))) := by
    let bits := recover y.mem
    obtain ⟨a, ha, hout, hf⟩ := hcheck bits
    rw [← hy] at ha
    let z := a.extend verifyBank y
    have hrun : ExecWithin w (verify.rename verifyBank) y z T :=
      ha.rename (Fin.castAdd_injective r 8)
    have hz : z.regs (checkedOut out) = (accept bits).toNat :=
      ((Fin.castAdd_injective r 8).extend_apply a.regs y.regs out).trans hout
    have hframe : Q z := by
      refine ⟨hz ▸ Bool.toNat_le _, fun j hj => ?_⟩
      exact (hf j hj).trans (install_outside _ _ _ (hpreserve j hj))
    refine (ExecRandLaw.of_execWithin hrun hframe).congr_law (congrArg PMF.pure ?_)
    change decide (z.regs (checkedOut out) = 1) = accept bits
    rw [hz]
    cases accept bits <;> rfl
  refine ⟨?_, ?_⟩
  · exact (hdraw.seq (κ := fun bits => PMF.pure (accept bits)) htail).mono
      (fun _ h => h) le_rfl (by simp)
  · exact hdraw.atDepth_seq hGuessDepth
      (fun y hy => ⟨htail y hy, (htail y hy).atDepth_zero⟩)

private theorem sum_eq_count {α : Type*} (xs : List α) (f : α → Bool) (b : Bool) :
    (xs.map (fun a => (decide (f a = b)).toNat)).sum = (xs.map f).count b := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases he : f y = b <;> simp [ih, he, Nat.add_comm]

/-- At any adequate clock the completed public-slot count is exactly the fiber size, for the
accepting verdict or the rejecting verdict. Slots with illegal deterministic padding contribute
zero. The verifier's total specification guarantees that rejection completes by halting at zero. -/
theorem checked_completed_count {r : ℕ} (verify : Code .exact r) (out : Fin r)
    (w base n T clock : ℕ) (x : Data r) (accept : (Fin n → BitString w) → Bool)
    (hfit : Fits w (base + n)) (h₁ : Fits w 1) (hx : x.Bounded w)
    (hclock : ticks w n + T + 1 ≤ clock)
    (hcheck : ∀ bits, ∃ y, ExecWithin w verify ⟨x.regs, install x.mem base bits⟩ y T ∧
      y.regs out = (accept bits).toNat) (wanted : Bool) :
    (∑ slots : Fin clock → Slot w,
      (replay w ((checked verify).program (checkedOut out)) clock slots
        (.running ⟨0, checkedInput w base n x⟩)).elim 0
        (fun c => (decide (c.accepts = wanted)).toNat)) =
      Nat.card {bits // accept bits = wanted} := by
  obtain ⟨hlaw, hd⟩ := checked_exec verify out w base n T x accept (fun _ => False) hfit
    (fun _ h => h.elim) (fun bits => by
      obtain ⟨y, hy, ho⟩ := hcheck bits
      exact ⟨y, hy, ho, fun _ h => h.elim⟩)
  have hh := hlaw.program_count hd (checkedOut out) hclock RandCfg.accepts
    (by intro y _; rfl) wanted
  have hcard : Fintype.card (Fin n → BitString w) = 2 ^ (w * n) := by
    rw [Fintype.card_fun, BitString.card, Fintype.card_fin, pow_mul]
  rw [PMF.uniformOfFintype_map_apply, hcard, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.div_mul_cancel (by simp) (by simp)] at hh
  have hb : RandCfg.Bounded w (.running ⟨0, checkedInput w base n x⟩) :=
    checkedInput_bounded x hx hfit h₁
  rw [sum_replay _ _ _ _ hb, sum_eq_count]
  exact_mod_cast hh

end Cslib.WordRAM.GuessFrame.PackedWords

end
