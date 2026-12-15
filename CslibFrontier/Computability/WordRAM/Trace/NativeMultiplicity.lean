/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeJobPrefix
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Exact multiplicity from binary choices

A public verifier can multiply the weight of its continuation by a word in a register.
At a value greater than one, a fair bit splits the value into its two rounded halves.
A zero leaf rejects and a unit leaf continues. Only the value and scratch registers change.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs Cslib.Probability

variable {r : ℕ}

/-- A branch to `entry` with exactly as many paths as the value in `count`. -/
@[expose] def multiplicityGate (count draw one zero : Fin r) (pc entry : ℕ) :
    List (Instruction .exact r) :=
  [.native (.branch (.lt one count) (pc + 3)),
   .native (.branch (.lt zero count) entry),
   .native (.halt zero),
   .native (.rand draw one),
   .native (.op (.exactBin .add count count draw)),
   .native (.op (.exactBin .shiftRight count count one)),
   .native (.jump pc)]

variable {w pc entry : ℕ} {program : List (Instruction .exact r)}
  {count draw one zero : Fin r}

/-- If the continuation has weight `a` independently of the two scratch registers,
the total weight is the original counter times `a`. The gate needs at most five steps
per bit and three steps at a leaf. -/
theorem multiplicityGate_weight (x : Data r) (depth fuel budget : ℕ)
    (f : Option (JobPath r) → ℤ) (a : ℤ)
    (h : Cslib.Program.Contains program pc (multiplicityGate count draw one zero pc entry))
    (hu : x.regs one = 1) (hz : x.regs zero = 0)
    (hcd : count ≠ draw) (hod : one ≠ draw) (hoc : one ≠ count)
    (hzd : zero ≠ draw) (hzc : zero ≠ count)
    (hfit : Fits w (x.regs count + 1)) (hdepth : x.regs count ≤ 2 ^ depth)
    (ht : budget + 5 * depth + 3 ≤ fuel)
    (hreject : f (some ⟨.halt 0, []⟩) = 0)
    (hnext : ∀ (y : Data r) (t : ℕ), budget ≤ t → y.mem = x.mem →
      (∀ j, j ≠ count → j ≠ draw → y.regs j = x.regs j) →
      jobMass w program f t entry y = a) :
    jobMass w program f fuel pc x = x.regs count * a := by
  unfold multiplicityGate at h
  induction depth generalizing x fuel with
  | zero =>
    rw [pow_zero] at hdepth
    obtain ⟨t, rfl, left⟩ := jobMass.split_fuel ht
    rw [jobMass.branch_lt f x _ h.head, ite_eq_right (by omega),
      jobMass.branch_lt f x _ (h.fetch 1)]
    by_cases hc : x.regs count = 1
    · rw [ite_eq_left (by omega), hnext x (t + 1) (Nat.le_succ_of_le left) rfl (by intros; rfl),
        hc, Nat.cast_one, one_mul]
    · rw [ite_eq_right (by omega), jobMass.halt f x _ (h.fetch 2) hz hreject,
        show x.regs count = 0 by omega, Nat.cast_zero, zero_mul]
  | succ k ih =>
    obtain ⟨t, rfl, tail⟩ := jobMass.loop_fuel ht
    by_cases hle : x.regs count ≤ 1
    · exact ih x _ hu hz hfit (hle.trans Nat.one_le_two_pow)
        (tail.trans (Nat.le_add_right ..)) hnext
    rw [jobMass.branch_lt f x _ h.head, ite_eq_left (by omega),
      jobMass.coin f x _ (h.fetch 3) hu (hfit.of_le (by omega))]
    -- The two paths divide the counter into its floor and ceiling halves.
    have step (b : ℕ) (hb : b ≤ 1) :
        jobMass w program f (t + 3) (pc + 4) (x.set draw b) =
          (((x.regs count + b) / 2 : ℕ) : ℤ) * a := by
      have hf := hfit.of_le (Nat.add_le_add_left hb (x.regs count))
      let y := (x.set draw b).set count (x.regs count + b)
      let z := y.set count ((x.regs count + b) / 2)
      have hy : y.regs one = 1 := by simp [y, hoc, hod, hu]
      rw [jobMass.exactBin f _ _ (h.fetch 4) (by simp [hcd, BinOp.evalExact]) hf,
        jobMass.exactBin f y _ (h.fetch 5)
          (by simp [hy, BinOp.evalExact, Nat.shiftRight_eq_div_pow, y])
          (hf.of_le (Nat.div_le_self _ 2)),
        jobMass.jump f _ _ (h.fetch 6)]
      have frame (j : Fin r) (hj : j ≠ count) (hj' : j ≠ draw) : z.regs j = x.regs j := by
        simp [z, y, hj, hj']
      have hc : z.regs count = (x.regs count + b) / 2 := by simp [z]
      change jobMass w program f t pc z = _
      rw [← hc]
      apply ih _ _ ((frame one hoc hod).trans hu) ((frame zero hzc hzd).trans hz)
      · exact hfit.of_le (by omega)
      · rw [pow_succ] at hdepth
        omega
      · exact tail
      · exact fun y t' ht' hm hr => hnext y t' ht' hm fun j hj hj' =>
          (hr j hj hj').trans (frame j hj hj')
    rw [step 0 (by decide), step 1 le_rfl, ← add_mul, ← Nat.cast_add]
    congr 2
    omega

end Cslib.WordRAM.RegisterTrace.BinaryChoice
