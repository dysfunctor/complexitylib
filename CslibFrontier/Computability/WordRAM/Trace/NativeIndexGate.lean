/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeJobPrefix
import Mathlib.Algebra.BigOperators.Fin

/-! # Branch once for each possible matrix index -/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs Cslib.Probability

variable {r : ℕ}

/-- A one bit selects the current index. A zero bit advances to the next index.
Running out of indices rejects. The bound is the fixed compressor dimension. -/
@[expose] def indexGate (idx limit draw one zero : Fin r) (pc entry : ℕ) :
    List (Instruction .exact r) :=
  [.native (.branch (.lt idx limit) (pc + 2)),
   .native (.halt zero),
   .native (.rand draw one),
   .native (.branch (.lt zero draw) entry),
   .native (.op (.exactBin .add idx idx one)),
   .native (.jump pc)]

variable {w pc entry : ℕ} {program : List (Instruction .exact r)}
  {idx limit draw one zero : Fin r}

/-- The continuation is called once at each index in the half-open interval
starting at the current counter and ending at the limit. This also covers
an empty interval and dimensions that are not powers of two. -/
theorem indexGate_weight (x : Data r) (d fuel budget : ℕ)
    (f : Option (JobPath r) → ℤ) (a : Fin d → ℤ)
    (h : Cslib.Program.Contains program pc (indexGate idx limit draw one zero pc entry))
    (hu : x.regs one = 1) (hz : x.regs zero = 0)
    (hid : idx ≠ draw) (hld : limit ≠ draw) (hli : limit ≠ idx)
    (hod : one ≠ draw) (hoi : one ≠ idx) (hzd : zero ≠ draw) (hzi : zero ≠ idx)
    (hw : Fits w 1) (hf : Fits w (x.regs limit))
    (hlen : x.regs idx + d = x.regs limit) (ht : budget + 5 * d + 2 ≤ fuel)
    (hr : f (some ⟨.halt 0, []⟩) = 0)
    (hn : ∀ (i : Fin d) (y : Data r) (t : ℕ), budget ≤ t → y.mem = x.mem →
      y.regs idx = x.regs idx + i.val →
      (∀ j, j ≠ idx → j ≠ draw → y.regs j = x.regs j) →
      jobMass w program f t entry y = a i) :
    jobMass w program f fuel pc x = ∑ i, a i := by
  unfold indexGate at h
  induction d generalizing x fuel with
  | zero =>
    obtain ⟨t, rfl, _⟩ := jobMass.split_fuel ht
    rw [jobMass.branch_lt f x _ h.head, ite_eq_right (by omega),
      jobMass.halt f x _ (h.fetch 1) hz hr]
    simp
  | succ d ih =>
    obtain ⟨t, rfl, tail⟩ := jobMass.loop_fuel ht
    let y := x.set draw 0
    have yi : y.regs idx = x.regs idx := by simp [y, hid]
    have yu : y.regs one = 1 := by simp [y, hod, hu]
    have fit : Fits w (y.regs idx + 1) := hf.of_le (by omega)
    let z := y.set idx (y.regs idx + 1)
    have next : jobMass w program f (t + 2) (pc + 4) y = ∑ i : Fin d, a i.succ := by
      rw [jobMass.increment_jump f y t (h.fetch 4) (h.fetch 5) yu fit]
      have zi : z.regs idx = x.regs idx + 1 := by simp [z, yi]
      have frame (j : Fin r) (hj : j ≠ idx) (hd : j ≠ draw) : z.regs j = x.regs j := by
        simp [z, y, hj, hd]
      have zl := frame limit hli hld
      refine ih z t (fun i => a i.succ) ((frame one hoi hod).trans hu)
        ((frame zero hzi hzd).trans hz) (zl.symm ▸ hf) (by omega) tail ?_
      intro i u t' htime hm hi hrest
      exact hn i.succ u t' htime hm (by simp only [Fin.val_succ]; omega)
        fun j hj hd => (hrest j hj hd).trans (frame j hj hd)
    have take : jobMass w program f (t + 2) entry (x.set draw 1) = a 0 :=
      hn 0 _ _ (by omega) rfl (by simp [hid]) fun j _ hj => by simp [hj]
    rw [jobMass.branch_lt _ _ _ h.head, ite_eq_left (by omega),
      jobMass.coin_branch _ _ _ (h.fetch 2) (h.fetch 3) hu hz hzd hw]
    rw [next, take, Fin.sum_univ_succ, add_comm]

end Cslib.WordRAM.RegisterTrace.BinaryChoice
