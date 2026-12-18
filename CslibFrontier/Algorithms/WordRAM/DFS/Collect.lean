/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.DFS.Visit
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp

/-!
# Collect a DFS traversal and reset its visited flags

For repeated single-root searches, a full pass over the vertex array between visits
would charge for unreachable vertices. Instead, `collectCode` uses the finishing array
as the list of flags to clear. It simultaneously appends the visited vertices to a
separate buffer in their stored order. This can be finishing order for ordinary DFS
or discovery order for reverse sampling. The instruction bound in `collectCode_spec` depends
only on the number of entries in the finishing array.

## Main results

* `collectCode_spec` bounds the copy and reset pass by nine instructions per entry plus five.
-/

public section

namespace Cslib.Algorithms.WordRAM.DFS

open Cslib.WordRAM Reg

private def collectBody : Code .standard 28 := ram[
  addr ← finB + jReg; vReg ← *addr;
  addr ← visB + vReg; *addr ← cZero;
  addr ← curB + jReg; *addr ← vReg;
  jReg ← jReg + cOne ]

/-- Append the finishing array at the output cursor `curB`, clearing the corresponding
flags. Advance the cursor and reset the finishing count for the next search. -/
def collectCode : Code .standard 28 := ram[
  jReg ← cZero;
  ⟪.loop (.lt jReg finCnt) collectBody⟫;
  curB ← curB + finCnt; finCnt ← cZero ]

/-- The stored list determines both the output order and which flags to reset.
All memory outside the flag and new output slices is preserved. -/
theorem collectCode_spec {n w : ℕ} (L : List (Fin n)) (vis fin out : ℕ)
    (hvis : vis + n ≤ fin) (hfin : fin + L.length ≤ out) (hfit : Fits w (out + L.length))
    {x : Data 28} (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1)
    (hv : x.regs visB = vis) (hf : x.regs finB = fin) (ho : x.regs curB = out)
    (hcnt : x.regs finCnt = L.length) (hflags : ∀ u : Fin n, u ∉ L → x.mem (vis + u.val) = 0)
    (harr : ∀ i (hi : i < L.length), x.mem (fin + i) = L[i].val) :
    ∃ y, ExecWithin w collectCode x y (9 * L.length + 5) ∧
      VisAt (∅ : Finset (Fin n)) vis y.mem ∧
      (∀ i (hi : i < L.length), y.mem (out + i) = L[i].val) ∧
      y.regs curB = out + L.length ∧ y.regs finCnt = 0 ∧
      (∀ a, ¬ ((vis ≤ a ∧ a < vis + n) ∨ (out ≤ a ∧ a < out + L.length)) →
        y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r ≠ curB → r ≠ finCnt → r ≠ addr → r ≠ jReg → r ≠ vReg →
        y.regs r = x.regs r) := by
  wram_exec * [collectCode, hc0]
  wram_loop_count
    (fun k y =>
      (∀ u : Fin n, u ∉ L ∨ u ∈ L.take k → y.mem (vis + u.val) = 0) ∧
      (∀ i < k, ∀ hi : i < L.length, y.mem (out + i) = L[i].val) ∧
      (∀ a, ¬ ((vis ≤ a ∧ a < vis + n) ∨ (out ≤ a ∧ a < out + L.length)) →
        y.mem a = x.mem a))
    limit L.length cost 7 [hcnt]
  · intro u hu
    simp only [List.take_zero, List.not_mem_nil, or_false] at hu
    exact hflags u hu
  · rintro k hlt v m hk ⟨hclear, hcopy, hframe⟩
    have hread := (hframe (fin + k) (by omega)).trans (harr k hlt)
    have hval := L[k].isLt
    wram_exec * [collectBody, hc0, hc1, hv, hf, ho, hk, hread]
    refine ⟨by wram_simp, fun u hu => ?_, fun i hi hi' => ?_, fun a ha => ?_⟩
    · have hu' := u.isLt
      by_cases he : u = L[k]
      · subst u
        update_simp
      · rw [List.take_succ_eq_append_getElem hlt] at hu
        have hne : u.val ≠ L[k].val := mt Fin.ext he
        simp only [List.mem_append, List.mem_singleton, he, or_false] at hu
        update_simp using hclear u hu
    · by_cases he : i = k
      · subst i
        update_simp
      · update_simp using hcopy i (by omega) hi'
    · update_simp using hframe a ha
  · rintro v m _ ⟨hclear, hcopy, hframe⟩
    wram_exec * [ho, hcnt, hc0]
    simp only [Data.set_mem, Data.havoc_mem]
    refine ⟨fun u => ?_, fun i hi => hcopy i hi hi, rfl, rfl, hframe,
      fun r h₁ h₂ h₃ h₄ h₅ => ?_⟩
    · simpa using hclear u (by simp [or_comm, Classical.em])
    · have hpres : collectBody.Preserves r := by revert r h₁ h₂ h₃ h₄ h₅; decide +kernel
      wram_simp [Data.havoc_regs_of_preserves hpres, h₁, h₂, h₄]

end Cslib.Algorithms.WordRAM.DFS
