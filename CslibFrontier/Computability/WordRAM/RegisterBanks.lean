/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Sequencing two programs in disjoint register banks

Two programs with their own register files run one after the other over one shared memory: the
first in the low registers, the second in the high registers. The second program starts from the
memory left by the first.

## Main results

* `Code.followedBy`: run the first program in the low bank, then the second in the high bank.
* `Data.banks`: the starting state, with the first program's state and the second bank's registers.
* `ExecWithin.followedBy`: the two stage clocks add, and the high bank of the final state is the
  second program's result.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {r s : ℕ}

/-- Run `a` in the low register bank, then `b` in the high bank, over one shared memory. -/
def Code.followedBy (a : Code B r) (b : Code B s) : Code B (r + s) :=
  .seq (a.rename (Fin.castAdd s)) (b.rename (Fin.natAdd r))

/-- The state `x` in the low bank, the registers `regs` in the high bank, and the memory of `x`. -/
def Data.banks (x : Data r) (regs : Fin s → ℕ) : Data (r + s) :=
  ⟨Fin.addCases x.regs regs, x.mem⟩

/-- If `b` starts from the memory left by `a`, the high bank of the final state is the result
of `b`, and the clocks add. -/
theorem ExecWithin.followedBy {w T U : ℕ} {a : Code B r} {b : Code B s}
    {x y : Data r} {u v : Data s} (hA : ExecWithin w a x y T) (hB : ExecWithin w b u v U)
    (hMem : u.mem = y.mem) :
    ∃ z, ExecWithin w (a.followedBy b) (x.banks u.regs) z (T + U) ∧
      z.comap (Fin.natAdd r) = v := by
  let p := x.banks u.regs
  let q := y.extend (Fin.castAdd s) p
  have l : (Fin.castAdd s : Fin r → Fin (r + s)).Injective := Fin.castAdd_injective _ _
  have h : (Fin.natAdd r : Fin s → Fin (r + s)).Injective := Fin.natAdd_injective _ _
  have pView : p.comap (Fin.castAdd s) = x := by
    apply Data.ext
    · funext j
      simp only [p, Data.banks, Data.comap_regs, Fin.addCases_left]
    · rfl
  have qView : q.comap (Fin.natAdd r) = u := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne y p _]
      · simp only [p, Data.banks, Fin.addCases_right]
      · intro i same
        have eq : i.val = r + j.val := congrArg Fin.val same
        have := i.isLt
        omega
    · exact hMem.symm
  exact ⟨v.extend (Fin.natAdd r) q, ((pView.symm ▸ hA).rename l).seq
    ((qView.symm ▸ hB).rename h), Data.comap_extend h _ _⟩

end Cslib.WordRAM
