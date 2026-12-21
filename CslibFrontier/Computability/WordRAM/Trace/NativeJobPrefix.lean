/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeJobMass
public import CslibFrontier.Computability.WordRAM.Randomized.Structured
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
import all CslibFrontier.Computability.WordRAM.Trace.NativeJobMass

/-! # Uniform native prefixes with a weighted continuation -/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs Cslib.Probability

private theorem nativeJobs_native_pure {B : Basis} {r w pc length : ℕ}
    {p : List (Jobs.Instruction B r)}
    {x : Data r} {i : Instr B r} {next : RandCfg r} (hi : p[pc]? = some (.native i))
    (hn : stepRand w (Jobs.erase p) (.running ⟨pc, x⟩) = pure next) :
    nativeJobs w p (length + 1) (.running ⟨pc, x⟩) = nativeJobs w p length next := by
  rw [nativeJobs_native_bind hi, hn, pure_bind]

/-- Count a job-bearing continuation over exactly one occurrence of each uniform prefix
assignment. The continuation can count private jobs or carry signed weights. Its fuel
is the remaining public clock after the actual native prefix. -/
theorem nativeJobs_sum_uniform_prefix {B : Basis} {α : Type} {M : Type*}
    [Fintype α] [Nonempty α] [AddCommMonoid M] {r w pc T d : ℕ} {c : Code B r}
    {x : Data r} {draw : ProbComp α} {p : List (Instruction B r)}
    (state : α → Data r × ℕ) (h : ExecRand w c x (state <$> draw))
    (hp : Cslib.Program.Contains p pc ((c.assemble pc).map Instruction.native))
    (hT : ∀ a ∈ draw.support, (state a).2 ≤ T)
    (hd : AtDepth d draw)
    (hlaw : draw.eval = PMF.uniformOfFintype α) (hc : Fintype.card α = 2 ^ d)
    (observe : JobPath r → M) (weight : α → M)
    (hTail : ∀ a,
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p (T - (state a).2) (.running ⟨pc + c.size, (state a).1⟩))).map
          (fun o => o.elim 0 observe)).sum = weight a) :
    ((OracleComp.interpret (spec := unifSpec) answers (nativeJobs w p T (.running ⟨pc, x⟩))).map
      (fun o => o.elim 0 observe)).sum = ∑ a, weight a := by
  refine (jobMass.uniform_prefix state h hp hT hd (fun a => by
    rw [hlaw, PMF.uniformOfFintype_apply, hc, Nat.cast_pow, Nat.cast_ofNat])
    (fun o => o.elim 0 observe)).trans ?_
  exact Finset.sum_congr rfl fun a _ => hTail a

end Cslib.WordRAM.RegisterTrace.BinaryChoice
