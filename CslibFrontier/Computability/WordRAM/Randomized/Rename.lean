/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Computability.Program.MapComp
import CslibFrontier.Computability.WordRAM.Randomized.ExpectedCalls
import CslibFrontier.Tactic.SuppCases

/-!
# Register renaming and memory-tail helpers for randomized Word-RAM programs

Generic low-fan-out lemmas lifting structured deterministic Word-RAM execution and single
deterministic steps into flat randomized evaluation along injective register embeddings
`f : Fin m → Fin n`, functoriality of `Code.rename`, and memory-tail preservation for
`Cslib.WordRAM.ExecRandBounded`.

## Main results

* `Cslib.WordRAM.Code.rename_comp`: functoriality of `Code.rename` under function composition.
* `Cslib.WordRAM.Code.rename_id`: identity law for `Code.rename`.
* `Cslib.WordRAM.execWithin_rename_evalRand_le`: threads a renamed deterministic `ExecWithin`
  segment into a lower bound on flat `evalRand` halted-event probability.
* `Cslib.WordRAM.evalRand_of_step`: single deterministic-step equality for `evalRand`.
* `Cslib.WordRAM.execRandBounded_mem_tail`: `ExecRandBounded w S` preserves memory at addresses
  `≥ S` throughout the support.
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM

/-- Composing two register renamings agrees with renaming by their composition. -/
theorem Code.rename_comp {B : Basis} {k₁ k₂ k₃ : ℕ} (g₁ : Fin k₁ → Fin k₂) (g₂ : Fin k₂ → Fin k₃)
    (c : Code B k₁) : (c.rename g₁).rename g₂ = c.rename (g₂ ∘ g₁) := by
  rw [Code.rename, Code.rename, Code.rename, Cslib.Program.Code.map_map]
  exact congrArg₂ (Cslib.Program.Code.map · · c)
    (funext (Sum.rec (fun o => by cases o <;> rfl) fun _ => rfl))
    (funext fun cd => by cases cd <;> rfl)

/-- Renaming registers by the identity function leaves code unchanged. -/
theorem Code.rename_id {B : Basis} {m : ℕ} (c : Code B m) : c.rename id = c := by
  have hop : GenericOp.rename (B := B) (id : Fin m → Fin m) = id := by
    funext go
    rcases go with o | ⟨d, s⟩
    · cases o <;> rfl
    · rfl
  have hcd : Cond.rename (id : Fin m → Fin m) = id := by
    funext cd
    cases cd <;> rfl
  rw [Code.rename, hop, hcd, Cslib.Program.Code.map_id]

/-- Prepend a renamed deterministic `ExecWithin` segment before `t_rem` steps of flat `evalRand`
for any absorbing halted event `E`. -/
theorem execWithin_rename_evalRand_le {B : Basis} {m n w T pc t_rem : ℕ}
    {f : Fin m → Fin n} (hf : f.Injective) {c : Code B m} {x y : Data m} {z : Data n}
    (h : ExecWithin w c x y T) (hxz : z.comap f = x) {p : Program B n}
    (hp : p.Contains pc ((c.rename f).assemble pc)) {E : Set (RandCfg n)}
    (hE : E ⊆ RandCfg.haltedSet n) :
    (evalRand w p t_rem ⟨pc + c.size, y.extend f z⟩).toOuterMeasure E ≤
      (evalRand w p (T + t_rem) ⟨pc, z⟩).toOuterMeasure E := by
  obtain ⟨k, hk, he⟩ := h
  have hr := ((hxz ▸ he).rename hf).execRand.runRand_assemble hp
    (T := k + t_rem) (fun u hu => by supp_cases hu; omega)
  refine le_trans ?_ (evalRand_toOuterMeasure_mono w p ⟨pc, z⟩ hE (Nat.add_le_add_right hk t_rem))
  change _ ≤ (runRand w p (k + t_rem) (.running ⟨pc, z⟩)).eval.toOuterMeasure E
  rw [hr]
  simp [evalRand, Code.size_rename]

/-- A single deterministic `stepRand` transition advances `evalRand` by one step. -/
theorem evalRand_of_step {B : Basis} {n w t : ℕ} {p : Program B n} {s s' : State n}
    (hs : stepRand w p (.running s) = pure (.running s')) :
    evalRand w p (t + 1) s = evalRand w p t s' := by
  simp [evalRand, runRand_succ, hs]

/-- `ExecRandBounded w S` never writes to memory addresses `a ≥ S`. -/
theorem execRandBounded_mem_tail {B : Basis} {r w S : ℕ} {c : Code B r} {src : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w S c src m) :
    ∀ z ∈ m.support, ∀ a, S ≤ a → z.1.mem a = src.mem a := by
  induction h with
  | skip | loop_exit _ | loopUntil_exit _ =>
    intro z hz a _
    supp_cases hz
    rfl
  | @op o x₀ y₀ hb ho =>
    intro z hz a ha
    supp_cases hz
    exact (ExecBoundedExact.op hb ho).mem_eq_of_ge ha
  | rand _ =>
    intro z hz a _
    supp_cases hz
    rfl
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    intro z hz a ha
    supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    exact (ih₂ z₁ hz₁ z₂ hz₂ a ha).trans (ih₁ z₁ hz₁ a ha)
  | branch_pos _ _ ih | branch_neg _ _ ih =>
    intro z hz a ha
    supp_cases hz with ⟨z₀, hz₀, rfl⟩
    exact ih z₀ hz₀ a ha

end Cslib.WordRAM
