/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Law
public import CslibFrontier.Computability.WordRAM.Trace.BinaryChoice
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bind

/-!
# Exact uniform mass of completed binary paths

A computation with the same number of fair choices on every branch gives each
completed occurrence the same mass. The list interpreter counts those occurrences
with multiplicity, including occurrences with coincident terminal values.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Cslib.Probability

/-- Every leaf occurs after exactly the indicated number of fair binary requests. -/
inductive AtDepth {α : Type} : ℕ → ProbComp α → Prop where
  /-- Returning consumes no request. -/
  | pure (a : α) : AtDepth 0 (pure a)
  /-- A binary request adds one to the depth of both continuations. -/
  | bit {n : ℕ} (k : Fin 2 → ProbComp α) (h : ∀ b, AtDepth n (k b)) :
      AtDepth (n + 1) (ProbComp.unifFin 1 >>= k)

namespace AtDepth

/-- Sequencing fixed-depth computations adds their depths. -/
theorem bind {α β : Type} {n m : ℕ} {p : ProbComp α} {k : α → ProbComp β}
    (h : AtDepth n p) (hk : ∀ a ∈ p.support, AtDepth m (k a)) :
    AtDepth (n + m) (p >>= k) := by
  induction h with
  | pure a =>
    simpa only [Nat.zero_add, pure_bind] using hk a (by simp)
  | @bit n next _ ih =>
    rw [bind_assoc, Nat.add_right_comm]
    refine .bit _ fun b => ih b fun a ha => ?_
    apply hk a
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨b, ProbComp.mem_support_unifFin .., ha⟩

/-- Relabeling leaves keeps all binary requests. -/
theorem map {α β : Type} {n : ℕ} {p : ProbComp α} (h : AtDepth n p) (f : α → β) :
    AtDepth n (f <$> p) := by
  simpa only [Nat.add_zero, bind_pure_comp] using h.bind (m := 0) (fun a _ => .pure (f a))

/-- Sequencing may return a function of both results without issuing another request. -/
theorem bindMap {α β γ : Type} {n m : ℕ} {p : ProbComp α} {k : α → ProbComp β}
    (h : AtDepth n p) (hk : ∀ a ∈ p.support, AtDepth m (k a)) (f : α → β → γ) :
    AtDepth (n + m) (do
      let a ← p
      let b ← k a
      Pure.pure (f a b)) := by
  refine h.bind fun a ha => ?_
  simpa only [← bind_pure_comp, Function.comp_apply] using (hk a ha).map (f a)

/-- On a fixed-depth binary computation, terminal mass times the full binary box size
is the integer count of matching completed occurrences. -/
theorem eval_mul_eq_count {α : Type} [DecidableEq α] {n : ℕ} {p : ProbComp α}
    (h : AtDepth n p) (a : α) :
    p.eval a * 2 ^ n = (OracleComp.interpret (spec := unifSpec) answers p).count a := by
  induction h with
  | pure b =>
    by_cases e : a = b <;> simp [PMF.pure_apply, e, eq_comm]
  | @bit n next _ ih =>
    have e : ((2 : ENNReal)⁻¹ * 2) = 1 :=
      ENNReal.inv_mul_cancel (by norm_num) (by simp)
    rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, one_add_one_eq_two,
      OracleComp.interpret_bind, ProbComp.unifFin, OracleComp.interpret_query, answers_one,
      List.bind_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append, Nat.cast_add, ← ih]
    rw [pow_succ', ← mul_add]
    calc
      _ = (2⁻¹ * 2) * (((next 0).eval a + (next 1).eval a) * 2 ^ n) := by ac_rfl
      _ = _ := by rw [e, one_mul, add_mul]

/-- A query budget of zero forces an immediate return. -/
theorem of_zeroBound {α : Type} {p : ProbComp α} (h : p.IsQueryBounded 0) : AtDepth 0 p := by
  cases h
  exact .pure _

end AtDepth

end Cslib.WordRAM.RegisterTrace.BinaryChoice

namespace Cslib.WordRAM

open RegisterTrace.BinaryChoice

/-- A successful randomized-semantics run of deterministic code has no oracle request. -/
theorem ExecRand.atDepth_zero {B : Basis} {r w : ℕ} {c : Code B r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand w c x m) (hc : c.IsRandFree) : AtDepth 0 m := by
  induction h with
  | skip | op _ | loop_exit _ | loopUntil_exit _ => exact .pure _
  | rand _ => exact False.elim hc
  | seq _ _ ih₁ ih₂ => exact (ih₁ hc.1).bindMap (fun z hz => ih₂ z hz hc.2) _
  | branch_pos _ _ ih => exact (ih hc.1).map _
  | branch_neg _ _ ih => exact (ih hc.2).map _
  | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    exact (ih₁ hc).bindMap (fun z hz => ih₂ z hz hc) _

/-- A native random instruction with source word one issues exactly one fair bit request. -/
theorem ExecRand.atDepth_rand_one {B : Basis} {r w : ℕ} {dst src : Fin r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand (B := B) w (.rand dst src) x m)
    (hsrc : x.regs src = 1) : AtDepth 1 m := by
  generalize he : (Code.rand dst src : Code B r) = c at h
  induction h with
  | @rand d s x hf =>
    simp only [Code.rand, Program.Code.op.injEq, Sum.inr.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hsrc]
    exact .bit _ fun _ => .pure _
  | op _ => simp [Code.rand, Code.op] at he
  | _ => contradiction

namespace ExecRandLaw

variable {B : Basis} {r w : ℕ} {c c₁ c₂ : Code B r} {x : Data r}
  {α β : Type} {P Q : Data r → Prop} {T R T' R' : ℕ}
  {f : Data r → α} {g : Data r → β} {μ : PMF α} {ν : Data r → PMF β}

/-- Moving a computation into an injectively renamed bank preserves its exact fair depth. -/
theorem atDepth_rename {s d : ℕ} {ρ : Fin r → Fin s} {y : Data s}
    (h : ExecRandLaw w c (y.comap ρ) P T R f μ) (hi : ρ.Injective)
    (hd : AtDepth d (codeComp w c (y.comap ρ))) :
    AtDepth d (codeComp w (c.rename ρ) y) := by
  obtain ⟨m, hm, _, _, _⟩ := h
  rw [(hm.rename hi).codeComp_eq]
  exact (hm.codeComp_eq ▸ hd).map _

/-- Run a sampler in the high registers, leaving the low registers for a continuation.
When its memory image encodes the sample injectively, the low bank sees the decoded
sample's exact memory and the original law, at the same fair depth. -/
theorem rename_high_mem {s d : ℕ} [Nonempty α] {frame : α → ℕ → ℕ}
    (h : ExecRandLaw w c x P T R (·.mem) (μ.map frame)) (hd : AtDepth d (codeComp w c x))
    (hinj : Function.Injective frame) (low : Fin s → ℕ) :
    let start : Data (s + r) := ⟨Fin.append low x.regs, x.mem⟩
    let read (y : Data (s + r)) := Function.invFun frame y.mem
    ExecRandLaw w (c.rename (Fin.natAdd s)) start
        (fun y => y.comap (Fin.castAdd r) = ⟨low, frame (read y)⟩) T R read μ ∧
      AtDepth d (codeComp w (c.rename (Fin.natAdd s)) start) := by
  intro start read
  have init : start.comap (Fin.natAdd s) = x := by
    apply Data.ext
    · exact funext (Fin.append_right low x.regs)
    · rfl
  rw [← init] at h hd
  refine ⟨?_, h.atDepth_rename (Fin.natAdd_injective r s) hd⟩
  have draw := (h.withSupport.rename (Fin.natAdd_injective r s)).map (Function.invFun frame)
  rw [PMF.map_comp, Function.invFun_comp hinj, PMF.map_id] at draw
  refine draw.mono ?_ le_rfl le_rfl
  rintro _ ⟨z, hz, rfl⟩
  apply Data.ext
  · funext i
    refine (Data.extend_regs_of_forall_ne z start (Fin.castAdd r i)
      (fun k => (Fin.castAdd_ne_natAdd i k).symm)).trans ?_
    exact Fin.append_left low x.regs i
  · obtain ⟨a, _, ha⟩ := (PMF.mem_support_map_iff _ _ _).mp hz.2
    change z.mem = frame (Function.invFun frame z.mem)
    rw [← ha, Function.leftInverse_invFun hinj]

/-- A zero-query execution law also certifies exact depth zero. -/
theorem atDepth_zero (h : ExecRandLaw w c x P T 0 f μ) : AtDepth 0 (codeComp w c x) := by
  obtain ⟨m, hm, hq, _, _⟩ := h
  rw [hm.codeComp_eq]
  exact AtDepth.of_zeroBound hq

/-- The exact depths of successful structured calls add under sequencing. -/
theorem atDepth_seq {n m : ℕ} (h : ExecRandLaw w c₁ x P T R f μ)
    (h₁ : AtDepth n (codeComp w c₁ x))
    (h₂ : ∀ y, P y → ExecRandLaw w c₂ y Q T' R' g (ν y) ∧ AtDepth m (codeComp w c₂ y)) :
    AtDepth (n + m) (codeComp w (.seq c₁ c₂) x) := by
  obtain ⟨p, hp, _, hP, _⟩ := h
  have hRun (z : Data r × ℕ) (hz : z ∈ p.support) :
      ExecRand w c₂ z.1 (codeComp w c₂ z.1) ∧ AtDepth m (codeComp w c₂ z.1) := by
    obtain ⟨hlaw, hd⟩ := h₂ z.1 (hP z hz).1
    obtain ⟨q, hq, _, _, _⟩ := hlaw
    exact ⟨hq.codeComp_eq.symm ▸ hq, hd⟩
  rw [hp.codeComp_eq] at h₁
  rw [(ExecRand.seq hp (fun z hz => (hRun z hz).1)).codeComp_eq]
  exact h₁.bindMap (fun z hz => (hRun z hz).2) (fun a b => (b.1, a.2 + b.2))

/-- Compilation and canonical clock padding preserve the number of fair requests per path.
The count at any observed terminal value is its probability times the full guess box size. -/
theorem program_count {n : ℕ} [DecidableEq α] (h : ExecRandLaw w c x P T R f μ)
    (hdepth : AtDepth n (codeComp w c x)) (out : Fin r) (ht : T + 1 ≤ T')
    (F : RandCfg r → α) (hF : ∀ y, P y → F (.halted (y.regs out) y) = f y) (a : α) :
    (((paths w (c.program out) T' (.running ⟨0, x⟩)).map F).count a : ENNReal) =
      μ a * 2 ^ n := by
  have hlaw := (h.program out ht F hF).2.2.2
  obtain ⟨m, hm, _, hsup, _⟩ := h
  rw [hm.codeComp_eq] at hdepth
  have hFlat : AtDepth n (runRand w (c.program out) T' (.running ⟨0, x⟩)) := by
    rw [hm.runRand_program out (T := T') fun z hz =>
      (Nat.add_le_add_right (hsup z hz).2 1).trans ht]
    exact hdepth.map _
  have hCount := (hFlat.map F).eval_mul_eq_count a
  rw [ProbComp.eval_map, OracleComp.interpret_map] at hCount
  change ((evalRand w (c.program out) T' ⟨0, x⟩).map F) a * 2 ^ n = _ at hCount
  rw [hlaw] at hCount
  exact hCount.symm

end ExecRandLaw

end Cslib.WordRAM

end
