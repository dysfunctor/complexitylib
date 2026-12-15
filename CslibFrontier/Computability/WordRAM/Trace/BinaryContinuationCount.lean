/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount

/-!
# Summing native continuation counts over a uniform prefix

Every prefix outcome occurs once when the size of its uniform image equals
the full binary guess box. The suffix may use a different number of fair bits
for each outcome, including zero on an immediate rejection.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Cslib.Probability

private def trueCount (m : ProbComp Bool) : ℕ :=
  (OracleComp.interpret (spec := unifSpec) answers m).count true

private theorem interpret_mem_support {α : Type} {n : ℕ} {m : ProbComp α}
    (hd : AtDepth n m) (a : α) (ha : a ∈ OracleComp.interpret (spec := unifSpec) answers m) :
    a ∈ m.support := by
  induction hd with
  | pure v =>
    simp only [OracleComp.interpret_pure] at ha
    change a ∈ [v] at ha
    simp only [List.mem_singleton] at ha
    subst a
    rfl
  | @bit d k _ ih =>
    simp only [OracleComp.interpret_bind, ProbComp.unifFin, OracleComp.interpret_query,
      answers_one, List.bind_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at ha
    rcases ha with ha | ha
    · exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨0, ProbComp.mem_support_unifFin .., ih 0 ha⟩
    · exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨1, ProbComp.mem_support_unifFin .., ih 1 ha⟩

private theorem list_count_flatMap {α : Type} (f : α → List Bool) (xs : List α) :
    (xs.flatMap f).count true = (xs.map fun a => (f a).count true).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]

private theorem trueCount_bind {α : Type} (m : ProbComp α) (k : α → ProbComp Bool) :
    trueCount (m >>= k) = ((OracleComp.interpret (spec := unifSpec) answers m).map
      fun a => trueCount (k a)).sum := by
  rw [trueCount, OracleComp.interpret_bind]
  exact list_count_flatMap _ _

private theorem sum_uniform_prefix {α : Type} {M : Type*} [Fintype α] [Nonempty α] [AddCommMonoid M]
    {d : ℕ} {m : ProbComp α} (hd : AtDepth d m)
    (hl : m.eval = PMF.uniformOfFintype α) (hc : Fintype.card α = 2 ^ d) (weight : α → M) :
    ((OracleComp.interpret (spec := unifSpec) answers m).map weight).sum = ∑ a, weight a := by
  classical
  let xs := OracleComp.interpret (spec := unifSpec) answers m
  have hs (a : α) : xs.count a = 1 := by
    have h := hd.eval_mul_eq_count a
    rw [hl, PMF.uniformOfFintype_apply, hc, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.inv_mul_cancel (by simp) (by simp)] at h
    exact_mod_cast h.symm
  have hPerm : xs.Perm (Finset.univ : Finset α).toList := by
    apply List.perm_iff_count.mpr
    intro a
    rw [hs]
    exact (List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)).symm
  have hSum := List.sum_toFinset weight (Finset.nodup_toList (Finset.univ : Finset α))
  rw [Finset.toList_toFinset] at hSum
  exact (hPerm.map weight).sum_eq.trans hSum.symm

end Cslib.WordRAM.RegisterTrace.BinaryChoice

namespace Cslib.WordRAM

open Cslib.Probability RegisterTrace.BinaryChoice

/-- Compose the actual native prefix and suffix and sum the suffix's accepted counts over
all prefix assignments. The execution continues to satisfy the stated final memory frame. -/
theorem ExecRandLaw.seq_uniform_count {α : Type} [Fintype α] [Nonempty α]
    {r w d T U clock : ℕ} {head tail : Code .exact r} {x : Data r}
    {P Q : Data r → Prop} (tag : Data r → α) (out : Fin r) (weight : α → ℕ)
    (hHead : ExecRandLaw w head x P T d tag (PMF.uniformOfFintype α))
    (hDepth : AtDepth d (codeComp w head x)) (hcard : Fintype.card α = 2 ^ d)
    (hTail : ∀ y, P y → ∃ (R : ℕ) (law : PMF Bool),
      ExecRandLaw w tail y Q U R (fun z => decide (z.regs out = 1)) law ∧
      AtDepth R (codeComp w tail y) ∧ law true = (weight (tag y) : ENNReal) / 2 ^ R)
    (hBound : x.Bounded w) (hclock : T + U + 1 ≤ clock) :
    (∃ total, ExecRand w (.seq head tail) x total ∧
      ∀ z ∈ total.support, Q z.1 ∧ z.2 ≤ T + U) ∧
    (∑ slots : Fin clock → Slot w,
      (replay w ((Code.seq head tail).program out) clock slots (.running ⟨0, x⟩)).elim 0
        (fun c => c.accepts.toNat)) = ∑ a, weight a := by
  let obs (z : Data r × ℕ) := decide (z.1.regs out = 1)
  have hStep (y : Data r) (hy : P y) : ExecRand w tail y (codeComp w tail y) ∧
      (∀ z ∈ (codeComp w tail y).support, Q z.1 ∧ z.2 ≤ U) ∧
      trueCount (obs <$> codeComp w tail y) = weight (tag y) := by
    obtain ⟨R, law, h, hd, hMass⟩ := hTail y hy
    obtain ⟨m, hm, _, hsup, hlaw⟩ := h
    have hEq := hm.codeComp_eq
    rw [hEq] at hd ⊢
    refine ⟨hm, hsup, ?_⟩
    have hp := (hd.map obs).eval_mul_eq_count true
    change (obs <$> m).eval true * 2 ^ R = (trueCount (obs <$> m) : ENNReal) at hp
    have hpl : (obs <$> m).eval = law := hlaw
    rw [hpl, hMass, ENNReal.div_mul_cancel (by simp) (by simp)] at hp
    exact_mod_cast hp.symm
  obtain ⟨m, hm, _, hM, hLaw⟩ := hHead
  have hd : AtDepth d m := hm.codeComp_eq ▸ hDepth
  let total : ProbComp (Data r × ℕ) := do
    let a ← m
    let b ← codeComp w tail a.1
    pure (b.1, a.2 + b.2)
  have hExec : ExecRand w (.seq head tail) x total :=
    ExecRand.seq hm fun z hz => (hStep z.1 (hM z hz).1).1
  have hSupport (z : Data r × ℕ) (hz : z ∈ total.support) : Q z.1 ∧ z.2 ≤ T + U := by
    obtain ⟨a, ha, hcont⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    obtain ⟨b, hb, hz⟩ := OracleComp.mem_supportWith_bind_iff.mp hcont
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hz
    have hPrefix := hM a ha
    have hSuffix := (hStep a.1 hPrefix.1).2.1 b hb
    exact ⟨hSuffix.1, Nat.add_le_add hPrefix.2 hSuffix.2⟩
  refine ⟨⟨total, hExec, hSupport⟩, ?_⟩
  have hInit : RandCfg.Bounded w (.running ⟨0, x⟩) := hBound
  rw [sum_replay _ _ _ _ hInit]
  have hcount (xs : List (RandCfg r)) :
      (xs.map (fun c => c.accepts.toNat)).sum = (xs.map RandCfg.accepts).count true := by
    induction xs with
    | nil => rfl
    | cons a as ih => cases he : a.accepts <;> simp [he, ih, Nat.add_comm]
  rw [hcount]
  let tm := fun a : Data r × ℕ => obs <$> codeComp w tail a.1
  have hInterpret :
      ((paths w ((Code.seq head tail).program out) clock (.running ⟨0, x⟩)).map
        RandCfg.accepts).count true = trueCount (m >>= tm) := by
    unfold paths
    rw [hExec.runRand_program out (fun z hz => Nat.succ_le_succ (hSupport z hz).2 |>.trans hclock)]
    rw [OracleComp.interpret_map]
    change (List.map RandCfg.accepts (List.map (fun z : Data r × ℕ =>
      RandCfg.halted (z.1.regs out) z.1) (OracleComp.interpret answers total))).count true = _
    rw [List.map_map]
    have he : obs <$> total = m >>= tm := by
      simp only [total, tm, obs, ← bind_pure_comp, bind_assoc, pure_bind]
    rw [← he, trueCount, OracleComp.interpret_map]
    change _ = (List.map obs (OracleComp.interpret answers total)).count true
    simp only [Function.comp_def, RandCfg.accepts_halted, obs]
  rw [hInterpret, trueCount_bind]
  have hpoint (z : Data r × ℕ)
      (hz : z ∈ OracleComp.interpret (spec := unifSpec) answers m) :
      trueCount (tm z) = weight (tag z.1) :=
    (hStep z.1 (hM z (interpret_mem_support hd z hz)).1).2.2
  rw [List.map_congr_left hpoint]
  have hc : ((fun z : Data r × ℕ => tag z.1) <$> m).eval = PMF.uniformOfFintype α := hLaw
  have he := sum_uniform_prefix (hd.map (fun z => tag z.1)) hc hcard weight
  rw [OracleComp.interpret_map] at he
  change (List.map weight (List.map (fun z : Data r × ℕ => tag z.1)
    (OracleComp.interpret answers m))).sum = _ at he
  simpa only [List.map_map, Function.comp_def] using he

end Cslib.WordRAM

end
