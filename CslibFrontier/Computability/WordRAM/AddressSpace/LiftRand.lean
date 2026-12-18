/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist
public import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
public import CslibFrontier.Computability.WordRAM.AddressSpace.LiftReadOnly
public import CslibFrontier.Computability.WordRAM.AddressSpace.StepSim
public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Lifting bounded randomized word-RAM executions into address-space word RAMs

This module lifts frontier-bounded compositional distributional executions (`ExecCodeDistBounded`,
including `loopUntil_iter` and unbounded `loop_geometric`) and exact randomized executions
(`ExecRandBounded`) of flat-memory structured `Cslib.WordRAM.Code` into
`Cslib.WordRAM.AddressSpace.CodeExecDist` on `Code.ofCode t ht c` for any writable port `t` whose
frontier bounds the accessed region (with width at least `w` and fitting registers when `0 < L`),
`peakBound` dominating the entry frontiers pointwise, and output distribution mapped through
`Data.embedWordRAM t x`. It also lifts port-free (`L = 0`) `ExecRandBounded` derivations into
exact-step `Cslib.WordRAM.AddressSpace.ReachTree` stopping-time trees on `Code.ofCodeRegOnly c`
without modifying any address space. All theorems are universe-polymorphic over `ι : Type*`.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeExecDist.of_execCodeDistBounded`: lifting of
  `ExecCodeDistBounded` into `CodeExecDist` via `ExecCodeDistBy.elim_prim`, `lift_bind`, and
  `loop_geometric_map`.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.of_execRandBounded`: corollary lifting
  `ExecRandBounded` into `CodeExecDist`.
* `Cslib.WordRAM.AddressSpace.ReachTree.of_execRandBounded_zero`: port-free lifting of `L = 0`
  `ExecRandBounded` executions into `ReachTree` on `Code.ofCodeRegOnly c` with exact step counts.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

private abbrev FitsBelow (w L : ℕ) (u : WordRAM.Data r) : Prop :=
  0 < L → (∀ i, Fits w (u.regs i)) ∧ ∀ a < L, Fits w (u.mem a)

namespace CodeExecDist

/-- Lift a frontier-bounded compositional distributional execution on `x.toWordRAMData t` into
`CodeExecDist` on `Code.ofCode t ht c` with post-distribution `μ.map (x.embedWordRAM t)`. -/
theorem of_execCodeDistBounded [DecidableEq ι] {w L : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {x : Data ι r} {peakBound : ι → ℕ} {μ : PMF (WordRAM.Data r)} {T : ℝ≥0∞}
    (hfr : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hw : 0 < L → w ≤ (x.addressSpaces t).width)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hregs : 0 < L → ∀ i, Fits w (x.regs i))
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecCodeDistBounded w L c (x.toWordRAMData t) μ T) :
    CodeExecDist w (Code.ofCode t ht c) x peakBound T (μ.map (x.embedWordRAM t)) := by
  let P (c' : WordRAM.Code B r) (v : WordRAM.Data r) (ν : PMF (WordRAM.Data r)) (S : ℝ≥0∞) :
      Prop := FitsBelow w L v →
    CodeExecDist w (Code.ofCode t ht c') (x.embedWordRAM t v) peakBound S
      (ν.map (x.embedWordRAM t)) ∧ ∀ y ∈ ν.support, FitsBelow w L y
  have hemb {s} := (Data.embedWordRAM_injective t x).injOn (s := s)
  have hcond (cd : Cond r) (v : WordRAM.Data r) :
      cd.Holds ⟨(x.embedWordRAM t v).regs, fun _ => 0⟩ ↔ cd.Holds v :=
    cond_holds_congr_mem cd v.regs v.mem
  have hfr' (v : WordRAM.Data r) (i : ι) :
      ((x.embedWordRAM t v).addressSpaces i).frontier ≤ peakBound i := by simpa using hfr i
  have hpure {c' : Code σ B r} {v y : WordRAM.Data r} {S : ℝ≥0∞}
      (hd : CodeExecDist w c' (x.embedWordRAM t v) peakBound S (PMF.pure (x.embedWordRAM t y)))
      (hy : FitsBelow w L y) := And.intro (hd.congr_dist (PMF.pure_map _ _).symm le_rfl)
    fun z hz => (PMF.mem_support_pure_iff y z).mp hz ▸ hy
  have hbind {c' : WordRAM.Code B r} {μ₁ : PMF (WordRAM.Data r)}
      {μ₂ : WordRAM.Data r → PMF (WordRAM.Data r)} {T₂ : WordRAM.Data r → ℝ≥0∞}
      (hf₁ : ∀ y ∈ μ₁.support, FitsBelow w L y) (ih₂ : ∀ y ∈ μ₁.support, P c' y (μ₂ y) (T₂ y)) :=
    And.intro (lift_bind hemb (x.embedWordRAM t) fun y hy => (ih₂ y hy (hf₁ y hy)).1)
      fun z hz => let ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
        (ih₂ y hy (hf₁ y hy)).2 z hzy
  suffices hP : P c (x.toWordRAMData t) μ T by
    simpa only [Data.embedWordRAM_toWordRAMData] using (hP fun hp => ⟨hregs hp, hmem⟩).1
  refine ExecCodeDistBy.elim_prim (P := P) (h := h)
    (fun ih hμ hT hv => hμ ▸ ⟨(ih hv).1.mono hT, (ih hv).2⟩)
    (fun hv => hpure ((of_codeExecPeak (.skip ⟨rfl, hfr' _⟩)).mono Nat.cast_zero.le) hv) ?_
    (fun ih₁ ih₂ hv => let ⟨⟨_, _, hc, hμ, hT⟩, hf₂⟩ := hbind (ih₁ hv).2 ih₂
      ⟨((ih₁ hv).1.seq hc).congr_dist hμ (by rw [hT]), hf₂⟩)
    (fun hc ih hv => ⟨.branch_pos ((hcond _ _).mpr hc) (ih hv).1, (ih hv).2⟩)
    (fun hc ih hv => ⟨.branch_neg (mt (hcond _ _).mp hc) (ih hv).1, (ih hv).2⟩)
    (fun hc hv => hpure (loop_exit (hfr' _) (mt (hcond _ _).mp hc)) hv)
    (fun hc hv => hpure (loopUntil_exit (hfr' _) ((hcond _ _).mpr hc)) hv)
    (fun hc ihb ihl hv => let ⟨⟨_, _, hc', hμ, hT⟩, hf₂⟩ := hbind (ihb hv).2 ihl
      ⟨((ihb hv).1.loop_iter ((hcond _ _).mpr hc) hc').congr_dist hμ (by rw [hT]), hf₂⟩)
    (fun hc ihb ihl hv => let ⟨⟨_, _, hc', hμ, hT⟩, hf₂⟩ := hbind (ihb hv).2 ihl
      ⟨((ihb hv).1.loopUntil_iter (mt (hcond _ _).mp hc) hc').congr_dist hμ (by rw [hT]), hf₂⟩)
    (fun {_ _} I Q {_ _ _ _ _} hp _ ihb hB hinv hpe hx hv =>
      loop_geometric_map (x.embedWordRAM t) (FitsBelow w L) I Q hemb (fun z _ => hcond _ z) hp
        (fun z hI hc hz => (ihb z hI hc hz).1) (fun z hI hc _ => hB z hI hc)
        (fun z hI hc _ => hinv z hI hc) (fun z hI hc hz => (ihb z hI hc hz).2)
        (fun z hI hc _ => hpe z hI hc) (fun _ => hfr' _) hx hv)
  rintro (o | ⟨dst, src⟩) v m ho hv
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ho
    obtain ⟨hb, he⟩ := boundedInstructionSet_eval_eq_some.mp hy
    have hev := liftSingleOp_eval (x := x.embedWordRAM t v) (ht := ht) (fun hp => by simp [hw hp])
      (by simp [hL]) (fun hp => (hv hp).1)
      (fun a ha => by simpa using (hv (Nat.zero_lt_of_lt ha)).2 a ha)
      (by simpa using hb) (by simpa using he)
    rw [ProbComp.eval_pure]
    exact hpure ((of_codeExecPeak (.op hev
      ⟨Data.embedWordRAM_embedWordRAM .., fun i => by simpa using hfr i⟩)).mono
      Nat.cast_one.le) fun hp => eval_fits_of_boundedAccess (hv hp).1 (hv hp).2 hb he
  · by_cases hfit : Fits w (v.regs src)
    · simp only [evalBoundedRandOp, evalGenericOp, hfit, ↓reduceIte, Option.some.injEq] at ho
      subst ho
      rw [ProbComp.eval_map, PMF.map_comp]
      refine ⟨CodeExecDist.rand (dst := dst) (src := src) (hfr' v) hfit, fun z hz hp => ?_⟩
      obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact ⟨fun i => by by_cases hi : i = dst <;>
        simp [hi, hfit.of_le (Nat.le_of_lt_succ k.isLt), (hv hp).1 i], (hv hp).2⟩
    · simp [evalBoundedRandOp, evalGenericOp, hfit] at ho

/-- Lift a frontier-bounded randomized execution on `x.toWordRAMData t` into `CodeExecDist` on
`Code.ofCode t ht c` with unchanged per-port widths and frontiers. -/
theorem of_execRandBounded [DecidableEq ι] {w L : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {c : WordRAM.Code B r}
    {x : Data ι r} {peakBound : ι → ℕ} {m : ProbComp (WordRAM.Data r × ℕ)}
    (hfr : ∀ i, (x.addressSpaces i).frontier ≤ peakBound i)
    (hw : 0 < L → w ≤ (x.addressSpaces t).width)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hregs : 0 < L → ∀ i, Fits w (x.regs i))
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecRandBounded w L c (x.toWordRAMData t) m) :
    CodeExecDist w (Code.ofCode t ht c) x peakBound
      (ProbComp.expect m fun z => (z.2 : ℝ≥0∞))
      (m.eval.map fun z => x.embedWordRAM t z.1) :=
  (of_execCodeDistBounded ht hfr hw hL hregs hmem
    (ExecCodeDistBounded.of_execRandBounded h)).congr_dist
    (by simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]) le_rfl

end CodeExecDist

/-! ## Port-free lifting into `ReachTree` -/

section ReachTreeLift

variable [DecidableEq ι]

private abbrev regOnlyExit (st : AddressSpaceStore ι) (q : ℕ)
    (u : WordRAM.Data r × ℕ) : ReachExit ι r (WordRAM.Data r) :=
  ⟨u.1, ⟨q, ⟨u.1.regs, st⟩⟩, u.2⟩

private theorem reachTree_append_jump {w q tgt : ℕ} {p : Program σ B r} {pk : ι → ℕ}
    {st : AddressSpaceStore ι} {s : State ι r} {m : ProbComp (WordRAM.Data r × ℕ)}
    (hfr : ∀ i, (st i).frontier ≤ pk i) (hj : p[q]? = some (.jump tgt))
    (h : ReachTree w p pk s (m.eval.map (regOnlyExit st q))) :
    ReachTree w p pk s (m.eval.map fun u => ⟨u.1, ⟨tgt, ⟨u.1.regs, st⟩⟩, u.2 + 1⟩) := by
  have hb := h.bind (κ := fun z => PMF.pure ⟨z.tag, ⟨tgt, z.state.data⟩, 1⟩) fun z hz => by
    obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ReachTree.of_detReach u.1 (.step hfr (by simp [step, hj]) (.refl hfr))
  convert hb using 1
  simp only [pmf_norm]
  rfl

private theorem reachTree_bind_exit {w midPc exitPc : ℕ} {p : Program σ B r} {pk : ι → ℕ}
    {st : AddressSpaceStore ι} {s : State ι r} {m₁ : ProbComp (WordRAM.Data r × ℕ)}
    {m₂ : WordRAM.Data r → ProbComp (WordRAM.Data r × ℕ)} {add : ℕ}
    (h₁ : ReachTree w p pk s (m₁.eval.map fun u => ⟨u.1, ⟨midPc, ⟨u.1.regs, st⟩⟩, u.2 + add⟩))
    (h₂ : ∀ u ∈ m₁.support,
      ReachTree w p pk ⟨midPc, ⟨u.1.regs, st⟩⟩ ((m₂ u.1).eval.map (regOnlyExit st exitPc))) :
    ReachTree w p pk s (m₁.eval.bind fun u₁ => (m₂ u₁.1).eval.bind fun u₂ =>
      PMF.pure ⟨u₂.1, ⟨exitPc, ⟨u₂.1.regs, st⟩⟩, u₁.2 + add + u₂.2⟩) := by
  have hb := h₁.bind (κ := fun z => (m₂ z.tag).eval.map (regOnlyExit st exitPc)) fun z hz => by
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact h₂ u (ProbComp.support_eval m₁ ▸ hu)
  convert hb using 1
  simp only [pmf_norm]
  rfl

private theorem reachTree_loop_iter {w pc bodyPc bodyEnd exitPc : ℕ} {p : Program σ B r}
    {pk : ι → ℕ} {st : AddressSpaceStore ι} {v : WordRAM.Data r}
    {mb : ProbComp (WordRAM.Data r × ℕ)} {ml : WordRAM.Data r → ProbComp (WordRAM.Data r × ℕ)}
    (hfr : ∀ i, (st i).frontier ≤ pk i)
    (hs : step w p ⟨pc, ⟨v.regs, st⟩⟩ = .next ⟨bodyPc, ⟨v.regs, st⟩⟩)
    (hback : p[bodyEnd]? = some (.jump pc))
    (hb : ReachTree w p pk ⟨bodyPc, ⟨v.regs, st⟩⟩ (mb.eval.map (regOnlyExit st bodyEnd)))
    (hl : ∀ u ∈ mb.support,
      ReachTree w p pk ⟨pc, ⟨u.1.regs, st⟩⟩ ((ml u.1).eval.map (regOnlyExit st exitPc))) :
    ReachTree w p pk ⟨pc, ⟨v.regs, st⟩⟩
      ((do
        let z₁ ← mb
        let z₂ ← ml z₁.1
        pure (z₂.1, z₁.2 + z₂.2 + 2)).eval.map (regOnlyExit st exitPc)) := by
  have htot := ReachTree.prepend_detReach (.step hfr hs (.refl hfr))
    (reachTree_bind_exit (reachTree_append_jump hfr hback hb) hl)
  convert htot using 1
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, regOnlyExit]
  congr 1
  funext u₁
  congr 1
  funext u₂
  rw [show 1 + (u₁.2 + 1 + u₂.2) = u₁.2 + u₂.2 + 2 by omega]

/-- Lift a port-free (`L = 0`) exact randomized execution `ExecRandBounded` of flat-memory
structured code `c` into a `ReachTree` on `Code.ofCodeRegOnly c` inside any enclosing program `p`,
leaving every address space unchanged and preserving exact per-path step counts. The initial flat
memory `v₀.mem` is arbitrary and `ι` may be empty. -/
theorem ReachTree.of_execRandBounded_zero {w pc : ℕ}
    {c : WordRAM.Code B r} {v₀ : WordRAM.Data r} {m : ProbComp (WordRAM.Data r × ℕ)}
    {x : Data ι r} {pk : ι → ℕ} {p : Program σ B r}
    (h : ExecRandBounded w 0 c v₀ m) (hregs : x.regs = v₀.regs)
    (hfr : ∀ i, (x.addressSpaces i).frontier ≤ pk i)
    (hp : Cslib.Program.Contains p pc ((Code.ofCodeRegOnly c).assemble pc)) :
    ReachTree w p pk ⟨pc, x⟩
      (m.eval.map fun u =>
        ⟨u.1, ⟨pc + (Code.ofCodeRegOnly (σ := σ) c).size, ⟨u.1.regs, x.addressSpaces⟩⟩, u.2⟩) := by
  rcases x with ⟨_, st⟩
  subst hregs
  dsimp only at hfr
  rw [Code.size_ofCodeRegOnly]
  change ReachTree w p pk ⟨pc, ⟨v₀.regs, st⟩⟩ (m.eval.map (regOnlyExit st (pc + c.size)))
  induction h generalizing pc with
  | @skip v => simpa [regOnlyExit] using ReachTree.stop (s := ⟨pc, ⟨v.regs, st⟩⟩) v hfr
  | @op _ v y hb ho =>
    obtain ⟨_, _, k, hk, hpos, ⟨rfl, hpk⟩, hdr⟩ := DetReach.of_codeExecPeak
      (CodeExecPeak.of_execBounded_zero (σ := σ) (x := ⟨v.regs, st⟩) ⟨1, le_rfl, .op hb ho⟩) hp
    simpa [le_antisymm hk (hpos Nat.zero_lt_one), regOnlyExit] using
      ReachTree.of_detReach y (hdr.mono_peak fun i => (hpk i).le.trans (hfr i))
  | @rand dst src v hf =>
    convert (ReachTree.of_rand (s := ⟨pc, ⟨v.regs, st⟩⟩) hfr hp.head hf).mapTag
      (fun k => v.set dst k.val) using 1
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, regOnlyExit,
      Cslib.Program.Code.size, Data.set, WordRAM.Data.set_regs]
    rfl
  | @seq c₁ c₂ _ _ _ _ _ ih₁ ih₂ =>
    convert reachTree_bind_exit (add := 0) (ih₁ hp.append_left) (fun u hu => ih₂ u hu
      (by simpa [Code.ofCodeRegOnly] using contains_seq_right hp)) using 1
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, regOnlyExit,
      Cslib.Program.Code.size, Nat.add_zero, Nat.add_assoc]
  | @branch_pos cd pos neg v _ hc _ ih =>
    have hc' := (cond_holds_congr_mem cd v.regs v.mem).mpr hc
    convert (ih (by simpa [Code.ofCodeRegOnly] using contains_branch_pos hp)).prepend_detReach
      (s := ⟨pc, ⟨v.regs, st⟩⟩) (.step (s' := ⟨pc + neg.size + 2, ⟨v.regs, st⟩⟩) hfr
        (by simp [AddressSpace.step, hp.head, hc']) (.refl hfr)) using 1
    simp only [ProbComp.eval_map, pmf_norm, regOnlyExit, Cslib.Program.Code.size, Nat.add_comm 1,
      show pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) by omega]
  | @branch_neg cd pos neg v _ hc _ ih =>
    have hc' := mt (cond_holds_congr_mem cd v.regs v.mem).mp hc
    convert (reachTree_append_jump hfr
      (by simpa only [Cslib.Program.Code.size_map] using contains_branch_jump hp)
      (ih hp.cons_tail.append_left)).prepend_detReach (s := ⟨pc, ⟨v.regs, st⟩⟩)
      (.step (s' := ⟨pc + 1, ⟨v.regs, st⟩⟩) hfr (by simp [AddressSpace.step, hp.head, hc'])
        (.refl hfr)) using 1
    simp only [ProbComp.eval_map, pmf_norm, regOnlyExit, Cslib.Program.Code.size,
      Nat.add_comm 1, Nat.add_assoc]
  | @loop_exit cd body v hc =>
    have hc' := mt (cond_holds_congr_mem cd v.regs v.mem).mp hc
    have hdr : DetReach w p pk ⟨pc, ⟨v.regs, st⟩⟩ ⟨pc + (body.size + 3), ⟨v.regs, st⟩⟩ 2 :=
      .step (s' := ⟨pc + 1, ⟨v.regs, st⟩⟩) hfr (by simp [AddressSpace.step, hp.head, hc'])
        (.step hfr (by simp [AddressSpace.step, hp.cons_tail.head, Nat.add_assoc]) (.refl hfr))
    simpa [regOnlyExit] using ReachTree.of_detReach v hdr
  | @loop_iter cd _ v _ _ hc _ _ ihb ihl =>
    have hc' := (cond_holds_congr_mem cd v.regs v.mem).mpr hc
    exact reachTree_loop_iter hfr (by simp [AddressSpace.step, hp.head, hc'])
      (by simpa only [Cslib.Program.Code.size_map] using contains_loop_back hp)
      (ihb (contains_loop_body hp)) fun u hu => ihl u hu hp
  | @loopUntil_exit cd body v hc =>
    have hc' := (cond_holds_congr_mem cd v.regs v.mem).mpr hc
    have hdr : DetReach w p pk ⟨pc, ⟨v.regs, st⟩⟩ ⟨pc + (body.size + 2), ⟨v.regs, st⟩⟩ 1 :=
      .step hfr (by simp [AddressSpace.step, hp.head, hc', Nat.add_assoc]) (.refl hfr)
    simpa [regOnlyExit] using ReachTree.of_detReach v hdr
  | @loopUntil_iter cd _ v _ _ hc _ _ ihb ihl =>
    have hc' := mt (cond_holds_congr_mem cd v.regs v.mem).mp hc
    exact reachTree_loop_iter hfr (by simp [AddressSpace.step, hp.head, hc'])
      (by simpa only [Cslib.Program.Code.size_map] using contains_loopUntil_back hp)
      (ihb hp.cons_tail.append_left) fun u hu => ihl u hu hp

end ReachTreeLift

private example :
    let σ₀ : AddressSpaceSig PEmpty := PEmpty.elim
    let c : WordRAM.Code Basis.standard 2 := .seq (.rand 0 1) (.op (.copy 1 0))
    let v₀ : WordRAM.Data 2 := ⟨![0, 3], fun _ => 99⟩
    let x : Data PEmpty 2 := ⟨v₀.regs, PEmpty.elim⟩
    let p : Program σ₀ Basis.standard 2 := (Code.ofCodeRegOnly c).program
    ∃ m : ProbComp (WordRAM.Data 2 × ℕ),
      ReachTree 4 p PEmpty.elim ⟨0, x⟩
        (m.eval.map fun u => ⟨u.1, ⟨2, ⟨u.1.regs, x.addressSpaces⟩⟩, u.2⟩) := by
  intro σ₀ c v₀ x p
  have hex := ExecRandBounded.rand_seq_det (B := Basis.standard) (w := 4) (L := 0)
    (dst := 0) (src := 1) (a := 3) (c₂ := .op (.copy 1 0)) (x := v₀)
    (f := fun k => (v₀.set 0 k.val).set 1 k.val) (n := 1) rfl (by decide)
    fun k => ExecBoundedExact.op trivial (by simp [WordRAM.Op.eval, WordRAM.Data.set])
  exact ⟨_, ReachTree.of_execRandBounded_zero hex rfl (fun i => i.elim) ⟨[], [.halt], rfl, rfl⟩⟩

end Cslib.WordRAM.AddressSpace

end
